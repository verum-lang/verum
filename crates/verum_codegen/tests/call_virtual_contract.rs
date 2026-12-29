//! Tier-1 LLVM lowering positive, negative, and cross-target tests for `Opcode::CallV` (T6238).

use verum_codegen::llvm::{
    LoweringConfig, VbcToLlvmLowering, context::FunctionContext, instruction::lower_instruction,
    jit,
};
use verum_llvm::{
    context::Context,
    targets::{InitializationConfig, Target, TargetTriple},
    values::AnyValue,
};
use verum_vbc::{
    bytecode::encode_instructions,
    instruction::{BinaryIntOp, Instruction, Reg, RegRange},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    types::{ProtocolId, ProtocolImpl, TypeDescriptor, TypeId, TypeKind, TypeRef},
};

fn add_method(module: &mut VbcModule, name: &str, delta: i64) -> FunctionId {
    let id = FunctionId(module.functions.len() as u32);
    let body = [
        Instruction::LoadI { dst: Reg(2), value: delta },
        Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(3),
            a: Reg(1),
            b: Reg(2),
        },
        Instruction::Ret { value: Reg(3) },
    ];
    let offset = module.bytecode.len() as u32;
    encode_instructions(&body, &mut module.bytecode);
    let len = module.bytecode.len() as u32 - offset;
    let mut desc = FunctionDescriptor::new(module.intern_string(name));
    desc.id = id;
    desc.bytecode_offset = offset;
    desc.bytecode_length = len;
    desc.register_count = 4;
    for p in ["self", "arg"] {
        desc.params.push(ParamDescriptor {
            name: module.intern_string(p),
            type_ref: TypeRef::Concrete(TypeId::INT),
            is_mut: false,
            default: None,
            type_name: Default::default(),
        });
    }
    desc.return_type = TypeRef::Concrete(TypeId::INT);
    module.functions.push(desc);
    id
}

fn build_module(slot: u32, with_archive_remap: bool) -> (VbcModule, TypeId, TypeId) {
    let mut module = VbcModule::new("callv_llvm".to_string());
    let mut entry = FunctionDescriptor::new(module.intern_string("dispatch_entry"));
    entry.id = FunctionId(0);
    module.functions.push(entry);

    let a_p0_m0 = add_method(&mut module, "A_p0_m0", 10);
    let a_p0_m1 = add_method(&mut module, "A_p0_m1", 20);
    let a_p1_m0 = add_method(&mut module, "A_p1_m0", 100);
    let a_p1_m1 = add_method(&mut module, "A_p1_m1", 200);

    let b_p0_m0 = add_method(&mut module, "B_p0_m0", 1000);
    let b_p0_m1 = add_method(&mut module, "B_p0_m1", 2000);
    let b_p1_m0 = add_method(&mut module, "B_p1_m0", 3000);
    let b_p1_m1 = add_method(&mut module, "B_p1_m1", 4000);

    let ty_a = TypeId(701);
    let ty_b = TypeId(905);
    let a_p1_m1_raw = if with_archive_remap {
        let band = verum_vbc::stub_ranges::STAGE5_BASE - 7;
        let sym = module.intern_string("A_p1_m1");
        module.external_function_names.push((FunctionId(band), sym));
        module.resolved_band_map.insert(band, a_p1_m1);
        band
    } else {
        a_p1_m1.0
    };

    for (tid, name, p0, p1) in [
        (ty_a, "TypeA", vec![a_p0_m0.0, a_p0_m1.0], vec![a_p1_m0.0, a_p1_m1_raw]),
        (ty_b, "TypeB", vec![b_p0_m0.0, b_p0_m1.0], vec![b_p1_m0.0, b_p1_m1.0]),
    ] {
        let mut desc = TypeDescriptor {
            id: tid,
            name: module.intern_string(name),
            kind: TypeKind::Record,
            ..Default::default()
        };
        for (idx, methods) in [p0, p1].into_iter().enumerate() {
            desc.protocols.push(ProtocolImpl {
                source_implementation: None,
                protocol: ProtocolId(80 + idx as u32),
                methods,
                associated_types: Default::default(),
                application: None,
                protocol_args_text: Default::default(),
                type_param_fn_bounds: Default::default(),
            });
        }
        module.types.push(desc);
    }

    let body = [
        Instruction::CallV {
            dst: Reg(2),
            receiver: Reg(0),
            vtable_slot: slot,
            args: RegRange::new(Reg(1), 1),
        },
        Instruction::Ret { value: Reg(2) },
    ];
    let offset = module.bytecode.len() as u32;
    encode_instructions(&body, &mut module.bytecode);
    let len = module.bytecode.len() as u32 - offset;
    module.functions[0].bytecode_offset = offset;
    module.functions[0].bytecode_length = len;
    module.functions[0].register_count = 4;
    let recv_name = module.intern_string("recv");
    let x_name = module.intern_string("x");
    module.functions[0].params.push(ParamDescriptor {
        name: recv_name,
        type_ref: TypeRef::Concrete(ty_a),
        is_mut: false,
        default: None,
        type_name: Default::default(),
    });
    module.functions[0].params.push(ParamDescriptor {
        name: x_name,
        type_ref: TypeRef::Concrete(TypeId::INT),
        is_mut: false,
        default: None,
        type_name: Default::default(),
    });
    module.functions[0].return_type = TypeRef::Concrete(TypeId::INT);
    module.header.type_table_count = module.types.len() as u32;
    module.header.function_table_count = module.functions.len() as u32;
    module.header.bytecode_size = module.bytecode.len() as u32;
    (module, ty_a, ty_b)
}

#[test]
fn callv_llvm_executes_two_protocol_packed_slot_and_cross_lowers_cleanly() {
    Target::initialize_native(&InitializationConfig::default()).unwrap();

    // 1. Native execution on host for protocol 0 member 1 AND protocol 1 member 1 (with archive remap).
    for (slot, remap, exp_a, exp_b) in [
        (1u32, false, 25i64, 2005i64),
        ((1 << 16) | 1, false, 205, 4005),
        ((1 << 16) | 1, true, 205, 4005),
    ] {
        let (vbc, ty_a, ty_b) = build_module(slot, remap);
        let context = Context::create();
        let config = LoweringConfig::new("callv_exec");
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&vbc)
            .expect("valid two-protocol CallV module must lower");
        let llvm_mod = lowering.module();
        let entry_fn = llvm_mod
            .get_function("dispatch_entry")
            .expect("dispatch_entry must exist");
        let ir = entry_fn.print_to_string().to_string();
        assert!(ir.contains("switch i32"), "expected ObjectHeader type_id switch:\n{ir}");
        assert!(ir.contains("@llvm.trap("), "expected fail-closed trap arm:\n{ir}");
        llvm_mod.verify().unwrap();

        let entry_ty = entry_fn.get_type();
        let engine = jit::prepare(llvm_mod.clone(), &[("dispatch_entry", entry_ty)])
            .expect("JIT prepare must materialize dispatch_entry cleanly");
        // SAFETY: dispatch_entry takes (ptr-as-i64/ptr, i64) and returns i64.
        let func = unsafe {
            engine.get_function::<unsafe extern "C" fn(*const u32, i64) -> i64>("dispatch_entry")
        }
        .unwrap();
        let header_a: [u32; 6] = [ty_a.0, 1, 0, 32, 0, 0];
        let header_b: [u32; 6] = [ty_b.0, 1, 0, 32, 0, 0];
        unsafe {
            assert_eq!(func.call(header_a.as_ptr(), 5), exp_a);
            assert_eq!(func.call(header_b.as_ptr(), 5), exp_b);
        }
    }

    // 2. Cross-target IR lowering verification (Darwin ARM64, Linux x86_64, Windows x86_64).
    for triple in [
        "aarch64-apple-darwin",
        "x86_64-unknown-linux-gnu",
        "x86_64-pc-windows-msvc",
    ] {
        let (vbc, _, _) = build_module((1 << 16) | 1, true);
        let context = Context::create();
        let mut config = LoweringConfig::new("callv_cross");
        config.target_triple = Some(triple.into());
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&vbc)
            .unwrap_or_else(|e| panic!("cross lowering failed for {triple}: {e}"));
        let llvm_mod = lowering.module();
        llvm_mod.set_triple(&TargetTriple::create(triple));
        llvm_mod.verify().unwrap();
    }
}

#[test]
fn callv_llvm_negative_controls_reject_missing_slot_sentinel_abi_mismatch_and_scalar_receiver() {
    // 1. Missing protocol (protocol 3) and missing member (member 9) fail closed.
    for bad_slot in [(3u32 << 16) | 0, (1u32 << 16) | 9] {
        let (vbc, _, _) = build_module(bad_slot, false);
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(&context, LoweringConfig::new("callv_missing"));
        assert!(
            lowering.lower_module(&vbc).is_err(),
            "missing CallV slot {bad_slot:#x} must fail closed"
        );
    }

    // 2. All-sentinel (`u32::MAX`) slot fails closed.
    {
        let (mut vbc, _, _) = build_module((1 << 16) | 1, false);
        vbc.types[0].protocols[1].methods[1] = u32::MAX;
        vbc.types[1].protocols[1].methods[1] = u32::MAX;
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(&context, LoweringConfig::new("callv_sentinel"));
        assert!(
            lowering.lower_module(&vbc).is_err(),
            "u32::MAX empty protocol slot must fail closed"
        );
    }

    // 3. ABI arity mismatch (CallV passes 0 extra args, target expects 2 params) fails closed.
    {
        let (mut vbc, _, _) = build_module((1 << 16) | 1, false);
        let bad_body = [
            Instruction::CallV {
                dst: Reg(2),
                receiver: Reg(0),
                vtable_slot: (1 << 16) | 1,
                args: RegRange::new(Reg(1), 0), // supplies only receiver (1), target needs 2
            },
            Instruction::Ret { value: Reg(2) },
        ];
        let offset = vbc.bytecode.len() as u32;
        encode_instructions(&bad_body, &mut vbc.bytecode);
        vbc.functions[0].bytecode_offset = offset;
        vbc.functions[0].bytecode_length = vbc.bytecode.len() as u32 - offset;
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(&context, LoweringConfig::new("callv_arity"));
        assert!(
            lowering.lower_module(&vbc).is_err(),
            "CallV ABI arity mismatch must fail closed"
        );
    }

    // 4. Scalar float receiver representation fails closed (no silent const-zero fallback).
    {
        let (vbc, _, _) = build_module((1 << 16) | 1, false);
        let context = Context::create();
        let llvm_mod = context.create_module("callv_bad_recv");
        let i64_ty = context.i64_type();
        let fn_ty = i64_ty.fn_type(&[i64_ty.into(), i64_ty.into()], false);
        // Declare target functions so only receiver representation is tested.
        for f in &vbc.functions {
            let name = vbc.get_string(f.name).unwrap();
            llvm_mod.add_function(name, fn_ty, None);
        }
        let probe = llvm_mod.add_function("probe", i64_ty.fn_type(&[], false), None);
        let mut ctx = FunctionContext::with_vbc_module(&context, &llvm_mod, &vbc, probe, "probe");
        ctx.builder()
            .position_at_end(context.append_basic_block(probe, "entry"));
        ctx.set_register(0, context.f64_type().const_float(3.5).into());
        ctx.set_register(1, i64_ty.const_int(5, false).into());
        let instr = Instruction::CallV {
            dst: Reg(2),
            receiver: Reg(0),
            vtable_slot: (1 << 16) | 1,
            args: RegRange::new(Reg(1), 1),
        };
        assert!(
            lower_instruction(&mut ctx, &instr).is_err(),
            "CallV on scalar float receiver must fail closed instead of returning 0"
        );
    }
}
