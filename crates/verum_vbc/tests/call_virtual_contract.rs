//! Positive and negative contract tests for `Opcode::CallV` (`0x81`) in Tier-0
//! interpreter: two-protocol packed `(protocol << 16) | member` slots, sparse
//! TypeIds, archive remapping, checked header/ThinRef/FatRef receivers, and
//! fail-closed rejection of null, dangling, stale-generation, missing-slot, and
//! empty-sentinel slots (T6238).

use std::sync::Arc;

use verum_vbc::{
    Capabilities, FatRef, ThinRef, Value,
    bytecode::encode_instructions,
    instruction::{BinaryIntOp, Instruction, Reg, RegRange},
    interpreter::{Interpreter, InterpreterError},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    types::{ProtocolId, ProtocolImpl, TypeDescriptor, TypeId, TypeKind, TypeRef},
};

fn add_fn(
    module: &mut VbcModule,
    name: &str,
    param_count: usize,
    reg_count: u16,
    body: &[Instruction],
) -> FunctionId {
    let id = FunctionId(module.functions.len() as u32);
    let offset = module.bytecode.len() as u32;
    encode_instructions(body, &mut module.bytecode);
    let len = module.bytecode.len() as u32 - offset;
    let mut desc = FunctionDescriptor::new(module.intern_string(name));
    desc.id = id;
    desc.bytecode_offset = offset;
    desc.bytecode_length = len;
    desc.register_count = reg_count;
    for i in 0..param_count {
        desc.params.push(ParamDescriptor {
            name: module.intern_string(&format!("p{i}")),
            type_ref: TypeRef::Concrete(TypeId::INT),
            is_mut: false,
            default: None,
            type_name: Default::default(),
        });
    }
    module.functions.push(desc);
    id
}

fn add_const_method(module: &mut VbcModule, name: &str, delta: i64) -> FunctionId {
    // r0 = self, r1 = arg -> return arg + delta
    add_fn(
        module,
        name,
        2,
        4,
        &[
            Instruction::LoadI { dst: Reg(2), value: delta },
            Instruction::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(3),
                a: Reg(1),
                b: Reg(2),
            },
            Instruction::Ret { value: Reg(3) },
        ],
    )
}

fn build_two_protocol_module(slot: u32, with_archive_remap: bool) -> (VbcModule, TypeId, TypeId) {
    let mut module = VbcModule::new("callv_contract".to_string());
    // Reserve id 0 for entry (filled later after methods exist).
    let entry_name = module.intern_string("main");
    let mut placeholder = FunctionDescriptor::new(entry_name);
    placeholder.id = FunctionId(0);
    module.functions.push(placeholder);

    let a_p0_m0 = add_const_method(&mut module, "A.p0_m0", 10);
    let a_p0_m1 = add_const_method(&mut module, "A.p0_m1", 20);
    let a_p1_m0 = add_const_method(&mut module, "A.p1_m0", 100);
    let a_p1_m1 = add_const_method(&mut module, "A.p1_m1", 200);

    let b_p0_m0 = add_const_method(&mut module, "B.p0_m0", 1000);
    let b_p0_m1 = add_const_method(&mut module, "B.p0_m1", 2000);
    let b_p1_m0 = add_const_method(&mut module, "B.p1_m0", 3000);
    let b_p1_m1 = add_const_method(&mut module, "B.p1_m1", 4000);

    // Sparse TypeIds (non-contiguous user IDs)
    let ty_a = TypeId(701);
    let ty_b = TypeId(905);

    // Optional archive remapping band check: point protocol method to a band ID
    // remapped into `a_p1_m1` via `resolved_band_map`.
    let a_p1_m1_encoded = if with_archive_remap {
        let band_id = 0x2000_0001u32;
        module.resolved_band_map.insert(band_id, a_p1_m1);
        band_id
    } else {
        a_p1_m1.0
    };

    for (tid, name, p0, p1) in [
        (ty_a, "TypeA", vec![a_p0_m0.0, a_p0_m1.0], vec![a_p1_m0.0, a_p1_m1_encoded]),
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

    // Entry: r0 = receiver, r1 = arg -> CallV r2 = r0.slot(r1) -> Ret r2
    let entry_body = [
        Instruction::CallV {
            dst: Reg(2),
            receiver: Reg(0),
            vtable_slot: slot,
            args: RegRange::new(Reg(1), 1),
        },
        Instruction::Ret { value: Reg(2) },
    ];
    let offset = module.bytecode.len() as u32;
    encode_instructions(&entry_body, &mut module.bytecode);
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
    (module, ty_a, ty_b)
}

#[test]
fn callv_dispatches_two_protocol_packed_slots_across_heap_thinref_fatref_typeref_and_remap() {
    // Exercise identical member ordinals (member 1) on protocol 0 vs protocol 1:
    // slot (0 << 16) | 1 vs (1 << 16) | 1, plus archive band remapping.
    for (slot, remap, exp_a, exp_b) in [
        (0u32, false, 15i64, 1005i64),
        (1u32, false, 25, 2005),
        ((1 << 16) | 0, false, 105, 3005),
        ((1 << 16) | 1, false, 205, 4005),
        ((1 << 16) | 1, true, 205, 4005),
    ] {
        let (module, ty_a, ty_b) = build_two_protocol_module(slot, remap);
        let mut vm = Interpreter::new(Arc::new(module));
        let obj_a = vm.state.heap.alloc(ty_a, 8).unwrap();
        let obj_b = vm.state.heap.alloc(ty_b, 8).unwrap();

        // 1. Direct managed heap object receiver (header at offset 0 — pre-fix read -24 OOB!)
        let res_a = vm
            .execute_function_with_args(
                FunctionId(0),
                &[Value::from_ptr(obj_a.as_ptr() as *mut u8), Value::from_i64(5)],
            )
            .expect("heap object receiver A must dispatch cleanly");
        assert_eq!(res_a.try_as_i64(), Some(exp_a), "slot={slot:#x} remap={remap}");

        let res_b = vm
            .execute_function_with_args(
                FunctionId(0),
                &[Value::from_ptr(obj_b.as_ptr() as *mut u8), Value::from_i64(5)],
            )
            .expect("heap object receiver B must dispatch cleanly");
        assert_eq!(res_b.try_as_i64(), Some(exp_b), "slot={slot:#x} remap={remap}");

        // 2. Valid ThinRef receiver (pre-fix shadowed by `is_ptr()` -> SIGSEGV at 0xfff...fe8!)
        let thin_a = ThinRef::new(
            obj_a.as_ptr() as *mut u8,
            obj_a.header().generation,
            obj_a.header().epoch,
            Capabilities::READ_ONLY,
        );
        let res_thin = vm
            .execute_function_with_args(
                FunctionId(0),
                &[Value::from_thin_ref(thin_a), Value::from_i64(5)],
            )
            .expect("valid ThinRef receiver must dispatch cleanly");
        assert_eq!(res_thin.try_as_i64(), Some(exp_a));

        // 3. Valid FatRef receiver (pre-fix dead code shadowed by `is_ptr()` -> SIGSEGV!)
        let fat_b = FatRef::slice(
            obj_b.as_ptr() as *mut u8,
            obj_b.header().generation,
            obj_b.header().epoch,
            Capabilities::READ_ONLY,
            1,
        );
        let res_fat = vm
            .execute_function_with_args(
                FunctionId(0),
                &[Value::from_fat_ref(fat_b), Value::from_i64(5)],
            )
            .expect("valid FatRef receiver must dispatch cleanly");
        assert_eq!(res_fat.try_as_i64(), Some(exp_b));

        // 4. TypeRef receiver
        let res_ty = vm
            .execute_function_with_args(
                FunctionId(0),
                &[Value::from_type(ty_b), Value::from_i64(5)],
            )
            .expect("TypeRef receiver must dispatch cleanly");
        assert_eq!(res_ty.try_as_i64(), Some(exp_b));
    }
}

#[test]
fn callv_negative_controls_reject_null_stale_ref_missing_slot_sentinel_and_wrong_carrier() {
    // 1. Null receiver fails closed with NullPointer.
    {
        let (module, _, _) = build_two_protocol_module((1 << 16) | 1, false);
        let mut vm = Interpreter::new(Arc::new(module));
        let err = vm
            .execute_function_with_args(FunctionId(0), &[Value::nil(), Value::from_i64(1)])
            .expect_err("nil receiver must fail");
        assert!(
            matches!(err, InterpreterError::NullPointer | InterpreterError::NullPointerAt { .. }),
            "got {err:?}"
        );
    }

    // 2. Stale / freed ThinRef and freed direct heap pointer fail closed (no UAF/SIGSEGV).
    {
        let (module, ty_a, _) = build_two_protocol_module((1 << 16) | 1, false);
        let mut vm = Interpreter::new(Arc::new(module));
        let obj = vm.state.heap.alloc(ty_a, 8).unwrap();
        let stale_thin = Value::from_thin_ref(ThinRef::new(
            obj.as_ptr() as *mut u8,
            obj.header().generation.wrapping_add(1),
            obj.header().epoch,
            Capabilities::READ_ONLY,
        ));
        assert!(
            vm.execute_function_with_args(FunctionId(0), &[stale_thin, Value::from_i64(1)])
                .is_err(),
            "stale-generation ThinRef must fail closed"
        );
        let raw_ptr = Value::from_ptr(obj.as_ptr() as *mut u8);
        // SAFETY: `obj` was allocated directly by `vm.state.heap.alloc` above and is freed once to test UAF rejection.
        unsafe { vm.state.heap.free(obj); }
        assert!(
            vm.execute_function_with_args(FunctionId(0), &[raw_ptr, Value::from_i64(1)])
                .is_err(),
            "freed heap pointer must fail closed"
        );
    }

    // 3. Missing protocol index (protocol 2) and missing member index (member 5).
    for bad_slot in [(2u32 << 16) | 0, (1u32 << 16) | 5] {
        let (module, ty_a, _) = build_two_protocol_module(bad_slot, false);
        let mut vm = Interpreter::new(Arc::new(module));
        let obj = vm.state.heap.alloc(ty_a, 8).unwrap();
        let err = vm
            .execute_function_with_args(
                FunctionId(0),
                &[Value::from_ptr(obj.as_ptr() as *mut u8), Value::from_i64(1)],
            )
            .expect_err("missing protocol/member slot must fail closed");
        assert!(
            matches!(err, InterpreterError::InvalidFieldIndex { .. }),
            "slot={bad_slot:#x}: got {err:?}"
        );
    }

    // 4. Empty protocol slot sentinel `u32::MAX` rejected cleanly.
    {
        let (mut module, ty_a, _) = build_two_protocol_module((1 << 16) | 1, false);
        module.types[0].protocols[1].methods[1] = u32::MAX;
        let mut vm = Interpreter::new(Arc::new(module));
        let obj = vm.state.heap.alloc(ty_a, 8).unwrap();
        let err = vm
            .execute_function_with_args(
                FunctionId(0),
                &[Value::from_ptr(obj.as_ptr() as *mut u8), Value::from_i64(1)],
            )
            .expect_err("u32::MAX empty slot sentinel must fail closed");
        assert!(
            matches!(err, InterpreterError::InvalidFieldIndex { .. }),
            "got {err:?}"
        );
    }

    // 5. Non-heap raw pointer address rejected (no blind memory read).
    {
        let (module, _, _) = build_two_protocol_module(0, false);
        let mut vm = Interpreter::new(Arc::new(module));
        let mut stack_word: u64 = 701;
        let non_heap = Value::from_ptr((&mut stack_word as *mut u64).cast::<u8>());
        assert!(
            vm.execute_function_with_args(FunctionId(0), &[non_heap, Value::from_i64(1)])
                .is_err(),
            "non-heap raw pointer must fail closed"
        );
    }
}
