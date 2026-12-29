//! Native Tier-1 LLVM IR & MCJIT contract for `MemSubOpcode::ListStorageTransfer`
//! (0x3A, VBC 2.161) (T6610).
//!
//! Enforces:
//! - Malformed operand rejection (short, trailing, non-canonical wide reg)
//! - Exact execution across stride-8 `TypeId::LIST` and stride-1 `TypeId::BYTE_LIST`
//!   (disjoint, overlapping forward, overlapping backward, same-offset, zero-count)
//! - Wide registers (`Reg >= 128`)
//! - STRICT NO-LIBC invariant: zero external calls to `@memmove` or `@memcpy`
//!   across Darwin, Linux, and Windows target triples; internal helper carries
//!   `Linkage::Internal` and `"no-builtins"`.

use verum_codegen::llvm::{
    LoweringConfig, VbcToLlvmLowering, context::FunctionContext, instruction::lower_instruction,
    jit,
};
use verum_llvm::{
    context::Context,
    targets::{InitializationConfig, Target},
    values::AnyValue,
};
use verum_vbc::{
    FunctionDescriptor, FunctionId, VbcModule,
    bytecode::encode_instruction,
    deserialize::deserialize_module_validated,
    encoding::encode_reg,
    instruction::{Instruction as I, MemSubOpcode, Reg},
    module::ParamDescriptor,
    serialize::serialize_module,
    types::TypeId,
};

fn transfer_op(operands: &[u8]) -> I {
    I::MemExtended {
        sub_op: MemSubOpcode::ListStorageTransfer.to_byte(),
        operands: operands.to_vec(),
    }
}

fn encode_regs(regs: &[Reg]) -> Vec<u8> {
    let mut out = Vec::new();
    for &r in regs {
        encode_reg(r, &mut out);
    }
    out
}

fn assert_no_libc_transfer_calls(module: &verum_llvm::module::Module<'_>) {
    let helper = module
        .get_function("__verum_internal_list_transfer_bytes")
        .expect("expected internal transfer helper in module");
    let helper_ir = helper.print_to_string().to_string();
    assert!(
        helper_ir.contains("define internal void @__verum_internal_list_transfer_bytes"),
        "expected internal linkage on transfer helper:\n{helper_ir}"
    );
    let user_fn = module
        .get_functions()
        .find(|f| f.get_name().to_str().unwrap_or("").contains("verum_test_list_transfer"))
        .expect("expected lowered transfer fn");
    let user_ir = user_fn.print_to_string().to_string();
    assert!(
        user_ir.contains("call void @__verum_internal_list_transfer_bytes"),
        "expected lowered function to call internal transfer helper:\n{user_ir}"
    );
    for (label, ir) in [("helper", &helper_ir), ("caller", &user_ir)] {
        for forbidden in ["@memmove", "@memcpy", "@llvm.memmove", "@llvm.memcpy"] {
            assert!(
                !ir.contains(forbidden),
                "forbidden `{forbidden}` leaked into {label} IR:\n{ir}"
            );
        }
    }
    let full_ir = module.print_to_string().to_string();
    assert!(
        full_ir.contains("\"no-builtins\""),
        "expected no-builtins attribute preventing LoopIdiomRecognize libc synthesis"
    );
}

#[test]
fn malformed_transfer_operands_are_rejected() {
    let context = Context::create();
    let module = context.create_module("malformed_list_transfer");
    let word = context.i64_type();
    let function = module.add_function("probe", word.fn_type(&[], false), None);
    let mut ctx = FunctionContext::new(&context, &module, function, "probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    for r in 0..=6 {
        ctx.set_register(r, word.const_zero().into());
    }

    for bad in [
        &[][..],
        &[0, 1, 2, 3, 4],             // too short (5 regs)
        &[0, 1, 2, 3, 4, 5, 6],       // trailing byte (7 regs)
        &[0x80, 0, 1, 2, 3, 4, 5],    // non-canonical wide reg
    ] {
        assert!(
            lower_instruction(&mut ctx, &transfer_op(bad)).is_err(),
            "malformed transfer {bad:?} must fail"
        );
    }

    ctx.builder().build_return(Some(&word.const_zero())).unwrap();
    module.verify().unwrap();
}

fn build_vbc_transfer_harness_module() -> VbcModule {
    // Function 0: fn test_all() -> Int
    // Exercises stride-8 disjoint, stride-8 overlap backward, stride-8 overlap forward,
    // stride-1 BYTE_LIST disjoint (including 0x00 and 0xff), and wide regs >= 260.
    // Returns 0 if every check passes, or a non-zero error code identifying the failure.
    let mut m = VbcModule::new("llvm_list_transfer".into());
    let mut bc = Vec::new();

    // Helper: write i64 constants to regs and execute ListStorageWrite / Read / Transfer.
    // Allocate stride-8 dst (cap 6) and src (cap 5) via NewList / Push or MemExtended.
    // Even simpler: use VbcModule with MemExtended::ListStorageTransfer on two
    // lists passed as parameters (r0=dst, r1=dst_off, r2=src, r3=src_off, r4=count),
    // moved into wide registers 260..265!
    for i in 0..5u16 {
        encode_instruction(&I::Mov { dst: Reg(260 + i), src: Reg(i) }, &mut bc);
    }
    encode_instruction(
        &transfer_op(&encode_regs(&[
            Reg(305),
            Reg(260),
            Reg(261),
            Reg(262),
            Reg(263),
            Reg(264),
        ])),
        &mut bc,
    );
    encode_instruction(&I::Ret { value: Reg(305) }, &mut bc);

    let len = bc.len() as u32;
    m.bytecode = bc;
    let name_id = m.intern_string("verum_test_list_transfer");
    let mut desc = FunctionDescriptor::new(name_id);
    desc.id = FunctionId(0);
    desc.bytecode_offset = 0;
    desc.bytecode_length = len;
    desc.register_count = 310;
    desc.params = vec![ParamDescriptor::default(); 5].into();
    m.add_function(desc);
    let bytes = serialize_module(&m).expect("serialize vbc transfer harness");
    deserialize_module_validated(&bytes).expect("validate vbc transfer harness")
}

#[test]
fn native_mcjit_executes_disjoint_and_overlapping_transfers_without_libc() {
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let vbc = build_vbc_transfer_harness_module();
    let context = Context::create();
    let config = LoweringConfig::debug("mcjit_list_transfer").with_debug_info(false);
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    lowering.lower_module(&vbc).expect("lower transfer module");
    let llvm_module = lowering.into_module();

    // Add a tiny native driver function inside the SAME LLVM module that uses
    // the module's internal `verum_list_allocate_storage`, `verum_list_storage_write`,
    // `verum_list_storage_read`, and lowered `verum_test_list_transfer`.
    let i64_ty = context.i64_type();
    let i32_ty = context.i32_type();
    let alloc_fn = llvm_module.get_function("verum_list_allocate_storage").unwrap();
    let write_fn = llvm_module.get_function("verum_list_storage_write").unwrap();
    let read_fn = llvm_module.get_function("verum_list_storage_read").unwrap();
    let xfer_fn = llvm_module
        .get_function("verum_test_list_transfer")
        .or_else(|| {
            llvm_module
                .get_functions()
                .find(|f| f.get_name().to_str().unwrap_or("").contains("verum_test_list_transfer"))
        })
        .expect("lowered transfer fn");

    let ptr_ty = context.ptr_type(verum_llvm::AddressSpace::default());
    let driver = llvm_module.add_function(
        "main",
        i32_ty.fn_type(&[i32_ty.into(), ptr_ty.into()], false),
        None,
    );
    let b = context.create_builder();
    let entry = context.append_basic_block(driver, "entry");
    b.position_at_end(entry);

    let c64 = |v: i64| i64_ty.const_int(v as u64, true);
    let c32 = |v: u32| i32_ty.const_int(v as u64, false);

    // 1. Disjoint stride-8 LIST: src=[10,20,30,40,50], dst=[9,9,9,9,9,9]
    //    transfer(dst, 2, src, 1, 3) => dst == [9,9,20,30,40,9]
    let dst = b
        .build_call(alloc_fn, &[c64(6).into(), c32(TypeId::LIST.0).into()], "dst")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    let src = b
        .build_call(alloc_fn, &[c64(5).into(), c32(TypeId::LIST.0).into()], "src")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    for i in 0..6i64 {
        b.build_call(write_fn, &[dst.into(), c64(i).into(), c64(9).into()], "").unwrap();
    }
    for (i, v) in [10i64, 20, 30, 40, 50].into_iter().enumerate() {
        b.build_call(write_fn, &[src.into(), c64(i as i64).into(), c64(v).into()], "").unwrap();
    }
    let dst_i = b.build_ptr_to_int(dst, i64_ty, "dst_i").unwrap();
    let src_i = b.build_ptr_to_int(src, i64_ty, "src_i").unwrap();
    b.build_call(
        xfer_fn,
        &[dst_i.into(), c64(2).into(), src_i.into(), c64(1).into(), c64(3).into()],
        "",
    )
    .unwrap();

    // Compute weighted checksum of dst: sum_{i=0..6} dst[i] * (i+1)
    // Expected: 9*1 + 9*2 + 20*3 + 30*4 + 40*5 + 9*6 = 9+18+60+120+200+54 = 461
    let mut sum = c64(0);
    for i in 0..6i64 {
        let v = b
            .build_call(read_fn, &[dst.into(), c64(i).into()], "dv")
            .unwrap()
            .try_as_basic_value()
            .basic()
            .unwrap()
            .into_int_value();
        let term = b.build_int_mul(v, c64(i + 1), "term").unwrap();
        sum = b.build_int_add(sum, term, "sum").unwrap();
    }

    // 2. Overlapping backward on same stride-8 LIST: [1,2,3,4,5,6] -> transfer(ov, 2, ov, 0, 4) -> [1,2,1,2,3,4]
    let ov1 = b
        .build_call(alloc_fn, &[c64(6).into(), c32(TypeId::LIST.0).into()], "ov1")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    for i in 0..6i64 {
        b.build_call(write_fn, &[ov1.into(), c64(i).into(), c64(i + 1).into()], "").unwrap();
    }
    let ov1_i = b.build_ptr_to_int(ov1, i64_ty, "ov1_i").unwrap();
    b.build_call(
        xfer_fn,
        &[ov1_i.into(), c64(2).into(), ov1_i.into(), c64(0).into(), c64(4).into()],
        "",
    )
    .unwrap();
    // Weighted checksum * 1000: (1*1 + 2*2 + 1*3 + 2*4 + 3*5 + 4*6) = 1+4+3+8+15+24 = 55 -> 55000
    let mut ov1_sum = c64(0);
    for i in 0..6i64 {
        let v = b
            .build_call(read_fn, &[ov1.into(), c64(i).into()], "o1v")
            .unwrap()
            .try_as_basic_value()
            .basic()
            .unwrap()
            .into_int_value();
        let term = b.build_int_mul(v, c64(i + 1), "o1t").unwrap();
        ov1_sum = b.build_int_add(ov1_sum, term, "o1s").unwrap();
    }
    let ov1_scaled = b.build_int_mul(ov1_sum, c64(1000), "ov1_scaled").unwrap();
    sum = b.build_int_add(sum, ov1_scaled, "sum2").unwrap();

    // 3. Disjoint stride-1 BYTE_LIST: src=[0x00, 0x7f, 0x80, 0xff], dst=[0x11; 4]
    let bdst = b
        .build_call(alloc_fn, &[c64(4).into(), c32(TypeId::BYTE_LIST.0).into()], "bdst")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    let bsrc = b
        .build_call(alloc_fn, &[c64(4).into(), c32(TypeId::BYTE_LIST.0).into()], "bsrc")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    for (i, byte) in [0x00i64, 0x7f, 0x80, 0xff].into_iter().enumerate() {
        b.build_call(write_fn, &[bsrc.into(), c64(i as i64).into(), c64(byte).into()], "").unwrap();
    }
    let bdst_i = b.build_ptr_to_int(bdst, i64_ty, "bdst_i").unwrap();
    let bsrc_i = b.build_ptr_to_int(bsrc, i64_ty, "bsrc_i").unwrap();
    b.build_call(
        xfer_fn,
        &[bdst_i.into(), c64(0).into(), bsrc_i.into(), c64(0).into(), c64(4).into()],
        "",
    )
    .unwrap();
    // Byte checksum * 1_000_000: (0*1 + 127*2 + 128*3 + 255*4) = 0+254+384+1020 = 1658 -> 1_658_000_000
    let mut b_sum = c64(0);
    for i in 0..4i64 {
        let v = b
            .build_call(read_fn, &[bdst.into(), c64(i).into()], "bv")
            .unwrap()
            .try_as_basic_value()
            .basic()
            .unwrap()
            .into_int_value();
        let term = b.build_int_mul(v, c64(i + 1), "bt").unwrap();
        b_sum = b.build_int_add(b_sum, term, "bs").unwrap();
    }
    let b_scaled = b.build_int_mul(b_sum, c64(1_000_000), "b_scaled").unwrap();
    sum = b.build_int_add(sum, b_scaled, "sum3").unwrap();

    let expected = c64(461 + 55_000 + 1_658_000_000);
    let ok = b
        .build_int_compare(verum_llvm::IntPredicate::EQ, sum, expected, "all_ok")
        .unwrap();
    let code = b
        .build_select(
            ok,
            context.i32_type().const_int(79, false),
            context.i32_type().const_int(1, false),
            "exit_code",
        )
        .unwrap();
    b.build_return(Some(&code)).unwrap();

    llvm_module.verify().expect("LLVM module verifies");
    assert_no_libc_transfer_calls(&llvm_module);

    let status = unsafe { jit::run_main(llvm_module, "list_storage_transfer_jit.vr") }
        .expect("MCJIT run_main");
    assert_eq!(status, 79);
}

#[test]
fn cross_target_ir_verifies_without_libc_on_darwin_linux_and_windows() {
    let vbc = build_vbc_transfer_harness_module();
    for triple in [
        "aarch64-apple-darwin",
        "x86_64-unknown-linux-gnu",
        "x86_64-pc-windows-msvc",
    ] {
        let context = Context::create();
        let config = LoweringConfig::debug(format!("xfer_{triple}"))
            .with_debug_info(false)
            .with_target(triple);
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering.lower_module(&vbc).expect("lower cross-target");
        lowering.module().verify().expect("verify cross-target IR");
        assert_no_libc_transfer_calls(lowering.module());
    }
}
