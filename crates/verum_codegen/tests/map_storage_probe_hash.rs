//! Native Tier-1 LLVM IR & MCJIT contract for `MemSubOpcode::MapProbeHash`
//! (0x3B, VBC 2.162) (T6610).
//!
//! Enforces:
//! - Malformed operand & layout immediate rejection
//! - Exact MCJIT execution across empty cap=0, hits, misses on EMPTY, tombstone
//!   skipping, wraparound, hash-collision continuation (`start_probed > 0`),
//!   full-table exhaustion, 63-bit hashes, and wide registers (`Reg >= 128`)
//! - STRICT NO-LIBC invariant across Darwin, Linux, and Windows target triples
//!   with `Linkage::Internal` and `"no-builtins"`.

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
};

fn probe_op(operands: &[u8]) -> I {
    I::MemExtended {
        sub_op: MemSubOpcode::MapProbeHash.to_byte(),
        operands: operands.to_vec(),
    }
}

fn encode_probe_operands(regs: [Reg; 5], slot_size: u8, hash_offset: u8) -> Vec<u8> {
    let mut out = Vec::new();
    for r in regs {
        encode_reg(r, &mut out);
    }
    out.push(slot_size);
    out.push(hash_offset);
    out
}

fn assert_no_libc_probe_calls(module: &verum_llvm::module::Module<'_>) {
    let helper = module
        .get_function("__verum_internal_map_probe_hash")
        .expect("expected internal map probe helper in module");
    let helper_ir = helper.print_to_string().to_string();
    assert!(
        helper_ir.contains("define internal i64 @__verum_internal_map_probe_hash"),
        "expected internal linkage on map probe helper:\n{helper_ir}"
    );
    let user_fn = module
        .get_functions()
        .find(|f| f.get_name().to_str().unwrap_or("").contains("verum_test_map_probe"))
        .expect("expected lowered map probe fn");
    let user_ir = user_fn.print_to_string().to_string();
    assert!(
        user_ir.contains("call i64 @__verum_internal_map_probe_hash"),
        "expected lowered function to call internal map probe helper:\n{user_ir}"
    );
    for (label, ir) in [("helper", &helper_ir), ("caller", &user_ir)] {
        for forbidden in ["@memchr", "@memcmp", "@bcmp", "@memmove", "@memcpy"] {
            assert!(
                !ir.contains(forbidden),
                "forbidden `{forbidden}` leaked into {label} IR:\n{ir}"
            );
        }
    }
    let full_ir = module.print_to_string().to_string();
    assert!(
        full_ir.contains("\"no-builtins\""),
        "expected no-builtins attribute preventing libc synthesis"
    );
}

#[test]
fn malformed_map_probe_operands_are_rejected() {
    let context = Context::create();
    let module = context.create_module("malformed_map_probe");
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
        &[0, 1, 2, 3, 4, 32],             // missing hash_offset
        &[0, 1, 2, 3, 4, 32, 16, 0],      // trailing byte
        &[0, 1, 2, 3, 4, 4, 0],           // slot_size < 8
        &[0, 1, 2, 3, 4, 12, 0],          // slot_size not multiple of 8
        &[0, 1, 2, 3, 4, 32, 4],          // hash_offset not multiple of 8
        &[0, 1, 2, 3, 4, 32, 32],         // hash_offset + 8 > slot_size
        &[0x80, 0, 1, 2, 3, 4, 32, 16],   // non-canonical wide reg
    ] {
        assert!(
            lower_instruction(&mut ctx, &probe_op(bad)).is_err(),
            "malformed map probe {bad:?} must fail"
        );
    }

    ctx.builder().build_return(Some(&word.const_zero())).unwrap();
    module.verify().unwrap();
}

fn build_vbc_map_probe_module() -> VbcModule {
    // fn verum_test_map_probe(entries, cap, start_probed, target_hash) -> Int
    // Moves args into wide registers >= 260 to exercise varlen reg encoding.
    let mut m = VbcModule::new("llvm_map_probe".into());
    let mut bc = Vec::new();
    for i in 0..4u16 {
        encode_instruction(&I::Mov { dst: Reg(260 + i), src: Reg(i) }, &mut bc);
    }
    encode_instruction(
        &probe_op(&encode_probe_operands(
            [Reg(305), Reg(260), Reg(261), Reg(262), Reg(263)],
            32,
            16,
        )),
        &mut bc,
    );
    encode_instruction(&I::Ret { value: Reg(305) }, &mut bc);

    let len = bc.len() as u32;
    m.bytecode = bc;
    let name_id = m.intern_string("verum_test_map_probe");
    let mut desc = FunctionDescriptor::new(name_id);
    desc.id = FunctionId(0);
    desc.bytecode_offset = 0;
    desc.bytecode_length = len;
    desc.register_count = 310;
    desc.params = vec![ParamDescriptor::default(); 4].into();
    m.add_function(desc);
    let bytes = serialize_module(&m).expect("serialize vbc map probe harness");
    deserialize_module_validated(&bytes).expect("validate vbc map probe harness")
}

#[test]
fn native_mcjit_executes_map_probe_hash_without_libc() {
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let vbc = build_vbc_map_probe_module();
    let context = Context::create();
    let config = LoweringConfig::debug("mcjit_map_probe").with_debug_info(false);
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    lowering.lower_module(&vbc).expect("lower map probe module");
    let llvm_module = lowering.into_module();

    assert_no_libc_probe_calls(&llvm_module);

    let i64_ty = context.i64_type();
    let i32_ty = context.i32_type();
    let ptr_ty = context.ptr_type(verum_llvm::AddressSpace::default());
    let probe_fn = llvm_module
        .get_functions()
        .find(|f| f.get_name().to_str().unwrap_or("").contains("verum_test_map_probe"))
        .expect("lowered map probe fn");

    let driver = llvm_module.add_function(
        "main",
        i32_ty.fn_type(&[i32_ty.into(), ptr_ty.into()], false),
        None,
    );
    let b = context.create_builder();
    let entry = context.append_basic_block(driver, "entry");
    b.position_at_end(entry);

    let c64 = |v: i64| i64_ty.const_int(v as u64, true);

    // Allocate 4 slots * 4 i64 words = 16 i64 words on stack (128 bytes).
    // Slot layout: [key, value, hash@word2 (byte 16), psl@word3]
    // slot 0: hash = 7
    // slot 1: hash = 7
    // slot 2: hash = 0 (EMPTY)
    // slot 3: hash = -1 (TOMBSTONE)
    let table_ty = i64_ty.array_type(16);
    let table = b.build_alloca(table_ty, "slots").unwrap();
    let hashes: [i64; 4] = [7, 7, 0, -1];
    for (slot_idx, h) in hashes.into_iter().enumerate() {
        let word_idx = (slot_idx * 4 + 2) as u64;
        let ptr = unsafe {
            b.build_in_bounds_gep(
                table_ty,
                table,
                &[c64(0), i64_ty.const_int(word_idx, false)],
                "h_ptr",
            )
            .unwrap()
        };
        b.build_store(ptr, c64(h)).unwrap();
    }
    let table_i = b.build_ptr_to_int(table, i64_ty, "table_i").unwrap();

    let call_probe = |use_table: bool, cap_v: i64, start_v: i64, hash_v: i64| {
        let entries_v = if use_table { table_i } else { c64(0) };
        b.build_call(
            probe_fn,
            &[entries_v.into(), c64(cap_v).into(), c64(start_v).into(), c64(hash_v).into()],
            "r",
        )
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_int_value()
    };

    // Case 1: empty cap=0, null entries -> -1
    let r1 = call_probe(false, 0, 0, 7);
    // Case 2: hash=7 starts at slot 3 (TOMBSTONE), skips to slot 0 (probed=1)
    let r2 = call_probe(true, 4, 0, 7);
    // Case 3: resume hash=7 at probed=2 -> slot 1 (probed=2)
    let r3 = call_probe(true, 4, 2, 7);
    // Case 4: resume hash=7 at probed=3 -> slot 2 (EMPTY) -> -1
    let r4 = call_probe(true, 4, 3, 7);
    // Case 5: hash=6 starts at slot 2 (EMPTY) -> -1
    let r5 = call_probe(true, 4, 0, 6);

    // Replace slot 2 with 63-bit hash 0x1234_5678_9ABC_DEF2 (low 2 bits == 2)
    let h_big: i64 = 1_311_768_467_463_790_322;
    let slot2_h_ptr = unsafe {
        b.build_in_bounds_gep(table_ty, table, &[c64(0), c64(2 * 4 + 2)], "s2_h").unwrap()
    };
    b.build_store(slot2_h_ptr, c64(h_big)).unwrap();
    // Case 6: hit h_big at probed=0
    let r6 = call_probe(true, 4, 0, h_big);
    // Case 7: miss on full table (no EMPTY) -> -1
    let r7 = call_probe(true, 4, 0, h_big + 4);

    // Weighted checksum:
    // r1(-1)*1 + r2(1)*2 + r3(2)*3 + r4(-1)*4 + r5(-1)*5 + r6(0)*6 + r7(-1)*7
    // = -1 + 2 + 6 - 4 - 5 + 0 - 7 = -9 -> add 109 => 100
    let mut acc = c64(109);
    for (w, r) in [(1, r1), (2, r2), (3, r3), (4, r4), (5, r5), (6, r6), (7, r7)] {
        let term = b.build_int_mul(r, c64(w), "t").unwrap();
        acc = b.build_int_add(acc, term, "acc").unwrap();
    }
    let exit = b.build_int_truncate(acc, i32_ty, "exit").unwrap();
    b.build_return(Some(&exit)).unwrap();

    llvm_module.verify().expect("verify MCJIT map probe module");

    let code = unsafe { jit::run_main(llvm_module, "map_storage_probe_hash_jit.vr") }
        .expect("MCJIT execute map probe");
    assert_eq!(code, 100, "all 7 MCJIT map probe cases must match exact expected checksum");
}

#[test]
fn cross_target_ir_emits_no_libc_for_darwin_linux_and_windows() {
    let vbc = build_vbc_map_probe_module();
    for triple in [
        "aarch64-apple-darwin",
        "x86_64-unknown-linux-gnu",
        "x86_64-pc-windows-msvc",
    ] {
        let context = Context::create();
        let config = LoweringConfig::debug("cross_target_map_probe")
            .with_debug_info(false)
            .with_target(triple);
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&vbc)
            .unwrap_or_else(|e| panic!("lower for {triple} failed: {e}"));
        let llvm_module = lowering.into_module();
        llvm_module
            .verify()
            .unwrap_or_else(|e| panic!("verify for {triple} failed: {e}"));
        assert_no_libc_probe_calls(&llvm_module);
    }
}
