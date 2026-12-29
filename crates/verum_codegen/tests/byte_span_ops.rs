//! Native Tier-1 LLVM IR & MCJIT contract for `MemSubOpcode::BytesFindByte`
//! (0x38), `MemSubOpcode::BytesCmp` (0x39), and libc-free `SystemSubOpcode::CMemcmp`
//! (0x46) (T6609).
//!
//! Enforces:
//! - Exact match with unsigned byte semantics across stride-1 and stride-8 views
//! - Embedded NUL, high bytes (0x80..=0xff), UTF-8, overlapping buffers, wide regs
//! - Checked subrange & needle guards with `@llvm.trap()`
//! - STRICT NO-LIBC invariant: zero external calls to `@memchr`, `@memcmp`, or `@bcmp`
//!   across Darwin, Linux, and Windows target triples.

use verum_codegen::llvm::{
    LoweringConfig, VbcToLlvmLowering, context::FunctionContext, instruction::lower_instruction,
    jit,
};
use verum_llvm::{
    OptimizationLevel,
    context::Context,
    targets::{InitializationConfig, Target},
};
use verum_vbc::{
    bytecode::{decode_instruction, encode_instruction},
    encoding::encode_reg,
    instruction::{Instruction, MemSubOpcode, Reg, SystemSubOpcode},
    types::TypeId,
};

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

fn find_op(operands: &[u8]) -> Instruction {
    Instruction::MemExtended {
        sub_op: MemSubOpcode::BytesFindByte.to_byte(),
        operands: operands.to_vec(),
    }
}

fn cmp_op(operands: &[u8]) -> Instruction {
    Instruction::MemExtended {
        sub_op: MemSubOpcode::BytesCmp.to_byte(),
        operands: operands.to_vec(),
    }
}

fn cmemcmp_op(operands: &[u8]) -> Instruction {
    Instruction::FfiExtended {
        sub_op: SystemSubOpcode::CMemcmp.to_byte(),
        operands: operands.to_vec(),
    }
}

fn assert_no_libc_byte_calls(ir: &str) {
    for forbidden in ["@memchr", "@memcmp", "@bcmp", "declare i32 @memcmp", "declare ptr @memchr"] {
        assert!(
            !ir.contains(forbidden),
            "forbidden libc symbol `{forbidden}` leaked into AOT IR:\n{ir}"
        );
    }
}

#[test]
fn malformed_registers_and_float_operands_are_rejected() {
    let context = Context::create();
    let module = context.create_module("malformed_bytes");
    let word = context.i64_type();
    let function = module.add_function("probe", word.fn_type(&[], false), None);
    let mut ctx = FunctionContext::new(&context, &module, function, "probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    for r in 1..=6 {
        ctx.set_register(r, word.const_zero().into());
    }
    ctx.set_register(7, context.f64_type().const_zero().into());

    // Malformed BytesFindByte
    for bad in [
        &[][..],
        &[0, 1, 2, 3],             // too short
        &[0, 1, 2, 3, 4, 5],       // trailing byte
        &[0x80, 0, 1, 2, 3, 4],    // non-canonical wide reg
        &[0, 7, 2, 3, 4],          // float haystack
        &[0, 1, 7, 3, 4],          // float start
        &[0, 1, 2, 7, 4],          // float len
        &[0, 1, 2, 3, 7],          // float needle
    ] {
        assert!(lower_instruction(&mut ctx, &find_op(bad)).is_err(), "find {bad:?}");
    }

    // Malformed BytesCmp
    for bad in [
        &[][..],
        &[0, 1, 2, 3, 4, 5],          // too short
        &[0, 1, 2, 3, 4, 5, 6, 0],    // trailing byte
        &[0x80, 0, 1, 2, 3, 4, 5, 6], // non-canonical wide reg
        &[0, 7, 2, 3, 4, 5, 6],       // float lhs
        &[0, 1, 2, 3, 7, 5, 6],       // float rhs
    ] {
        assert!(lower_instruction(&mut ctx, &cmp_op(bad)).is_err(), "cmp {bad:?}");
    }

    // Malformed CMemcmp
    for bad in [&[][..], &[0, 1, 2], &[0, 1, 2, 3, 4], &[0x80, 0, 1, 2, 3]] {
        assert!(lower_instruction(&mut ctx, &cmemcmp_op(bad)).is_err(), "cmemcmp {bad:?}");
    }

    ctx.builder().build_return(Some(&word.const_zero())).unwrap();
    module.verify().unwrap();
}

#[test]
fn wide_register_find_cmp_and_cmemcmp_execute_natively_without_libc() {
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let context = Context::create();
    let module = context.create_module("byte_ops_native");
    let word = context.i64_type();

    // 1) BytesFindByte with wide registers (257..260) and aliasing dst == haystack.
    for (name, dst) in [("find_direct", 310u16), ("find_alias", 257u16)] {
        let f = module.add_function(
            name,
            word.fn_type(&[word.into(), word.into(), word.into(), word.into()], false),
            None,
        );
        let mut ctx = FunctionContext::new(&context, &module, f, name);
        ctx.builder()
            .position_at_end(context.append_basic_block(f, "entry"));
        for (i, reg) in [257u16, 258, 259, 260].into_iter().enumerate() {
            ctx.set_register(reg, f.get_nth_param(i as u32).unwrap());
        }
        let mut ops = vec![];
        for r in [dst, 257, 258, 259, 260] {
            encode_reg(Reg(r), &mut ops);
        }
        let mut instr = find_op(&ops);
        let mut wire = vec![];
        encode_instruction(&instr, &mut wire);
        let mut off = 0;
        instr = decode_instruction(&wire, &mut off).unwrap();
        assert_eq!(off, wire.len());
        lower_instruction(&mut ctx, &instr).unwrap();
        let ret = ctx.get_register(dst).unwrap();
        ctx.builder().build_return(Some(&ret)).unwrap();
    }

    // 2) BytesCmp with wide registers (260..265) and aliasing dst == lhs.
    for (name, dst) in [("cmp_direct", 320u16), ("cmp_alias", 260u16)] {
        let f = module.add_function(
            name,
            word.fn_type(
                &[word.into(), word.into(), word.into(), word.into(), word.into(), word.into()],
                false,
            ),
            None,
        );
        let mut ctx = FunctionContext::new(&context, &module, f, name);
        ctx.builder()
            .position_at_end(context.append_basic_block(f, "entry"));
        for (i, reg) in [260u16, 261, 262, 263, 264, 265].into_iter().enumerate() {
            ctx.set_register(reg, f.get_nth_param(i as u32).unwrap());
        }
        let mut ops = vec![];
        for r in [dst, 260, 261, 262, 263, 264, 265] {
            encode_reg(Reg(r), &mut ops);
        }
        let mut instr = cmp_op(&ops);
        let mut wire = vec![];
        encode_instruction(&instr, &mut wire);
        let mut off = 0;
        instr = decode_instruction(&wire, &mut off).unwrap();
        assert_eq!(off, wire.len());
        lower_instruction(&mut ctx, &instr).unwrap();
        let ret = ctx.get_register(dst).unwrap();
        ctx.builder().build_return(Some(&ret)).unwrap();
    }

    // 3) CMemcmp with wide registers (>= 128) and zero libc calls.
    {
        let f = module.add_function(
            "raw_cmemcmp",
            word.fn_type(&[word.into(), word.into(), word.into()], false),
            None,
        );
        let mut ctx = FunctionContext::new(&context, &module, f, "raw_cmemcmp");
        ctx.builder()
            .position_at_end(context.append_basic_block(f, "entry"));
        for (i, reg) in [280u16, 281, 282].into_iter().enumerate() {
            ctx.set_register(reg, f.get_nth_param(i as u32).unwrap());
        }
        let mut ops = vec![];
        for r in [290u16, 280, 281, 282] {
            encode_reg(Reg(r), &mut ops);
        }
        lower_instruction(&mut ctx, &cmemcmp_op(&ops)).unwrap();
        let ret = ctx.get_register(290).unwrap();
        ctx.builder().build_return(Some(&ret)).unwrap();
    }

    module.verify().unwrap();
    let ir = module.print_to_string().to_string();
    assert_no_libc_byte_calls(&ir);
    assert!(ir.contains("@llvm.trap("), "{ir}");
    assert!(ir.contains("\"no-builtins\""), "{ir}");
    assert!(ir.contains("define internal i64 @__verum_internal_bytes_find_byte"), "{ir}");
    assert!(ir.contains("define internal i64 @__verum_internal_bytes_cmp"), "{ir}");

    let engine = module
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();

    let data = [0x5au8, 0x00, 0x7f, 0x80, 0xff, 0xc3, 0xa9, 0x00, 0x61];
    let words = data.map(|b| 0xabcd_9876_5432_1000u64 | u64::from(b));
    let bytes = &data[1..data.len() - 1]; // [0x00, 0x7f, 0x80, 0xff, 0xc3, 0xa9, 0x00]
    let ptr = bytes.as_ptr() as u64;
    let slots = words[1..].as_ptr() as u64;
    let len = bytes.len() as u64;

    let views = [
        [ptr, len, 1, 0, 0, 0],
        [slots, len, 8, 0, 0, 0],
        [slots, len, 0, 0, 0, 0],
        [TypeId::BYTE_SLICE.0.into(), 0, 0, ptr, len, 0],
        [TypeId::TUPLE.0.into(), 0, 0, ptr, len, 0],
        [TypeId::BYTE_LIST.0.into(), 0, 0, len, len, ptr],
        [TypeId::LIST.0.into(), 0, 0, len, len, slots],
        [0, 0, 0, len, len, slots],
    ];

    for name in ["find_direct", "find_alias"] {
        let jit = unsafe {
            engine.get_function::<unsafe extern "C" fn(u64, i64, i64, i64) -> i64>(name)
        }
        .unwrap();
        for view in views {
            assert_eq!(unsafe { jit.call(view.as_ptr() as u64, 0, len as i64, 0x00) }, 0);
            assert_eq!(unsafe { jit.call(view.as_ptr() as u64, 1, (len - 1) as i64, 0x00) }, 6);
            assert_eq!(unsafe { jit.call(view.as_ptr() as u64, 0, len as i64, 0x80) }, 2);
            assert_eq!(unsafe { jit.call(view.as_ptr() as u64, 3, 3, 0xa9) }, 5);
            assert_eq!(unsafe { jit.call(view.as_ptr() as u64, 1, 3, 0x5a) }, -1);
            assert_eq!(unsafe { jit.call(view.as_ptr() as u64, len as i64, 0, 0x00) }, -1);
        }
        // Null empty cells
        for empty in [
            [0, 0, 1, len, len, slots],
            [0, 0, 8, len, len, slots],
            [TypeId::BYTE_SLICE.0.into(), 0, 0, 0, 0, 0],
            [TypeId::LIST.0.into(), 0, 0, 0, 0, 0],
        ] {
            assert_eq!(unsafe { jit.call(empty.as_ptr() as u64, 0, 0, 0x00) }, -1);
        }
    }

    for name in ["cmp_direct", "cmp_alias"] {
        let jit = unsafe {
            engine.get_function::<unsafe extern "C" fn(u64, i64, i64, u64, i64, i64) -> i64>(name)
        }
        .unwrap();
        let v_packed = views[0];
        let v_slot = views[1];
        // Cross-stride equal comparison
        assert_eq!(
            unsafe {
                jit.call(
                    v_packed.as_ptr() as u64,
                    0,
                    len as i64,
                    v_slot.as_ptr() as u64,
                    0,
                    len as i64,
                )
            },
            0
        );
        // Unsigned comparison: 0x7f (idx 1) < 0x80 (idx 2) < 0xff (idx 3)
        assert_eq!(
            unsafe {
                jit.call(
                    v_packed.as_ptr() as u64,
                    1,
                    1,
                    v_slot.as_ptr() as u64,
                    2,
                    1,
                )
            },
            -1
        );
        assert_eq!(
            unsafe {
                jit.call(
                    v_slot.as_ptr() as u64,
                    3,
                    1,
                    v_packed.as_ptr() as u64,
                    2,
                    1,
                )
            },
            1
        );
        // Overlapping same-buffer comparison
        assert_eq!(
            unsafe {
                jit.call(
                    v_packed.as_ptr() as u64,
                    0,
                    4,
                    v_packed.as_ptr() as u64,
                    1,
                    4,
                )
            },
            -1 // [0x00, ...] < [0x7f, ...]
        );
        // Length tie-break on shared prefix
        assert_eq!(
            unsafe {
                jit.call(
                    v_packed.as_ptr() as u64,
                    0,
                    3,
                    v_slot.as_ptr() as u64,
                    0,
                    4,
                )
            },
            -1
        );
        assert_eq!(
            unsafe {
                jit.call(
                    v_slot.as_ptr() as u64,
                    0,
                    4,
                    v_packed.as_ptr() as u64,
                    0,
                    3,
                )
            },
            1
        );
    }

    // Native CMemcmp execution (unsigned compare + zero-size null pointers)
    let raw_cmp = unsafe {
        engine.get_function::<unsafe extern "C" fn(u64, u64, i64) -> i64>("raw_cmemcmp")
    }
    .unwrap();
    let a = [0x00u8, 0x7f, 0x01];
    let b = [0x00u8, 0x80, 0x01];
    assert_eq!(unsafe { raw_cmp.call(a.as_ptr() as u64, a.as_ptr() as u64, 3) }, 0);
    assert_eq!(unsafe { raw_cmp.call(a.as_ptr() as u64, b.as_ptr() as u64, 3) }, -1);
    assert_eq!(unsafe { raw_cmp.call(b.as_ptr() as u64, a.as_ptr() as u64, 3) }, 1);
    assert_eq!(unsafe { raw_cmp.call(0, 0, 0) }, 0);
}

#[test]
fn jit_source_runs_bytes_find_byte_and_bytes_cmp_on_utf8_with_nul_and_lowers_cross_target() {
    let input = source_image::specialize(source_image::module(
        r#"
        fn main() -> Int {
            let a: Text = "é\0z雪";
            let b: Text = "é\0z雪!";
            let ab = a.as_bytes();
            let bb = b.as_bytes();
            let nul_pos = @intrinsic("bytes_find_byte", ab, 0, 7, 0);
            let z_pos = @intrinsic("bytes_find_byte", ab, 3, 4, 122);
            let miss = @intrinsic("bytes_find_byte", ab, 0, 7, 33);
            let eq_prefix = @intrinsic("bytes_cmp", ab, 0, 7, bb, 0, 7);
            let lt_full = @intrinsic("bytes_cmp", ab, 0, 7, bb, 0, 8);
            let gt_full = @intrinsic("bytes_cmp", bb, 0, 8, ab, 0, 7);
            if nul_pos == 2 && z_pos == 3 && miss == -1 && eq_prefix == 0 && lt_full == -1 && gt_full == 1 {
                79
            } else {
                1
            }
        }
        "#,
    ));

    let id = input.find_function_by_name("main").unwrap();
    let body = input.get_function(id).unwrap().instructions.as_ref().unwrap();
    assert!(
        body.iter().any(|op| matches!(
            op,
            Instruction::MemExtended { sub_op, .. }
                if *sub_op == MemSubOpcode::BytesFindByte.to_byte()
        )),
        "expected MemExtended.BytesFindByte in VBC body: {body:?}"
    );
    assert!(
        body.iter().any(|op| matches!(
            op,
            Instruction::MemExtended { sub_op, .. }
                if *sub_op == MemSubOpcode::BytesCmp.to_byte()
        )),
        "expected MemExtended.BytesCmp in VBC body: {body:?}"
    );

    // Cross-target lowering verification (Darwin, Linux, Windows) with strict no-libc check.
    for target in [
        "aarch64-apple-darwin",
        "x86_64-unknown-linux-gnu",
        "x86_64-pc-windows-msvc",
    ] {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("byte_span_cross")
                .with_debug_info(false)
                .with_target(target),
        );
        lowering.lower_module(&input).unwrap();
        lowering.module().verify().unwrap();
        let ir = lowering.module().print_to_string().to_string();
        assert_no_libc_byte_calls(&ir);
        assert!(ir.contains("@__verum_internal_bytes_find_byte"), "{target}");
        assert!(ir.contains("@__verum_internal_bytes_cmp"), "{target}");
    }

    // Native MCJIT end-to-end execution.
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("byte_span_jit").with_debug_info(false),
    );
    lower.lower_module(&input).unwrap();
    lower.module().verify().unwrap();
    let status = unsafe { jit::run_main(lower.into_module(), "byte_span_jit.vr") }.unwrap();
    assert_eq!(status, 79);
}
