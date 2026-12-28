//! FxHash consumes bytes in order, regardless of the physical element width.
use verum_codegen::llvm::{
    LoweringConfig, VbcToLlvmLowering, context::FunctionContext, instruction::lower_instruction,
    jit,
};
use verum_llvm::{
    OptimizationLevel,
    context::Context,
    targets::{InitializationConfig, Target},
    values::AnyValue,
};
use verum_vbc::{
    bytecode::{decode_instruction, encode_instruction},
    encoding::{decode_reg, encode_reg},
    instruction::{ArithSubOpcode, Instruction, Reg, TextSubOpcode},
    types::TypeId,
};

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

fn fold(operands: &[u8]) -> Instruction {
    Instruction::ArithExtended {
        sub_op: ArithSubOpcode::FxHashBytes as u8,
        operands: operands.to_vec(),
    }
}

#[test]
fn byte_fold_rejects_malformed_registers_and_float_inputs() {
    let context = Context::create();
    let module = context.create_module("malformed");
    let word = context.i64_type();
    let function = module.add_function("probe", word.fn_type(&[], false), None);
    let mut ctx = FunctionContext::new(&context, &module, function, "probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(1, word.const_zero().into());
    ctx.set_register(2, word.const_zero().into());
    ctx.set_register(3, context.f64_type().const_zero().into());
    for bad in [
        &[][..],
        &[0x81],
        &[0, 1],
        &[0, 1, 0x81],
        &[0, 1, 2, 3],
        &[0x80, 0, 1, 2],
        &[0xc0, 0, 1, 2],
        &[0, 3, 2],
        &[0, 1, 3],
    ] {
        assert!(lower_instruction(&mut ctx, &fold(bad)).is_err(), "{bad:?}");
    }
    ctx.builder()
        .build_return(Some(&word.const_zero()))
        .unwrap();
    module.verify().unwrap();
}

#[test]
fn direct_and_serialized_wide_register_folds_observe_only_the_slice() {
    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let context = Context::create();
    let module = context.create_module("byte_folds");
    let word = context.i64_type();
    for (name, dst) in [("direct", 270), ("reuse_seed", 257), ("reuse_view", 300)] {
        let function =
            module.add_function(name, word.fn_type(&[word.into(), word.into()], false), None);
        let mut ctx = FunctionContext::new(&context, &module, function, name);
        ctx.builder()
            .position_at_end(context.append_basic_block(function, "entry"));
        ctx.set_register(257, function.get_nth_param(0).unwrap());
        ctx.set_register(300, function.get_nth_param(1).unwrap());
        let mut operands = vec![];
        for reg in [dst, 257, 300] {
            encode_reg(Reg(reg), &mut operands);
        }
        let mut op = fold(&operands);
        if name != "direct" {
            let mut wire = vec![];
            encode_instruction(&op, &mut wire);
            let mut offset = 0;
            op = decode_instruction(&wire, &mut offset).unwrap();
            assert_eq!(offset, wire.len());
        }
        lower_instruction(&mut ctx, &op).unwrap();
        let result = ctx.get_register(dst).unwrap();
        ctx.builder().build_return(Some(&result)).unwrap();
        let ir = function.print_to_string().to_string();
        assert!(ir.contains("@llvm.trap("), "{ir}");
        assert!(
            ir.lines()
                .filter(|l| l.contains("call "))
                .all(|l| l.contains("@llvm.")),
            "{ir}"
        );
    }
    module.verify().unwrap();
    let engine = module
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    let data = [0x5a_u8, 0, 0x80, 0xff, 0xc3, 0xa9, 0x23, 0x7f, 0x61];
    let words = data.map(|b| 0xabcd_9876_5432_1000u64 | u64::from(b));
    let bytes = &data[1..data.len() - 1];
    let ptr = bytes.as_ptr() as u64;
    let slots = words[1..].as_ptr() as u64;
    let len = bytes.len() as u64;
    for name in ["direct", "reuse_seed", "reuse_view"] {
        // SAFETY: each generated function takes two i64 values and returns one i64.
        let jit =
            unsafe { engine.get_function::<unsafe extern "C" fn(u64, u64) -> u64>(name) }.unwrap();
        let run = |seed, descriptor: [u64; 6]| {
            // SAFETY: the live descriptor and its referenced storage span the call.
            unsafe { jit.call(seed, descriptor.as_ptr() as u64) }
        };
        for seed in [0u64, u64::MAX, 1 << 63, 0x1234_5678_9abc_def0] {
            let expected = bytes.iter().fold(seed, |x, &b| {
                (x.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517c_c1b7_2722_0a95)
            });
            for view in [
                [ptr, len, 1, 0, 0, 0],
                [slots, len, 8, 0, 0, 0],
                [slots, len, 0, 0, 0, 0],
                [TypeId::BYTE_SLICE.0.into(), 0, 0, ptr, len, 0],
                [TypeId::TUPLE.0.into(), 0, 0, ptr, len, 0],
                [TypeId::BYTE_LIST.0.into(), 0, 0, len, len, ptr],
                [TypeId::LIST.0.into(), 0, 0, len, len, slots],
                [0, 0, 0, len, len, slots],
            ] {
                assert_eq!(run(seed, view), expected, "{name} {view:?}");
            }
            let prefix = run(seed, [ptr, 2, 1, 0, 0, 0]);
            assert_eq!(run(prefix, [slots + 16, len - 2, 8, 0, 0, 0]), expected);
            for view in [
                // The suffix would be a nonempty list if the null cell were misclassified.
                [0, 0, 1, len, len, slots],
                [0, 0, 8, len, len, slots],
                [ptr, 0, 1, 0, 0, 0],
                [TypeId::BYTE_SLICE.0.into(), 0, 0, 0, 0, 0],
                [TypeId::LIST.0.into(), 0, 0, 0, 0, 0],
            ] {
                assert_eq!(run(seed, view), seed, "{name} {view:?}");
            }
        }
    }
}

#[test]
fn jit_source_folds_the_real_text_pack_past_an_embedded_zero() {
    let prefix = "é".repeat(64);
    let text = format!("{prefix}\0z雪");
    let other = format!("{prefix}\0z\0雪");
    let expected = |s: &str| {
        s.bytes().fold(19u64, |x, byte| {
            (x.rotate_left(5) ^ u64::from(byte)).wrapping_mul(0x517c_c1b7_2722_0a95)
        })
    };
    let (hash, second) = (expected(&text), expected(&other));
    assert!(hash <= i64::MAX as u64 && second <= i64::MAX as u64);
    assert_ne!(hash, second);
    let input = source_image::specialize(source_image::module(&format!(
        r#"
        fn main() -> Int {{
            let text: Text = "{prefix}\0z雪";
            let value = @intrinsic("fxhash_bytes", 19, text.as_bytes());
            let other: Text = "{prefix}\0z\0雪";
            let next = @intrinsic("fxhash_bytes", 19, other.as_bytes());
            if value == {hash} && next == {second} {{ 73 }} else {{ 1 }}
        }}"#
    )));
    let id = input.find_function_by_name("main").unwrap();
    let body = input
        .get_function(id)
        .unwrap()
        .instructions
        .as_ref()
        .unwrap();
    assert!(
        body.iter()
            .any(|op| matches!(op, Instruction::TextExtended { sub_op, .. }
        if *sub_op == TextSubOpcode::AsBytes as u8)),
        "{body:?}"
    );
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("text_fold").with_debug_info(false),
    );
    lower.lower_module(&input).unwrap();
    lower.module().verify().unwrap();
    // Inspect storage before execution. A truncated backing paired with the
    // correct logical length would make the JIT read outside the global.
    for literal in [&text, &other] {
        let index = input
            .constants
            .iter()
            .position(|constant| {
                matches!(constant, verum_vbc::module::Constant::String(id)
                if input.get_string(*id) == Some(literal.as_str()))
            })
            .expect("complete UTF-8 literal in reloaded VBC");
        let data = lower
            .module()
            .get_global(&format!("verum_text_data_const_{index}"))
            .unwrap();
        assert!(data.is_constant() && data.has_unnamed_addr());
        assert_eq!(data.get_linkage(), verum_llvm::module::Linkage::Private);
        let initializer = data.get_initializer().unwrap().into_array_value();
        let mut bytes = literal.as_bytes().to_vec();
        bytes.push(0);
        assert_eq!(initializer.as_const_string(), Some(bytes.as_slice()));
    }
    let ir = lower.module().print_to_string().to_string();
    let stamp = format!("store i32 {},", TypeId::BYTE_SLICE.0);
    assert!(
        ir.split("define ")
            .any(|body| body.contains(&stamp) && body.contains("@llvm.fshl.i64("))
    );
    // SAFETY: the generated program borrows its own text and returns only an exit code.
    let status = unsafe { jit::run_main(lower.into_module(), "text_fold.vr") }.unwrap();
    assert_eq!(status, 73);
}

#[test]
fn source_byte_fold_preserves_operand_order_and_lowers_for_both_targets() {
    let input = source_image::specialize(source_image::module(
        r#"fn fx_probe(seed: Int, bytes: &[Byte]) -> Int {
            @intrinsic("fxhash_bytes", seed, bytes)
        }"#,
    ));
    let id = input.find_function_by_name("fx_probe").unwrap();
    let body = input
        .get_function(id)
        .unwrap()
        .instructions
        .as_ref()
        .unwrap();
    let mut count = 0;
    for (pc, op) in body.iter().enumerate() {
        let Instruction::ArithExtended { sub_op, operands } = op else {
            continue;
        };
        if *sub_op != ArithSubOpcode::FxHashBytes as u8 {
            continue;
        }
        let mut cursor = 0;
        let [_, seed, bytes] = [(); 3].map(|_| decode_reg(operands, &mut cursor).unwrap());
        assert_eq!(cursor, operands.len());
        let parameter = |mut reg| {
            for earlier in body[..pc].iter().rev() {
                if let Instruction::Mov { dst, src } = earlier
                    && *dst == reg
                {
                    reg = *src;
                }
            }
            reg
        };
        assert_eq!(
            (parameter(seed), parameter(bytes)),
            (Reg(0), Reg(1)),
            "{body:?}"
        );
        count += 1;
    }
    assert_eq!(count, 1, "{body:?}");
    for target in ["x86_64-unknown-linux-gnu", "aarch64-apple-darwin"] {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("fx")
                .with_debug_info(false)
                .with_target(target),
        );
        lowering.lower_module(&input).unwrap();
        lowering.module().verify().unwrap();
        let probe = lowering.module().get_function("fx_probe").unwrap();
        let ir = probe.print_to_string().to_string();
        assert!(
            ir.contains("@llvm.fshl.i64(") && ir.contains("mul i64"),
            "{ir}"
        );
        assert!(!ir.contains("@fxhash_bytes("), "{ir}");
    }
}
