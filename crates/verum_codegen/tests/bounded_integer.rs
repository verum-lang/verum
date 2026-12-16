//! Exact-width integer lowering must survive archive encoding and reject substitutions.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    ArchiveBuilder, Instruction, VbcModule,
    bytecode::{decode_instructions, jump_offsets_to_instr_indices},
    codegen::VbcCodegen,
    types::{TypeId, TypeRef},
};

fn source_module() -> VbcModule {
    // Use the registered result type. A local sum named Maybe would
    // introduce a different declaration with no checked-result contract.
    let source = r#"
        fn saturate_signed(a: Int8, b: Int8) -> Int8 { @intrinsic("saturating_mul", a, b) }
        fn saturate_unsigned(a: UInt8, b: UInt8) -> UInt8 { @intrinsic("saturating_add", a, b) }
        fn decrease(a: UInt16, b: UInt16) -> UInt16 { @intrinsic("saturating_sub", a, b) }
        fn inspect_add(a: UInt64, b: UInt64) -> Maybe<UInt64> { @intrinsic("checked_add", a, b) }
        fn inspect_sub(a: Int32, b: Int32) -> Maybe<Int32> { @intrinsic("checked_sub", a, b) }
        fn inspect_mul(a: UInt8, b: UInt8) -> Maybe<UInt8> { @intrinsic("checked_mul", a, b) }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let mut archive = ArchiveBuilder::new().with_compression();
    archive.add_module(&module.name, &module, &[]).unwrap();
    let mut image = archive.finish().load_module_by_index(0).unwrap();
    for f in &mut image.functions {
        let start = f.bytecode_offset as usize;
        let mut code =
            decode_instructions(&image.bytecode[start..start + f.bytecode_length as usize])
                .unwrap();
        jump_offsets_to_instr_indices(&mut code);
        f.instructions = Some(code);
    }
    image
}

#[test]
fn exact_overflow_pairs_retain_the_declared_width_and_sign() {
    let image = source_module();
    for target in ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"] {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("arith")
                .with_debug_info(false)
                .with_target(target),
        );
        lowering.lower_module(&image).unwrap();
        lowering.module().verify().unwrap();
        for (name, expected, extension) in [
            ("saturate_signed", "smul.with.overflow.i8", Some("sext i8")),
            (
                "saturate_unsigned",
                "uadd.with.overflow.i8",
                Some("zext i8"),
            ),
            ("decrease", "usub.with.overflow.i16", Some("zext i16")),
            ("inspect_add", "uadd.with.overflow.i64", None),
            ("inspect_sub", "ssub.with.overflow.i32", Some("sext i32")),
            ("inspect_mul", "umul.with.overflow.i8", Some("zext i8")),
        ] {
            let ir = lowering
                .module()
                .get_function(name)
                .unwrap()
                .print_to_string()
                .to_string();
            assert!(
                ir.contains(&format!("@llvm.{expected}(")),
                "{target}/{name}: {ir}"
            );
            if let Some(extension) = extension {
                assert!(ir.contains(extension), "{target}/{name}: {ir}");
            }
            if name == "saturate_signed" {
                assert!(
                    ir.contains("xor i8") && ir.contains("select i1"),
                    "{target}: {ir}"
                );
            }
        }
    }
}

#[test]
fn a_decoded_operand_conflicting_with_its_parameter_is_refused() {
    for forged in [TypeId::U8, TypeId::I16, TypeId::FLOAT, TypeId::U128] {
        let mut image = source_module();
        let mut changed = 0;
        for f in &mut image.functions {
            for op in f.instructions.iter_mut().flatten() {
                if let Instruction::BoundedInteger { type_ref, .. } = op
                    && *type_ref == TypeRef::Concrete(TypeId::I8)
                {
                    *type_ref = TypeRef::Concrete(forged);
                    changed += 1;
                }
            }
        }
        assert_eq!(changed, 1);
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("forged").with_target("x86_64-unknown-linux-gnu"),
        );
        let error = lowering.lower_module(&image).unwrap_err();
        let message = error.to_string();
        let witness = forged.well_known_name().unwrap();
        assert!(message.contains("bounded arithmetic"), "{message}");
        assert!(
            message.contains("saturate_signed at VBC instruction ")
                && message.contains(&format!("SaturatingMul<{witness}>, r")),
            "{message}"
        );
    }
}

#[test]
fn a_different_sum_with_the_same_name_cannot_authorize_checked_arithmetic() {
    let ast = Parser::new(
        r#"
        type Maybe<T> is None | Some(T);
        fn forged(a: UInt8, b: UInt8) -> Maybe<UInt8> { @intrinsic("checked_add", a, b) }
        "#,
    )
    .parse_module()
    .unwrap();
    let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("checked arithmetic requires Maybe<T>"),
        "{error}"
    );
}
