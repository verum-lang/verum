//! Float intrinsics must lower typed operands, including after archive remapping.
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
    let source = r#"
        fn decimal32(x: Float32) -> Float32 { @intrinsic("exp10", x) }
        fn decimal64(x: Float64) -> Float64 { @intrinsic("exp10", x) }
        fn pair32(x: Float32, y: Float32) -> (Float32, Int) { @intrinsic("remquo", x, y) }
        fn pair64(x: Float64, y: Float64) -> (Float64, Int) { @intrinsic("remquo", x, y) }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let mut archive = ArchiveBuilder::new().with_compression();
    archive.add_module(&module.name, &module, &[]).unwrap();
    let mut module = archive.finish().load_module_by_index(0).unwrap();
    for f in &mut module.functions {
        let start = f.bytecode_offset as usize;
        let mut code =
            decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize])
                .unwrap();
        jump_offsets_to_instr_indices(&mut code);
        f.instructions = Some(code);
    }
    module
}

#[test]
fn linux_lowering_rounds_binary32_and_uses_freestanding_pair_arithmetic() {
    let module = source_module();
    for target in ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"] {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("floats")
                .with_debug_info(false)
                .with_target(target),
        );
        lowering.lower_module(&module).unwrap();
        lowering.module().verify().unwrap();
        let body = |name| {
            lowering
                .module()
                .get_function(name)
                .unwrap()
                .print_to_string()
                .to_string()
        };
        for name in ["decimal32", "decimal64", "pair32", "pair64"] {
            let code = body(name);
            let pair = name.starts_with("pair");
            assert!(
                code.contains(if pair {
                    "@verum_remquo("
                } else {
                    "@verum_exp10("
                }),
                "{target}/{name}: {code}"
            );
            assert_eq!(
                code.contains("fptrunc double"),
                name.ends_with("32"),
                "{target}/{name}: {code}"
            );
            if pair {
                assert!(code.contains("extractvalue"), "{target}/{name}: {code}");
            }
        }
        let exp = body("verum_exp10");
        let rem = body("verum_remquo");
        assert!(exp.contains("fmul double") && rem.contains("phi double"));
        for code in [exp, rem] {
            for forbidden in [" call ", " fdiv ", " frem ", " fast "] {
                assert!(!code.contains(forbidden), "{target}: {code}");
            }
        }
    }
}

#[test]
fn native_lowering_rejects_an_integer_substituted_after_decode() {
    for pair in [false, true] {
        let mut module = source_module();
        let mut altered = 0;
        for f in &mut module.functions {
            for op in f.instructions.iter_mut().flatten() {
                let input = match op {
                    Instruction::Exp10 { type_ref, .. } if !pair => type_ref,
                    Instruction::RemQuo { type_ref, .. } if pair => type_ref,
                    _ => continue,
                };
                *input = TypeRef::Concrete(TypeId::INT);
                altered += 1;
            }
        }
        assert_eq!(altered, 2);
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("floats").with_target("x86_64-unknown-linux-gnu"),
        );
        let error = lowering.lower_module(&module).unwrap_err();
        assert!(
            error.to_string().contains("requires Float32 or Float64"),
            "{error}"
        );
    }
}
