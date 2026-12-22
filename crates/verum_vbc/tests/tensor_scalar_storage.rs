//! Raw scalar operations accept tensor literals and kernel storage, not records.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

#[test]
fn scalar_operations_reject_wrappers_and_foreign_storage_declarations() {
    for ty in ["Boxed<Float>", "Alias", "TensorStorage"] {
        for operation in [
            "@vbc(TENSOR_GET_SCALAR, x, 0)",
            "@vbc(TENSOR_SET_SCALAR, x, 0, 2.0)",
            r#"@intrinsic("TENSOR_GET_SCALAR", x, 0)"#,
            r#"@intrinsic("TENSOR_SET_SCALAR", x, 0, 2.0)"#,
        ] {
            let source = format!(
                "type TensorStorage is {{}};
                 type Boxed<T> is {{ data: T }};
                 type Alias is Boxed<Float>;
                 fn invalid(x: {ty}) {{ {operation}; }}"
            );
            let ast = Parser::new(&source).parse_module().unwrap();
            let error = VbcCodegen::with_config(CodegenConfig::new("other"))
                .compile_module(&ast)
                .expect_err("records cannot supply tensor storage");
            assert!(
                error.to_string().contains("requires tensor storage"),
                "{source}: {error}"
            );
        }
    }
}

#[test]
fn rank_zero_literal_and_its_updated_copy_remain_storage() {
    let source = r#"
        fn update() -> Float {
            let x = tensor<> Float32 {3.0};
            let updated: Float = @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_SET_SCALAR, x, 0, 4.5), 0);
            let original: Float = @vbc(TENSOR_GET_SCALAR, x, 0);
            updated - original
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("literal"))
        .compile_module(&ast)
        .unwrap();
    let entry = module.find_function_by_name("literal.update").unwrap();
    let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(
        verum_common::Shared::new(module).into_arc(),
    )
    .unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_f64(), Some(1.5));
}
