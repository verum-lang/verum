#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::{Interpreter, InterpreterError};

const SOURCE: &str = r#"
    fn diagonal_product(shape: &[USize]) -> Float {
        @vbc(TENSOR_GET_SCALAR,
            @vbc(TENSOR_MATMUL,
                @vbc(TENSOR_RESHAPE, @vbc(TENSOR_EYE, 3, 0), shape),
                @vbc(TENSOR_TRANSPOSE,
                    @vbc(TENSOR_RESHAPE, @vbc(TENSOR_EYE, 3, 0), shape))), 0)
    }

    fn direct() -> Float {
        let shape: [USize; 2] = [1, 9];
        diagonal_product(&shape)
    }

    fn window(values: &[USize]) -> Float {
        let part = &values[1..4];
        diagonal_product(&part[1..3])
    }

    fn offset() -> Float {
        let values: [USize; 5] = [13, 11, 1, 9, 17];
        window(&values)
    }

    fn empty() -> Float {
        let values: [USize; 2] = [13, 17];
        @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_RESHAPE,
            @vbc(TENSOR_EYE, 1, 0), &values[1..1]), 0)
    }

    fn single() -> Float {
        @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_RESHAPE,
            @vbc(TENSOR_EYE, 2, 0), 4), 3)
    }

    fn negative() { @vbc(TENSOR_RESHAPE, @vbc(TENSOR_EYE, 1, 0), -1); }
    fn non_integer() { @vbc(TENSOR_RESHAPE, @vbc(TENSOR_EYE, 1, 0), true); }
    fn invalid_element() {
        let values: [Float; 1] = [1.5];
        @vbc(TENSOR_RESHAPE, @vbc(TENSOR_EYE, 1, 0), &values[..]);
    }
    fn too_many() {
        let values: [USize; 9] = [1; 9];
        @vbc(TENSOR_RESHAPE, @vbc(TENSOR_EYE, 1, 0), &values[..]);
    }
"#;

#[test]
fn tensor_shapes_use_the_extent_and_elements_of_the_supplied_view() {
    let ast = Parser::new(SOURCE).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("tensor_shapes"))
        .compile_module(&ast).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, decoded] {
        let image = std::sync::Arc::new(image);
        for (name, expected) in [("direct", 3.0), ("offset", 3.0), ("empty", 1.0), ("single", 1.0)] {
            let entry = image.find_function_by_name(&format!("tensor_shapes.{name}")).unwrap();
            let mut vm = Interpreter::try_new_validated(image.clone()).unwrap();
            let result = vm.execute_function(entry).unwrap();
            assert_eq!(result.try_as_f64(), Some(expected), "{name}");
        }
        for (name, message) in [
            ("negative", "nonnegative integer"),
            ("non_integer", "expected a tensor shape"),
            ("invalid_element", "nonnegative integer"),
            ("too_many", "tensor rank exceeds"),
        ] {
            let entry = image.find_function_by_name(&format!("tensor_shapes.{name}")).unwrap();
            let mut vm = Interpreter::try_new_validated(image.clone()).unwrap();
            let error = vm.execute_function(entry).unwrap_err();
            assert!(matches!(error, InterpreterError::InvalidOperand { .. }), "{name}: {error}");
            assert!(error.to_string().contains(message), "{name}: {error}");
        }
    }
}
