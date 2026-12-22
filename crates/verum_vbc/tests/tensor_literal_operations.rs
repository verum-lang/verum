//! A successful parse cannot establish the tensor instruction encoding.
//! Exercise the reconstructed stream and inspect storage through kernel reads.
#![cfg(feature = "codegen")]

use verum_common::Shared;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

const SOURCE: &str = r#"
    fn chained() -> Float {
        let a = tensor<2,2> Float32 {{1.0, 2.0}, {3.0, 4.0}};
        let b = tensor<2> Float32 {4.0, 8.0};
        let c = ((a + b) * tensor<> Float32 {2.0} - b) / b;
        assert(@vbc(TENSOR_STORAGE_RANK, c) == 2);
        assert(@vbc(TENSOR_STORAGE_EXTENT, c, 0) == 2);
        assert(@vbc(TENSOR_STORAGE_EXTENT, c, 1) == 2);
        assert(@vbc(TENSOR_STORAGE_DTYPE, c) == 0);
        assert(@vbc(TENSOR_GET_SCALAR, c, 0) == 1.5);
        assert(@vbc(TENSOR_GET_SCALAR, c, 1) == 1.5);
        assert(@vbc(TENSOR_GET_SCALAR, c, 2) == 2.5);
        @vbc(TENSOR_GET_SCALAR, c, 3)
    }
    fn flat() -> Float {
        let a = tensor<2,2> Float64 {1.0, 2.0, 3.0, 4.0};
        let b = tensor<2,1> Float64 {5.0, 7.0};
        let c = a - b;
        assert(@vbc(TENSOR_STORAGE_DTYPE, c) == 1);
        assert(@vbc(TENSOR_GET_SCALAR, c, 0) == -4.0);
        @vbc(TENSOR_GET_SCALAR, c, 3)
    }
    fn extended() -> Float {
        let row = tensor<2> Float32 {1.0, 2.0};
        let full = tensor<1,1> Float32 {6.0};
        let c = full / row;
        assert(@vbc(TENSOR_STORAGE_RANK, c) == 2);
        assert(@vbc(TENSOR_STORAGE_EXTENT, c, 0) == 1);
        assert(@vbc(TENSOR_STORAGE_EXTENT, c, 1) == 2);
        @vbc(TENSOR_GET_SCALAR, c, 1)
    }
    fn zeros() -> Float {
        let a = tensor<2,3> Float32 {};
        let b = tensor<2,3> Float32 {};
        let c = a + b;
        assert(@vbc(TENSOR_STORAGE_STRIDE, c, 0) == 3);
        @vbc(TENSOR_GET_SCALAR, c, 5)
    }
    fn round_single() -> Float {
        let large = tensor<> Float32 {16777216.0};
        let one = tensor<> Float32 {1.0};
        let c = (large + one) - large;
        assert(@vbc(TENSOR_STORAGE_RANK, c) == 0);
        @vbc(TENSOR_GET_SCALAR, c, 0)
    }
    fn preserve_double() -> Float {
        let large = tensor<> Float {16777216.0};
        let one = tensor<> Float {1.0};
        let c = (large + one) - large;
        @vbc(TENSOR_GET_SCALAR, c, 0)
    }
"#;

#[test]
fn arithmetic_preserves_geometry_and_storage_in_both_images() {
    let ast = Parser::new(SOURCE).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("tensor_literals"))
        .compile_module(&ast)
        .unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        let image = Shared::new(image).into_arc();
        for (name, expected) in [
            ("chained", 2.0),
            ("flat", -3.0),
            ("extended", 3.0),
            ("zeros", 0.0),
            ("round_single", 0.0),
            ("preserve_double", 1.0),
        ] {
            let entry = image
                .find_function_by_name(&format!("tensor_literals.{name}"))
                .unwrap();
            let mut vm = Interpreter::try_new_validated(image.clone()).unwrap();
            let result = vm
                .execute_function(entry)
                .unwrap_or_else(|error| panic!("{name}: {error}"));
            assert_eq!(result.try_as_f64(), Some(expected), "{name}");
        }
    }
}

#[test]
fn direct_codegen_rejects_unsupported_dtypes_lengths_and_shapes() {
    for (source, reason) in [
        ("tensor<2> Bool {true}", "Float32 or Float64"),
        ("tensor<2,2> Float {1.0, 2.0}", "initializer length"),
        (
            "tensor<1,1,1,1,1,1,1,1,1> Float {}",
            "unsupported tensor shape",
        ),
        (
            "tensor<4294967296,4294967296> Float {}",
            "unsupported tensor shape",
        ),
    ] {
        let text = format!("fn reject() {{ let t = {source}; }}");
        let ast = Parser::new(&text).parse_module().unwrap();
        let error = VbcCodegen::with_config(CodegenConfig::new("invalid_tensor"))
            .compile_module(&ast)
            .expect_err("unsupported tensor cannot be emitted");
        assert!(error.to_string().contains(reason), "{source}: {error}");
    }
}
