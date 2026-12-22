#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::Value;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::{Interpreter, InterpreterError};

const SOURCE: &str = r#"
    fn widen<T>(x: T) -> Float { x as Float }
    fn dynamic_float(x: Float) -> Float { widen<Float>(x) }
    fn filled(x: Float) -> Float {
        @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_FILL, 1, x, 1), 0)
    }
    fn scalar_data(x: Float) -> Float {
        @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_FROM_SLICE, x, 1, 1), 0)
    }
    fn sliced(x: Float) -> Float {
        let data: [Float; 3] = [1.0, x, 2.0];
        @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_FROM_SLICE, &data[1..3], 2, 1), 0)
    }
    fn written(x: Float) -> Float {
        @vbc(TENSOR_GET_SCALAR,
            @vbc(TENSOR_SET_SCALAR, @vbc(TENSOR_FILL, 2, 0.0, 1), 1, x), 1)
    }
    fn integer(x: Int) -> Float {
        @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_FILL, 1, x, 1), 0)
    }
    fn signed_wide(x: Int128) -> Float {
        @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_FROM_SLICE, x, 1, 1), 0)
    }
    fn unsigned_wide(x: UInt128) -> Float {
        @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_FROM_SLICE, x, 1, 1), 0)
    }
    fn bad_read_owner() -> Float { @vbc(TENSOR_GET_SCALAR, 7, 0) }
    fn bad_write_owner() { @vbc(TENSOR_SET_SCALAR, 7, 0, 1.0); }
    fn bad_index() -> Float { @vbc(TENSOR_GET_SCALAR, @vbc(TENSOR_FILL, 1, 0.0, 1), true) }
    fn bad_fill() { @vbc(TENSOR_FILL, 1, true, 1); }
    fn bad_set() { @vbc(TENSOR_SET_SCALAR, @vbc(TENSOR_FILL, 1, 0.0, 1), 0, true); }
    fn bad_data() {
        let data: [Bool; 2] = [true, false];
        @vbc(TENSOR_FROM_SLICE, &data[..], 2, 1);
    }
"#;

#[test]
fn float_casts_and_tensor_operands_preserve_ieee_values() {
    let ast = Parser::new(SOURCE).parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("tensor_scalars"))
        .compile_module(&ast)
        .unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let numbers = [
        f64::from_bits(0xfff8_0000_0000_002d),
        f64::from_bits(0x7ff8_0000_0000_0001),
        f64::NEG_INFINITY,
        f64::INFINITY,
        -0.0,
        3.25,
    ];
    for image in [module, restored] {
        let image = Arc::new(image);
        let mut vm = Interpreter::try_new_validated(image.clone()).unwrap();
        let entry = |name| {
            image
                .find_function_by_name(&format!("tensor_scalars.{name}"))
                .unwrap()
        };
        for name in [
            "dynamic_float",
            "filled",
            "scalar_data",
            "sliced",
            "written",
        ] {
            for value in numbers {
                let result = vm
                    .execute_function_with_args(entry(name), &[Value::from_f64(value)])
                    .unwrap();
                assert_eq!(
                    result.try_as_f64().unwrap().to_bits(),
                    value.to_bits(),
                    "{name}"
                );
            }
        }
        let result = vm
            .execute_function_with_args(entry("integer"), &[Value::from_i64(-11)])
            .unwrap();
        assert_eq!(result.try_as_f64(), Some(-11.0));
        let negative = -(1_i128 << 106);
        let positive = 1_u128 << 127;
        for (name, value, expected) in [
            ("signed_wide", Value::from_i128(negative), negative as f64),
            ("unsigned_wide", Value::from_u128(positive), positive as f64),
        ] {
            let result = vm
                .execute_function_with_args(entry(name), &[value])
                .unwrap();
            assert_eq!(result.try_as_f64(), Some(expected), "{name}");
        }
        for (name, reason) in [
            ("bad_read_owner", "expected live kernel-issued tensor storage"),
            ("bad_write_owner", "expected live kernel-issued tensor storage"),
            ("bad_index", "tensor scalar index requires a machine-sized integer"),
            ("bad_fill", "tensor fill requires a scalar value"),
            ("bad_set", "tensor element write requires a scalar value"),
            ("bad_data", "tensor data requires numeric elements"),
        ] {
            let error = vm.execute_function(entry(name)).unwrap_err();
            assert!(
                matches!(error, InterpreterError::InvalidOperand { .. }),
                "{name}: {error}"
            );
            assert!(error.to_string().contains(reason), "{name}: {error}");
        }
    }
}
