//! Exercise the parser and the ordinary expression and module checkers.
use verum_common::{List, Text};

fn errors(source: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_builtins();
    let mut errors = checker.prepare_module_declarations(&module);
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .map(|error| Text::from(format!("{error:?}")))
        .chain(
            checker
                .diagnostics()
                .iter()
                .filter(|d| d.is_error())
                .map(|d| Text::from(format!("{:?} {}", d.code(), d.message()))),
        )
        .collect()
}

use verum_fast_parser::Parser;
use verum_types::{ConstValue, Type, TypeChecker};

#[test]
fn literal_broadcast_preserves_aligned_dimensions_and_strides() {
    for op in ["+", "-", "*", "/"] {
        let code = format!("tensor<2,1> Float32 {{ 1.0 }} {op} tensor<3> Float32 {{ 2.0 }}");
        let expr = Parser::new(&code).parse_expr().unwrap();
        let mut checker = TypeChecker::new();
        checker.register_builtins();
        let Type::Tensor { shape, strides, .. } = checker.synth_expr(&expr).unwrap().ty else {
            panic!("literal lost its shape")
        };
        assert_eq!(
            shape.as_slice(),
            &[ConstValue::UInt(2), ConstValue::UInt(3)]
        );
        assert_eq!(strides.as_slice(), &[3, 1]);
    }
}

#[test]
fn shape_mismatch_survives_bindings_and_intermediate_broadcast() {
    for (rhs, axis) in [("5,3", 0), ("2,4", 1)] {
        let code = format!(
            "fn main() -> Int {{
            let a = tensor<2,1> Float32 {{ 1.0 }};
            let b = tensor<3> Float32 {{ 2.0 }};
            let ab = a + b;
            let result = ab + tensor<{rhs}> Float32 {{ 3.0 }};
            0
        }}"
        );
        let errors = errors(&code);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("E405") && e.contains(&format!("dimension {axis}"))),
            "{errors:?}"
        );
    }
}

#[test]
fn overflowing_output_and_mixed_dtypes_are_not_admitted() {
    for (source, needle) in [
        (
            "tensor<2> Float32 { 1.0 } + tensor<2> Float64 { 1.0 }",
            "element types",
        ),
        (
            "tensor<65536,1> Float32 { 1.0 } + tensor<1,65536> Float32 { 1.0 }",
            "storage",
        ),
        ("tensor<2,4294967296,4294967296> Float32 { 1.0 }", "storage"),
    ] {
        let code = format!("fn main() -> Int {{ let value = {source}; 0 }}");
        let errors = errors(&code);
        assert!(errors.iter().any(|e| e.contains(needle)), "{errors:?}");
    }
}

#[test]
fn initialization_shape_and_cell_type_are_checked_before_lowering() {
    for data in ["1.0", "1.0,2.0,3.0,4.0", "{1.0,2.0},{3.0,4.0}"] {
        let code = format!("fn main() -> Int {{ let m = tensor<2,2> Float32 {{ {data} }}; 0 }}");
        assert!(errors(&code).is_empty(), "{code}");
    }
    for data in [
        "true",
        "1.0,2.0",
        "{1.0,2.0,3.0},{4.0}",
        "1.0,2.0,3.0,false",
    ] {
        let code = format!("fn main() -> Int {{ let m = tensor<2,2> Float32 {{ {data} }}; 0 }}");
        assert!(
            errors(&code)
                .iter()
                .any(|e| e.contains("tensor initializer")),
            "{code}"
        );
    }
}
