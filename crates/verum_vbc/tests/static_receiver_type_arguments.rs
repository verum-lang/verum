//! A static method receives its own implementation parameters, including
//! when their names and positions differ from the nominal declaration.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::VbcCodegen, deserialize::deserialize_module_validated, interpreter::Interpreter,
};

const DECLARATIONS: &str = r#"
    type Packet<Original, T> is { first: Original, second: T };
    implement<F, T> Packet<F, T> {
        fn widths() -> Int { F.size * 100 + T.size }
        fn with_value(value: F) -> Int { F.size * 100 + T.size }
    }
"#;

#[test]
fn concrete_and_forwarded_receivers_bind_the_declared_method_slots() {
    let source = format!(
        "{DECLARATIONS}
        fn forward<X, Y>() -> Int {{ Packet<X, Y>.widths() }}
        fn probe() -> Int {{
            if Packet<UInt16, Byte>.widths() != 201 {{ return 1; }}
            if Packet<Byte, UInt32>.with_value(7_u8) != 104 {{ return 2; }}
            if forward<Byte, UInt16>() != 102 {{ return 3; }}
            73
        }}"
    );
    let ast = Parser::new(&source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, deserialize_module_validated(&bytes).unwrap()] {
        let entry = image.find_function_by_name("probe").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn an_ordinary_operand_cannot_replace_the_explicit_receiver_type() {
    let source = format!(
        "{DECLARATIONS}
        fn probe() -> Int {{ Packet<Byte, UInt32>.with_value(3.5) }}"
    );
    let ast = Parser::new(&source).parse_module().unwrap();
    let err = VbcCodegen::new()
        .compile_module(&ast)
        .err()
        .expect("incompatible F");
    assert!(err.to_string().contains("conflicting"), "{err}");
}
