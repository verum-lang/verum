//! A shared scalar cast must retain its register and its access rights.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::VbcCodegen,
    deserialize::deserialize_module_validated,
    interpreter::{Interpreter, InterpreterError, InterpreterResult},
    serialize::serialize_module,
    value::{Capabilities, Value},
};

fn execute(source: &str) -> InterpreterResult<Value> {
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    let entry = wire.find_function_by_name("main").unwrap();
    Interpreter::new(wire.into()).execute_function(entry)
}

#[test]
fn shared_scalar_cast_allows_reading_the_original_slot() {
    for borrow in ["&", "&checked", "&unsafe"] {
        let result = execute(&format!(
            r#"
            fn main() -> Int {{
                let original = 73;
                let reader = {borrow} original;
                let address = reader as &unsafe Int;
                unsafe {{ *address }}
            }}
        "#
        ));
        assert_eq!(result.unwrap().try_as_i64(), Some(73), "{borrow}");
    }
}

#[test]
fn a_cast_cannot_grant_write_access_to_a_shared_scalar() {
    for borrow in ["&", "&checked", "&unsafe"] {
        for store in [
            "*address = 11",
            r#"@intrinsic("store_byte", address, 11)"#,
            r#"@intrinsic("store_i32", address, 11)"#,
            r#"@intrinsic("store_i64", address, 11)"#,
        ] {
            let result = execute(&format!(
                r#"
            fn main() -> Int {{
                let original = 73;
                let reader = {borrow} original;
                let address = reader as &unsafe mut Int;
                unsafe {{ {store}; }}
                original
            }}
        "#
            ));
            assert!(
                matches!(result, Err(InterpreterError::CapabilityDenied { required, actual })
                if required == u64::from(Capabilities::WRITE)
                && actual == u64::from(Capabilities::READ_ONLY.0)),
                "{borrow} {store}: {result:?}"
            );
        }
    }
}

#[test]
fn an_exclusive_scalar_cast_can_update_the_original_slot() {
    for borrow in ["&mut", "&checked mut", "&unsafe mut"] {
        for (ty, initial, store, expected) in [
            ("Int", "73", "*address = 11", 11),
            (
                "Byte",
                "1_u8",
                r#"@intrinsic("store_byte", address, 254)"#,
                254,
            ),
            (
                "Int32",
                "1_i32",
                r#"@intrinsic("store_i32", address, -42)"#,
                -42,
            ),
            ("Int", "11", r#"@intrinsic("store_i64", address, 73)"#, 73),
        ] {
            let result = execute(&format!(
                r#"
                fn main() -> Int {{
                    let mut original: {ty} = {initial};
                    let writer = {borrow} original;
                    let address = writer as &unsafe mut {ty};
                    unsafe {{ {store}; }}
                    original as Int
                }}
                "#
            ));
            assert_eq!(
                result.unwrap().try_as_i64(),
                Some(expected),
                "{borrow} {store}"
            );
        }
    }
}

#[test]
fn narrow_casts_load_the_declared_native_width() {
    for borrow in ["&", "&checked", "&unsafe"] {
        for (ty, initial, op, expected) in [
            ("Byte", "254_u8", "load_byte", 254),
            ("Int32", "-42_i32", "load_i32", -42),
        ] {
            let result = execute(&format!(
                r#"
                fn main() -> Int {{
                    let original: {ty} = {initial};
                    let reader = {borrow} original;
                    let address = reader as &unsafe {ty};
                    unsafe {{ @intrinsic("{op}", address) }}
                }}
            "#
            ));
            assert_eq!(
                result.unwrap().try_as_i64(),
                Some(expected),
                "{borrow} {ty}"
            );
        }
    }
}

#[test]
fn retrying_compare_exchange_reborrows_the_original_word() {
    for (setup, target, result) in [
        ("", "&mut *ptr", 73),
        ("let mut copy = *ptr;", "&mut copy", 13),
    ] {
        let value = execute(&format!(
            r#"
            @intrinsic("atomic_cas_u32")
            fn atomic_cas_u32(ptr:*mut UInt32, expected:UInt32, desired:UInt32,
                              success_order:UInt8, failure_order:UInt8) -> (UInt32, Bool);
            fn store(ptr:&mut UInt32) -> Bool {{
                {setup}
                let mut expected = 0_u32;
                loop {{
                    let (old, success) = atomic_cas_u32({target}, expected, 73_u32, 4_u8, 0_u8);
                    if success {{ return expected == 13_u32 && old == expected; }}
                    if expected != 0_u32 || old != 13_u32 {{ return false; }}
                    expected = old;
                }}
            }}
            fn main() -> Int {{
                let mut n = 13_u32;
                if !store(&mut n) {{ return 0; }}
                n as Int
            }}
            "#
        ))
        .unwrap();
        assert_eq!(value.try_as_i64(), Some(result), "{target}");
    }
}
