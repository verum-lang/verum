//! The bare-key alphabet is a byte contract for the stdlib TOML parser.
#![cfg(feature = "codegen")]
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use verum_vbc::{Value, codegen::VbcCodegen, interpreter::Interpreter};

#[test]
fn every_byte_has_the_same_toml_key_classification_in_source_and_archive() {
    let unit = selected_stdlib::source_unit("configuration/toml.vr", "is_bare_key_char", 0);
    let module = VbcCodegen::new().compile_module(&unit).expect("production key parser");
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let archive = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, archive] {
        let entry = image.find_function_by_name("core.configuration.toml.is_bare_key_char").unwrap();
        let mut interpreter = Interpreter::try_new_validated(image.into()).unwrap();
        for byte in u8::MIN..=u8::MAX {
            let value = interpreter.execute_function_with_args(entry, &[Value::from_i64(i64::from(byte))]).unwrap();
            assert!(value.is_bool(), "classification of byte {byte} returned {value:?}");
            assert_eq!(value.as_bool(), byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_'), "byte {byte}");
        }
    }
}
