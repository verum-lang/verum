//! Short Text values must retain bytes which cannot fit the inline encoding.
#![cfg(feature = "codegen")]
use std::sync::Arc;
#[path = "support/stdlib_client.rs"]
mod stdlib_client;
use verum_vbc::interpreter::Interpreter;

#[test]
fn nul_bytes_survive_literals_construction_and_text_operations() {
    // Register each declaration once, in its source module. In particular,
    // compiling Text with mounts and then re-registering List collides with
    // the original descriptor. Both source and wire use checked providers.
    let module = stdlib_client::module(
        include_str!("fixtures/text_nul.symbols"),
        r#"
module text_nul;
fn controls() -> Int {
    assert_eq("\0".len(), 1);
    assert_eq("\0\0".len(), 2);
    assert_eq("a\0".len(), 2);
    assert_eq("\0a".len(), 2);
    assert_eq("a\0b".len(), 3);
    assert_eq("abcde\0".len(), 6);
    assert_eq("abcdef\0".len(), 7);
    assert("\0" != "");
    assert("a\0" != "a");
    let joined = "ab" + "\0";
    assert_eq(joined.len(), 3);
    assert_eq(joined.as_bytes()[2], 0_u8);
    let sliced = "abcdef\0".slice(5, 7);
    assert_eq(sliced.len(), 2);
    assert_eq(sliced.as_bytes()[1], 0_u8);
    let bytes: List<Byte> = [0_u8, 65_u8, 0_u8];
    let decoded = Text.from_utf8(bytes.as_slice()).unwrap();
    assert_eq(decoded.len(), 3);
    assert_eq(decoded.as_bytes()[0], 0_u8);
    assert_eq(decoded.as_bytes()[1], 65_u8);
    assert_eq(decoded.as_bytes()[2], 0_u8);
    let invalid: List<Byte> = [65_u8, 0xc3_u8, 0xa9_u8, 0xff_u8];
    let failure = Text.from_utf8(invalid.as_slice()).unwrap_err();
    assert_eq(failure.valid_up_to, 3);
    let mut dynamic = Text.new();
    dynamic.push_str(&"a"); dynamic.push_str(&"\0");
    assert_eq(dynamic.len(), 2);
    assert_eq(dynamic, "a\0");
    let copied = dynamic.clone();
    assert_eq(copied.len(), 2);
    assert_eq(copied.as_bytes()[1], 0_u8);
    22
}
"#,
    );
    let wire = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).expect("serialize"),
    )
    .expect("deserialize");
    for (route, module) in [("source", module), ("wire", wire)] {
        let entry = module.find_function_by_name("text_nul.controls").unwrap();
        let actual = Interpreter::new(Arc::new(module))
            .execute_function(entry)
            .unwrap_or_else(|error| panic!("{route}: {error:?}"));
        assert_eq!(actual.as_i64(), 22, "{route}");
    }
}
