#![cfg(feature = "codegen")]
//! Execute the emitted stdlib body directly: dynamic Text dispatch can use a
//! separate implementation and must not conceal errors in the source method.
use std::sync::Arc;
#[path = "support/stdlib_client.rs"]
mod stdlib_client;
use verum_vbc::{
    Value,
    deserialize::deserialize_module,
    interpreter::{Interpreter, value_as_text_record},
    serialize::serialize_module,
};

#[test]
fn source_text_slice_accepts_terminal_boundaries_and_rejects_invalid_ranges() {
    // Serialization requires the same checked declaration evidence as
    // production. Compile the selected providers before calling the source
    // body directly, including for inline and heap-backed receivers.
    let module = stdlib_client::module(
        include_str!("fixtures/text_mutation.symbols"),
        "module slice_client;",
    );
    let module = Arc::new(deserialize_module(&serialize_module(&module).unwrap()).unwrap());
    let entry = module
        .find_function_by_name("core.text.text.Text.slice")
        .or_else(|| module.find_function_by_name("Text.slice"))
        .expect("emitted stdlib Text.slice");
    for text in ["", "ascii", "ω"] {
        let mut vm = Interpreter::new(module.clone());
        let value = vm.alloc_string(text).unwrap();
        let end = Value::from_i64(text.len() as i64);
        let result = vm
            .execute_function_with_args(entry, &[value, end, end])
            .unwrap_or_else(|error| panic!("{text:?} terminal slice: {error}"));
        assert_eq!(vm.read_text(result).as_deref(), Some(""));
    }
    for (text, start, end) in [
        ("aωb", 1, 3),
        ("abω\0🙂zz", 2, 9),
        ("0123456789", 0, 10),
        ("0123456789", 2, 10),
    ] {
        let mut vm = Interpreter::new(module.clone());
        let value = vm.alloc_string(text).unwrap();
        let result = vm
            .execute_function_with_args(
                entry,
                &[value, Value::from_i64(start), Value::from_i64(end)],
            )
            .unwrap_or_else(|error| panic!("{text:?}[{start}..{end}]: {error}"));
        let expected = &text[start as usize..end as usize];
        assert_eq!(vm.read_text(result).as_deref(), Some(expected));
        let (bytes, len) = value_as_text_record(&result).expect("owned slice");
        assert_eq!(len, expected.len());
        assert_eq!(
            vm.state.cbgr_bridge_extents.get(&(bytes as usize)),
            Some(&(len + 1))
        );
        // SAFETY: the exact live allocation above includes the terminator.
        assert_eq!(unsafe { bytes.add(len).read() }, 0);
    }
    for (text, start, end, message) in [
        ("ω", 1, 1, "start not on UTF-8 boundary"),
        ("a🙂z", 1, 3, "end not on UTF-8 boundary"),
        ("ascii", -1, 0, "start out of bounds"),
        ("ascii", 6, 6, "start out of bounds"),
        ("ascii", 2, 1, "end out of bounds"),
        ("ascii", 0, 6, "end out of bounds"),
    ] {
        let mut vm = Interpreter::new(module.clone());
        let value = vm.alloc_string(text).unwrap();
        let error = vm
            .execute_function_with_args(
                entry,
                &[value, Value::from_i64(start), Value::from_i64(end)],
            )
            .expect_err("invalid range must be rejected");
        assert!(error.to_string().contains(message), "{error}");
    }
}
