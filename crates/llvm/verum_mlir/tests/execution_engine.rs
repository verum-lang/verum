use verum_mlir::{
    Context, ExecutionEngine, StringRef,
    ir::{Location, Module},
};

#[test]
fn execution_engine_rejects_invalid_options_before_calling_llvm() {
    let context = Context::new();
    let module = Module::new(Location::unknown(&context));
    assert!(ExecutionEngine::new(&module, 4, &[], false, false).is_err());
    assert!(ExecutionEngine::new(&module, 2, &["lib\0bad"], false, false).is_err());
}

#[test]
fn string_ref_preserves_explicit_length_including_a_trailing_zero() {
    for text in ["", "a", "a\0", "a\0b"] {
        assert_eq!(StringRef::new(text).as_str().unwrap(), text);
    }
}
