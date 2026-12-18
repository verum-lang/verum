//! Checked local declarations must survive the public source compiler.
use verum_compiler::api::{CompilationErrorKind, compile_to_vbc};
use verum_vbc::{
    deserialize::deserialize_module_validated, interpreter::Interpreter, serialize::serialize_module,
};

const SOURCE: &str = r#"
fn first(value: Int) -> Int { 11 }
static HANDLER: fn(Int) -> Int = first;
fn main() -> Int {
    let HANDLER = |value| value + 1;
    HANDLER(72)
}
"#;

#[test]
fn a_checked_local_callable_wins_over_the_static_in_source_and_wire() {
    let module = compile_to_vbc(SOURCE).expect("checked local closure");
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        let main = image
            .find_function_by_name("main")
            .or_else(|| image.find_function_by_unique_bare_suffix("main"))
            .unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn a_shadowing_local_with_an_open_input_is_rejected_before_codegen() {
    let ambiguous = SOURCE.replace("value + 1", "73").replace("HANDLER(72)", "73");
    let error = compile_to_vbc(&ambiguous).expect_err("no evidence for the local input");
    assert_eq!(error.kind, CompilationErrorKind::TypeError);
    assert!(
        error.diagnostics.iter().any(|d| d.code() == Some("E404")),
        "{error:?}"
    );
}
