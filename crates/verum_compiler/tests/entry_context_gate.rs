//! Module-wide alias conflicts must stop in-memory compilation before VBC publication.
use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

// Each individual signature is well typed. Only the module-wide validator
// can tell that the two functions use "shared" for different contexts.
const CONFLICT: &str = "module demo.main;
context Alpha {}
context Beta {}
fn one() using [Alpha as shared] {}
fn two() using [Beta as shared] {}
fn main() { print(42); }
";

fn assert_conflict(session: &Session) {
    let diagnostics = session.diagnostics();
    let mut errors = diagnostics.iter().filter(|d| d.is_error());
    let error = errors.next().expect("missing context error");
    assert_eq!(error.code(), Some("E612"), "{diagnostics:?}");
    assert!(error.message().contains("shared"), "{diagnostics:?}");
    assert!(errors.next().is_none(), "{diagnostics:?}");
    assert!(session.take_compiled_vbc().is_none());
}

#[test]
fn embedded_script_and_repl_reject_before_returning_or_recording_vbc() {
    // Both core.script and REPL cells use the interpreter with script mode.
    let new_session = || {
        Session::new(CompilerOptions {
            input: "<script>".into(),
            script_mode: true,
            ..Default::default()
        })
    };
    let mut invalid = new_session();
    let result = CompilationPipeline::new_interpreter(&mut invalid).compile_string_to_vbc(CONFLICT);
    assert!(result.is_err(), "conflicting aliases produced bytecode");
    assert_conflict(&invalid);

    let mut valid = new_session();
    let source = CONFLICT.replace("Beta as shared", "Alpha as shared");
    let module = CompilationPipeline::new_interpreter(&mut valid)
        .compile_string_to_vbc(&source)
        .expect("two functions can alias the same context identically");
    assert!(!valid.has_errors(), "{}", valid.format_diagnostics());
    let recorded = valid.take_compiled_vbc().expect("missing compiled module");
    assert!(std::sync::Arc::ptr_eq(&module, &recorded));

    // The script API owns its session. After the cached handle is gone,
    // extracting the result must preserve its nonempty bytecode allocation.
    let bytes = module.bytecode.as_ptr();
    assert!(!module.bytecode.is_empty());
    drop(recorded);
    drop(valid);
    assert_eq!(std::sync::Arc::strong_count(&module), 1);
    let image = std::sync::Arc::unwrap_or_clone(module);
    assert_eq!(image.bytecode.as_ptr(), bytes);
}

#[test]
fn compile_string_checks_contexts_even_without_execution() {
    let mut invalid = Session::new(CompilerOptions::default());
    let result = CompilationPipeline::new_check(&mut invalid).compile_string(CONFLICT);
    assert!(result.is_err(), "check accepted conflicting aliases");
    assert_conflict(&invalid);

    let mut valid = Session::new(CompilerOptions::default());
    let source = CONFLICT.replace("Beta as shared", "Beta as another");
    CompilationPipeline::new_check(&mut valid)
        .compile_string(&source)
        .expect("different aliases for distinct contexts must remain valid");
    assert!(!valid.has_errors(), "{}", valid.format_diagnostics());
    assert!(valid.take_compiled_vbc().is_none());
}
