use super::native_monomorphization_error;
use crate::phases::VbcMonomorphizationPhase;
use verum_common::strictness::ESCAPE_HINT;
use verum_diagnostics::DiagnosticBuilder;
use verum_vbc::{
    module::{FunctionDescriptor, VbcModule},
    types::StringId,
};

#[test]
fn strict_native_failure_preserves_the_vbc_error_once() {
    // Invalid function extent fails during discovery, before any LLVM work.
    let mut module = VbcModule::new("broken_body".into());
    let mut function = FunctionDescriptor::new(StringId::EMPTY);
    function.bytecode_length = 1;
    module.add_function(function);
    let Err(diagnostics) = VbcMonomorphizationPhase::new()
        .without_cache()
        .monomorphize(&module)
    else {
        panic!("monomorphization accepted a missing function body");
    };
    let report = native_monomorphization_error(&diagnostics).to_string();
    for part in [
        "error<E0801>: Monomorphization failed:",
        "exceeds module bytecode",
        ESCAPE_HINT,
    ] {
        assert_eq!(report.matches(part).count(), 1, "{report}");
    }
    assert!(!report.contains("Diagnostic {"), "{report}");
}

#[test]
fn strict_native_failure_keeps_notes_and_help_in_order() {
    let diagnostic = DiagnosticBuilder::error()
        .code("E0801")
        .message("missing witness for Ord.gt")
        .add_note("required by the receiver")
        .help("check the protocol bounds")
        .build();
    let report = native_monomorphization_error(&[diagnostic]).to_string();
    assert!(report.contains("error<E0801>: missing witness for Ord.gt"));
    assert!(report.contains("note: required by the receiver\n  help: check the protocol bounds"));
}
