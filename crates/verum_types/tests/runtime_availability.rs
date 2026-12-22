//! Availability belongs to the selected declaration and follows neither
//! similarly named callables nor arbitrary panic expressions.
#[allow(dead_code)]
#[path = "support/callable_diagnostics.rs"]
mod callable_diagnostics;
use callable_diagnostics::{check, errors};
use verum_types::TypeError;

const PROVIDER: &str = r#"
    @stub_runtime(SAMPLE)
    fn render(n: Int) -> Int { let _ = n; panic("offline") }
    type Handle is { n: Int };
    implement Handle {
        @stub_runtime(CREATE)
        fn create(n: Int) -> Handle { let _ = n; panic("offline") }
        @stub_runtime(READ)
        fn read(&self) -> Int { let _ = self; panic("offline") }
    }
"#;

#[test]
fn unavailable_declarations_fail_at_the_client_site() {
    for (expression, operation) in [
        ("render(73)", "SAMPLE"),
        ("(render)(73)", "SAMPLE"),
        ("let f = render; f(73)", "SAMPLE"),
        ("unsafe { render(73) }", "SAMPLE"),
        ("Handle.create(73).n", "CREATE"),
        ("h.read()", "READ"),
        ("let f = h.read; f()", "READ"),
    ] {
        let source = format!("{PROVIDER} fn probe(h: &Handle) -> Int {{ {expression} }}");
        let (checker, failures) = check(&source);
        let error = failures
            .iter()
            .chain(checker.diagnostic_sources())
            .find(|error| {
                matches!(error,TypeError::UnavailableRuntimeOperation {operation: actual,..}
                if actual.as_str()==operation)
            })
            .unwrap_or_else(|| {
                panic!(
                    "{expression}: {failures:?} {:?}",
                    checker.diagnostic_sources()
                )
            });
        let span = error.span();
        assert!(
            span.start as usize >= PROVIDER.len()
                && span.start < span.end
                && span.end as usize <= source.len(),
            "{error:?}"
        );
        let diagnostic = error.to_diagnostic();
        assert_eq!(diagnostic.code(), Some("E434"));
        assert!(diagnostic.message().contains(operation));
        assert!(
            diagnostic
                .helps()
                .iter()
                .any(|help| help.message.contains("alternative"))
        );
    }
}

#[test]
fn application_errors_are_checked_before_availability() {
    for expression in ["render(true)", "(render)(true)", "Handle.create(true).n"] {
        let source = format!("{PROVIDER} fn probe() -> Int {{ {expression} }}");
        let (checker, failures) = check(&source);
        let all = failures.iter().chain(checker.diagnostic_sources());
        assert!(
            all.clone()
                .any(|error| matches!(error, TypeError::Mismatch { .. })),
            "{expression}: {failures:?} {:?}",
            checker.diagnostic_sources()
        );
        assert!(
            !all.clone()
                .any(|error| matches!(error, TypeError::UnavailableRuntimeOperation { .. })),
            "{expression}: {failures:?}"
        );
    }
}

#[test]
fn ordinary_panics_shadowing_and_advisory_attributes_are_not_refusals() {
    for body in [
        "fn probe()->Int { let render=|n: Int| n; render(73) }",
        "fn probe(render: fn(Int)->Int)->Int { render(73) }",
        "fn probe()->Int { panic(\"offline\") }",
        "fn probe(n: Int)->Int { if n<0 { panic(\"SAMPLE is not implemented in this runtime\") } n }",
        "@stub_runtime fn old(n: Int)->Int { n } fn probe()->Int { old(73) }",
    ] {
        let got = errors(&format!("{PROVIDER} {body}"));
        assert!(got.is_empty(), "{body}: {got:?}");
    }
}

#[test]
fn malformed_markers_are_rejected_even_without_a_client() {
    for marker in [
        "@stub_runtime()",
        "@stub_runtime(A,B)",
        "@stub_runtime(\"A\")",
        "@stub_runtime(1)",
        "@stub_runtime(impl_name.method)",
        "@stub_runtime(A) @stub_runtime(B)",
    ] {
        let got = errors(&format!("{marker} fn unused()->Int {{ 73 }}"));
        assert!(
            got.iter().any(|e| e.contains("@stub_runtime")),
            "{marker}: {got:?}"
        );
    }
}
