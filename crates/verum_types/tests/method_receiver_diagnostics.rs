//! E400 distinguishes missing receiver information from a missing method.
use verum_ast::{FileId, Span};
use verum_common::List;
use verum_diagnostics::Diagnostic;
use verum_fast_parser::FastParser;
use verum_types::{TypeChecker, source_files::SourceFileRegistry};

fn rejected_calls(source: &str, calls: &[&str]) -> List<Diagnostic> {
    let files = SourceFileRegistry::new();
    let owner = FileId::new(17);
    files.register_file_with_id(owner, "receivers.vr", source);
    let module = FastParser::new().parse_module_str(source, owner).unwrap();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    let mut errors = checker.prepare_module_declarations(&module);
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    let errors: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    assert_eq!(errors.len(), calls.len(), "{errors:?}");
    errors
        .iter()
        .zip(calls)
        .map(|(error, &call)| {
            let start = source.find(call).unwrap() as u32;
            let expected = Span::new(start, start + call.len() as u32, owner);
            assert_eq!(error.span(), expected, "{error:?}");
            let diagnostic =
                error.to_diagnostic_with_span(Some(|span| files.span_to_line_col(span)));
            assert!(diagnostic.is_error());
            assert_eq!(diagnostic.code(), Some("E400"));
            assert_eq!(
                diagnostic.primary_span(),
                Some(&files.span_to_line_col(expected))
            );
            diagnostic
        })
        .collect()
}

fn assert_unresolved(error: &Diagnostic, method: &str) {
    assert_eq!(
        error.message(),
        format!("cannot infer the receiver type for method `{method}`")
    );
    let [help] = error.helps() else {
        panic!("expected receiver advice: {error:?}")
    };
    assert!(help.message.contains("earlier error"));
    assert!(help.message.contains("type annotation"));
    assert!(!help.message.contains("spelling") && !help.message.contains("protocol"));
}

#[test]
fn failed_initializer_and_each_later_call_keep_their_own_errors() {
    let source = "fn probe(source: Bool) {
            let sink = source.open_missing();
            sink.consume();
            sink.flush();
        }";
    let errors = rejected_calls(
        source,
        &["source.open_missing()", "sink.consume()", "sink.flush()"],
    );
    assert!(
        errors[0]
            .message()
            .starts_with("no method named `open_missing` found for type `Bool`"),
        "{errors:?}"
    );
    assert!(errors[0].message().contains("check method name spelling"));
    assert_unresolved(&errors[1], "consume");
    assert_unresolved(&errors[2], "flush");
}

#[test]
fn an_unconstrained_closure_parameter_also_needs_a_receiver_type() {
    let errors = rejected_calls(
        "fn probe() { let f = |item| item.consume(); }",
        &["item.consume()"],
    );
    assert_unresolved(&errors[0], "consume");
}

#[test]
fn a_declared_type_parameter_is_not_an_inference_hole() {
    let errors = rejected_calls(
        "fn probe<T>(input: T) { input.consume(); }",
        &["input.consume()"],
    );
    assert!(
        errors[0]
            .message()
            .starts_with("no method named `consume` found for type `T`")
    );
    assert!(errors[0].message().contains("protocol"));
}
