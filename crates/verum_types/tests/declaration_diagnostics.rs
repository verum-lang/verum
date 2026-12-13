use verum_ast::{FileId, Span};
use verum_error::unified::VerumError;
use verum_types::TypeError;

#[test]
fn import_conflicts_preserve_the_site_and_reason_across_renderers() {
    let span = Span::new(4, 17, FileId::new(9));
    let reason = "source dependencies changed while loading demo.Item: the cog name changed";
    let error = TypeError::SourceRegistration {
        message: reason.into(),
        span,
    };
    assert!(error.is_soundness_critical());
    assert_eq!(error.span(), span);
    assert_eq!(error.to_string(), reason);
    assert_eq!(error.to_diagnostic().message(), reason);
    let unified = VerumError::from(error).to_string();
    assert!(unified.contains(reason), "{unified}");
    assert!(!unified.contains("universe"), "{unified}");
}

#[test]
fn invalid_universes_still_require_the_universe_diagnostic() {
    let error = TypeError::UniverseBinding {
        message: "undeclared universe variable".into(),
        span: Span::dummy(),
    };
    assert!(error.is_soundness_critical());
    assert_eq!(
        error.to_diagnostic().message(),
        "invalid universe annotation: undeclared universe variable"
    );
}

#[test]
fn a_missing_declaration_site_does_not_invent_a_location() {
    let error = TypeError::SourceRegistration {
        span: Span::dummy(),
        message: "conflicting source declarations".into(),
    };
    let diagnostic = error.to_diagnostic_with_span(Some(|_| panic!("missing source")));
    assert!(diagnostic.primary_span().is_none());
    assert_eq!(diagnostic.message(), "conflicting source declarations");
}
