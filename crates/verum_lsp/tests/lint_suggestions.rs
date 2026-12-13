use serde_json::json;
use tower_lsp::lsp_types::{DiagnosticSeverity, NumberOrString, Position, Range};
use verum_lsp::lint_report::Finding;

#[test]
fn inspect_v1_without_guidance_roundtrips_and_repeated_help_stays_single() {
    let legacy = json!({
        "rule": "deprecated-syntax", "severity": 1, "message": "Use Heap.new",
        "position": null, "edits": []
    });
    let issue: Finding = serde_json::from_value(legacy.clone()).unwrap();
    assert_eq!(serde_json::to_value(&issue).unwrap(), legacy);
    assert_eq!(issue.diagnostic().message, "Use Heap.new");
    for guidance in ["", " \n", " Use Heap.new  "] {
        let mut copy = legacy.clone();
        copy["suggestion"] = json!(guidance);
        let issue: Finding = serde_json::from_value(copy).unwrap();
        assert_eq!(issue.diagnostic().message, "Use Heap.new");
        assert!(
            Finding::distinct_suggestion(&issue.message, issue.suggestion.as_deref()).is_none()
        );
    }
}

#[test]
fn guidance_preserves_the_original_lint_identity_and_utf16_location_without_edits() {
    let snapshot = json!({
        "rule": "unused-import", "severity": 2, "message": "Неиспользуемый импорт",
        "suggestion": "Удалите импорт 🛠️", "position": {"line":1, "character":6},
        "edits": []
    });
    let issue: Finding = serde_json::from_value(snapshot.clone()).unwrap();
    let diagnostic = issue.diagnostic();
    assert_eq!(
        diagnostic.message,
        "Неиспользуемый импорт\nУдалите импорт 🛠️"
    );
    assert_eq!(
        diagnostic.code,
        Some(NumberOrString::String("unused-import".into()))
    );
    assert_eq!(diagnostic.severity, Some(DiagnosticSeverity::WARNING));
    assert_eq!(diagnostic.source.as_deref(), Some("verum-lint"));
    let point = Position::new(1, 6);
    assert_eq!(diagnostic.range, Range::new(point, point));
    assert_eq!(serde_json::to_value(&issue).unwrap(), snapshot);
}
