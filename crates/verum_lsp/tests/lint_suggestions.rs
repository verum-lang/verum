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

#[test]
fn inspection_v1_is_shared_by_the_producer_and_language_clients() {
    use verum_common::{lint_report::LintReport, span_utils::lsp::offset_to_lsp_position};

    let source = "// 🛠 TODO\r\n";
    let offset = source.find("TODO").unwrap();
    let expected = json!({
        "schema_version": 1,
        "files": [{
            "path": "sample.vr",
            "source_hash": "b3c63368baee55d3161e48629d88d422b130b764e7b6c53c32799d8d41003ba7",
            "parsed": true,
            "findings": [{
                "rule": "todo-in-code",
                "severity": 2,
                "message": "Pending work",
                "suggestion": "Describe the remaining work",
                "position": {"line": 0, "character": 6},
                "edits": [{
                    "range": {
                        "start": {"line": 0, "character": 6},
                        "end": {"line": 0, "character": 10}
                    },
                    "newText": "NOTE"
                }]
            }]
        }]
    });
    let report: LintReport = serde_json::from_value(expected.clone()).unwrap();
    assert_eq!(report.schema_version, LintReport::SCHEMA_VERSION);
    let finding: &Finding = &report.files[0].findings[0];
    let start = offset_to_lsp_position(offset, source);
    let end = offset_to_lsp_position(offset + "TODO".len(), source);
    assert_eq!(finding.edits[0].range, Range::new(start, end));
    let diagnostic: tower_lsp::lsp_types::Diagnostic = finding.diagnostic();
    assert_eq!(diagnostic.range, Range::new(start, start));
    assert_eq!(
        diagnostic.message,
        "Pending work\nDescribe the remaining work"
    );
    assert_eq!(serde_json::to_value(&report).unwrap(), expected);
}
