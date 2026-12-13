//! Source labels and reviewable edits must agree with the live editor revision.
use tower_lsp::lsp_types::{
    CodeActionContext, CodeActionOrCommand, Diagnostic, NumberOrString, Position, Range, Url,
};
use verum_ast::FileId;
use verum_common::List;
use verum_lsp::{
    code_actions::code_actions, diagnostics::project_diagnostics, document::DocumentState,
};

fn finding(document: &DocumentState, uri: &Url) -> Diagnostic {
    let (diagnostics, _) = project_diagnostics(
        &document.diagnostics,
        &document.text,
        uri,
        &document.diagnostic_sources,
    );
    let matches = diagnostics
        .iter()
        .filter(|issue| issue.code == Some(NumberOrString::String("E404".into())))
        .collect::<List<_>>();
    let [label] = matches.as_slice() else {
        panic!("{diagnostics:?}")
    };
    (*label).clone()
}

fn suggestions(
    document: &DocumentState,
    uri: &Url,
    label: Diagnostic,
) -> List<(Range, verum_common::Text)> {
    let range = label.range;
    let context = CodeActionContext {
        diagnostics: vec![label],
        only: None,
        trigger_kind: None,
    };
    code_actions(document, range, context, uri)
        .into_iter()
        .filter_map(|item| {
            let CodeActionOrCommand::CodeAction(action) = item else {
                return None;
            };
            if !action.title.starts_with("Use field ") {
                return None;
            }
            assert_eq!(action.is_preferred, Some(false));
            let changes = action.edit.unwrap().changes.unwrap();
            assert_eq!(changes.len(), 1);
            let [edit] = changes[uri].as_slice() else {
                panic!("{changes:?}")
            };
            Some((edit.range, edit.new_text.as_str().into()))
        })
        .collect()
}

#[test]
fn field_edits_use_utf16_and_keep_the_original_shorthand_value() {
    let uri = Url::parse("file:///src/report.vr").unwrap();
    let prefix = "type Row is { count: Int };\r\n";
    for (body, replacement) in [
        ("fn read(r: Row) -> Int { /* 🧭 */ r.cout }", "count"),
        ("fn build() { /* 🧭 */ let r = Row { cout: 7 }; }", "count"),
        (
            "fn build(cout: Int) -> Row { /* 🧭 */ Row { cout } }",
            "count: cout",
        ),
    ] {
        let source = format!("{prefix}{body}");
        let mut document = DocumentState::new(source.clone(), 1, FileId::new(1));
        let label = finding(&document, &uri);
        let start = body[..body.rfind("cout").unwrap()].encode_utf16().count() as u32;
        let expected = Range::new(Position::new(1, start), Position::new(1, start + 4));
        assert_eq!(label.range, expected, "{body}");
        let data = label.data.as_ref().unwrap();
        assert!(data["verum"]["help"][0].as_str().unwrap().contains("count"));
        assert_eq!(data["verum"]["suggestedFixes"].as_array().unwrap().len(), 1);
        let mut omitted = label.clone();
        omitted.data = None;
        let mut obsolete = label.clone();
        obsolete.data.as_mut().unwrap()["verum"]["suggestedFixes"][0]["replacement"] =
            serde_json::json!("old_name");
        for report in [label.clone(), omitted, obsolete] {
            let fixes = suggestions(&document, &uri, report);
            assert_eq!(fixes.as_slice(), &[(expected, replacement.into())]);
        }
        let offset = source.rfind("cout").unwrap();
        let mut corrected = source;
        corrected.replace_range(offset..offset + 4, replacement);
        document.try_update(corrected, 2).unwrap();
        assert!(
            !document.diagnostics.iter().any(|issue| issue.is_error()),
            "{:?}",
            document.diagnostics
        );
        assert!(
            suggestions(&document, &uri, label).is_empty(),
            "old edit after update"
        );
    }
}

#[test]
fn repeated_message_at_another_range_cannot_restore_an_old_edit() {
    let uri = Url::parse("file:///src/report.vr").unwrap();
    let source = "type Row is { count: Int }; fn read(r: Row) -> Int { r.cout }";
    let mut document = DocumentState::new(source.into(), 1, FileId::new(1));
    let label = finding(&document, &uri);
    document.try_update(format!("// 🛠\n{source}"), 2).unwrap();
    let current = finding(&document, &uri);
    assert_eq!(label.message, current.message);
    assert_ne!(label.range, current.range);
    assert_eq!(suggestions(&document, &uri, current).len(), 1);
    assert!(suggestions(&document, &uri, label).is_empty());
}
