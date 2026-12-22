//! Requests after ranged edits, using the same backend as `verum lsp`.
use serde_json::json;
use tower_lsp::{LanguageServer, lsp_types::*};
use verum_lsp::{Backend, service::service};

fn position(uri: &Url, line: u32, column: u32) -> TextDocumentPositionParams {
    TextDocumentPositionParams {
        text_document: TextDocumentIdentifier { uri: uri.clone() },
        position: Position::new(line, column),
    }
}

async fn open(server: &Backend, uri: &Url, source: &str, fmt: serde_json::Value) {
    let result = server
        .initialize(InitializeParams {
            initialization_options: Some(json!({"lint": {"enabled": false}, "fmt": fmt})),
            ..Default::default()
        })
        .await
        .unwrap();
    assert!(matches!(
        result.capabilities.text_document_sync,
        Some(TextDocumentSyncCapability::Options(
            TextDocumentSyncOptions {
                change: Some(TextDocumentSyncKind::INCREMENTAL),
                ..
            }
        ))
    ));
    server
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem::new(uri.clone(), "verum".into(), 1, source.into()),
        })
        .await;
}

async fn change_names(server: &Backend, uri: &Url, ranges: &[Range]) {
    server
        .did_change(DidChangeTextDocumentParams {
            text_document: VersionedTextDocumentIdentifier::new(uri.clone(), 2),
            content_changes: ranges
                .iter()
                .map(|range| TextDocumentContentChangeEvent {
                    range: Some(*range),
                    range_length: Some(3),
                    text: "answer".into(),
                })
                .collect(),
        })
        .await;
}

#[tokio::test]
async fn concurrent_requests_and_rename_see_both_updated_occurrences() {
    let (service, _socket) = service();
    let server = service.inner();
    let uri = Url::parse("file:///requests.vr").unwrap();
    let source = "fn old() -> Int { 42 }\nfn caller() -> Int {\n    old()\n}\n";
    open(server, &uri, source, json!({"enabled": false})).await;
    change_names(
        server,
        &uri,
        &[
            Range::new(Position::new(0, 3), Position::new(0, 6)),
            Range::new(Position::new(2, 4), Position::new(2, 7)),
        ],
    )
    .await;

    let call = position(&uri, 2, 6);
    let (completion, hover, definition, references) = tokio::join!(
        server.completion(CompletionParams {
            text_document_position: position(&uri, 2, 4),
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
            context: None
        }),
        server.hover(HoverParams {
            text_document_position_params: call.clone(),
            work_done_progress_params: Default::default(),
        }),
        server.goto_definition(GotoDefinitionParams {
            text_document_position_params: call.clone(),
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        }),
        server.references(ReferenceParams {
            text_document_position: call.clone(),
            context: ReferenceContext {
                include_declaration: true
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        })
    );
    let items = match completion.unwrap().expect("completion after rename") {
        CompletionResponse::Array(items) => items,
        CompletionResponse::List(list) => list.items,
    };
    assert!(items.iter().any(|item| item.label == "answer"));
    assert!(!items.iter().any(|item| item.label == "old"));
    let HoverContents::Markup(content) = hover.unwrap().expect("call hover").contents else {
        panic!("missing signature");
    };
    assert!(
        content.value.contains("answer") && content.value.contains("Int"),
        "{}",
        content.value
    );
    let GotoDefinitionResponse::Scalar(location) = definition.unwrap().expect("resolved call")
    else {
        panic!("expected a single function declaration");
    };
    assert_eq!(location.uri, uri);
    assert_eq!(location.range.start.line, 0);

    let expected = [
        Range::new(Position::new(0, 3), Position::new(0, 9)),
        Range::new(Position::new(2, 4), Position::new(2, 10)),
    ];
    let references = references.unwrap().expect("references");
    assert_eq!(references.len(), expected.len());
    for range in expected {
        assert!(
            references.contains(&Location::new(uri.clone(), range)),
            "{references:?}"
        );
    }

    server
        .prepare_rename(call.clone())
        .await
        .unwrap()
        .expect("renamable call");
    let workspace = server
        .rename(RenameParams {
            text_document_position: call,
            new_name: "result_value".into(),
            work_done_progress_params: Default::default(),
        })
        .await
        .unwrap()
        .expect("rename");
    let changes = workspace.changes.unwrap();
    assert_eq!(changes.len(), 1);
    let edits = &changes[&uri];
    assert_eq!(edits.len(), expected.len());
    for range in expected {
        assert!(edits.contains(&TextEdit::new(range, "result_value".into())));
    }
}

#[tokio::test]
async fn completion_in_a_large_file_includes_a_new_declaration_and_drops_it_on_close() {
    let (service, _socket) = service();
    let server = service.inner();
    let uri = Url::parse("file:///completions.vr").unwrap();
    let mut source = "fn old() {}\n".to_owned();
    for index in 1..1000 {
        source.push_str(&format!("fn func{index}() {{}}\n"));
    }
    open(server, &uri, &source, json!({"enabled": false})).await;
    change_names(
        server,
        &uri,
        &[Range::new(Position::new(0, 3), Position::new(0, 6))],
    )
    .await;
    let params = CompletionParams {
        text_document_position: position(&uri, 999, 0),
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
        context: None,
    };
    let items = match server.completion(params.clone()).await.unwrap().unwrap() {
        CompletionResponse::Array(items) => items,
        CompletionResponse::List(list) => list.items,
    };
    for name in ["answer", "func500", "func999"] {
        assert!(
            items.iter().any(|item| item.label == name),
            "missing {name}"
        );
    }
    assert!(!items.iter().any(|item| item.label == "old"));
    server
        .did_close(DidCloseTextDocumentParams {
            text_document: TextDocumentIdentifier { uri },
        })
        .await;
    assert!(server.completion(params).await.unwrap().is_none());
}

#[cfg(unix)]
#[tokio::test]
async fn formatter_receives_the_edited_source_and_replaces_the_current_range() {
    use std::os::unix::fs::PermissionsExt;
    // Probe only the process boundary. cli_format_unification covers the formatter itself.
    let dir = tempfile::tempdir().unwrap();
    let binary = dir.path().join("formatter");
    std::fs::write(
        &binary,
        r#"#!/bin/sh
[ "$1" = fmt ] && [ "$2" = --stdin ] || exit 1
[ "$(cat)" = "fn answer(){}" ] || exit 2
printf 'fn answer() {}\n'
"#,
    )
    .unwrap();
    std::fs::set_permissions(&binary, std::fs::Permissions::from_mode(0o700)).unwrap();

    let (service, _socket) = service();
    let server = service.inner();
    let uri = Url::parse("file:///format.vr").unwrap();
    open(
        server,
        &uri,
        "fn old(){}",
        json!({"enabled":true, "binary":binary}),
    )
    .await;
    change_names(
        server,
        &uri,
        &[Range::new(Position::new(0, 3), Position::new(0, 6))],
    )
    .await;
    let edits = server
        .formatting(DocumentFormattingParams {
            text_document: TextDocumentIdentifier { uri },
            options: FormattingOptions::default(),
            work_done_progress_params: Default::default(),
        })
        .await
        .unwrap()
        .expect("one formatter edit");
    assert_eq!(
        edits,
        [TextEdit::new(
            Range::new(Position::new(0, 0), Position::new(0, 13)),
            "fn answer() {}\n".into()
        )]
    );
}
