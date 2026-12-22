use super::*;

/// Poll exactly once. Holding the project gate is a deterministic stand-in for
/// analysis of an earlier revision, without relying on wall-clock sleeps.
fn poll_once<F: std::future::Future + ?Sized>(
    future: std::pin::Pin<&mut F>,
) -> std::task::Poll<F::Output> {
    let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
    future.poll(&mut cx)
}

fn token_request(uri: &Url) -> SemanticTokensParams {
    SemanticTokensParams {
        text_document: TextDocumentIdentifier::new(uri.clone()),
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    }
}

#[tokio::test]
async fn semantic_requests_follow_queued_changes_on_their_own_document_only() {
    let (service, _socket) = tower_lsp::LspService::new(Backend::new);
    let server = service.inner();
    let uri = Url::parse("file:///pending-edit.vr").unwrap();
    let other = Url::parse("file:///unrelated.vr").unwrap();
    for file in [&uri, &other] {
        server
            .documents
            .open(file.clone(), "// longer comment".into(), 1);
    }
    let Some(SemanticTokensResult::Tokens(first)) = server
        .semantic_tokens_full(token_request(&uri))
        .await
        .unwrap()
    else {
        panic!("missing base")
    };
    let project = server.project_gate.lock().await;
    let mut change = server.did_change(DidChangeTextDocumentParams {
        text_document: VersionedTextDocumentIdentifier {
            uri: uri.clone(),
            version: 2,
        },
        content_changes: vec![TextDocumentContentChangeEvent {
            range: None,
            range_length: None,
            text: "// α".into(),
        }],
    });
    assert!(poll_once(change.as_mut()).is_pending());
    let mut delta = server.semantic_tokens_full_delta(SemanticTokensDeltaParams {
        text_document: TextDocumentIdentifier::new(uri.clone()),
        previous_result_id: first.result_id.clone().unwrap(),
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    });
    let mut full = server.semantic_tokens_full(token_request(&uri));
    let mut range = server.semantic_tokens_range(SemanticTokensRangeParams {
        text_document: TextDocumentIdentifier::new(uri.clone()),
        range: Range::new(Position::new(0, 6), Position::new(0, 10)),
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    });
    assert!(poll_once(delta.as_mut()).is_pending(), "stale delta");
    assert!(poll_once(full.as_mut()).is_pending(), "stale full response");
    assert!(poll_once(range.as_mut()).is_pending(), "stale range");
    let mut unrelated = server.semantic_tokens_full(token_request(&other));
    assert!(poll_once(unrelated.as_mut()).is_ready());
    drop(project);
    change.await;
    let Some(SemanticTokensFullDeltaResult::TokensDelta(edits)) = delta.await.unwrap() else {
        panic!("missing token delta")
    };
    assert!(!edits.edits.is_empty());
    let Some(SemanticTokensResult::Tokens(updated)) = full.await.unwrap() else {
        panic!("missing updated snapshot")
    };
    assert_ne!(updated.result_id, first.result_id);
    assert_eq!(edits.result_id, updated.result_id);
    assert_eq!(updated.data.len(), 1);
    assert_eq!(updated.data[0].length, 4);
    let Some(SemanticTokensRangeResult::Tokens(view)) = range.await.unwrap() else {
        panic!("missing range")
    };
    assert!(view.data.is_empty());
}

#[tokio::test]
async fn pending_text_is_released_on_cancel_rejection_and_close() {
    let (service, _socket) = tower_lsp::LspService::new(Backend::new);
    let server = service.inner();
    let uri = Url::parse("file:///barrier.vr").unwrap();
    let project = server.project_gate.lock().await;
    let mut open = server.did_open(DidOpenTextDocumentParams {
        text_document: TextDocumentItem::new(uri.clone(), "verum".into(), 1, "// text".into()),
    });
    assert!(poll_once(open.as_mut()).is_pending());
    let mut before = server.semantic_tokens_full(token_request(&uri));
    assert!(poll_once(before.as_mut()).is_pending());
    drop(open);
    assert!(before.await.unwrap().is_none());
    assert!(server.pending_text.is_empty());

    server.documents.open(uri.clone(), "// accepted".into(), 1);
    let mut rejected = server.did_change(DidChangeTextDocumentParams {
        text_document: VersionedTextDocumentIdentifier {
            uri: uri.clone(),
            version: 1,
        },
        content_changes: vec![TextDocumentContentChangeEvent {
            range: None,
            range_length: None,
            text: "// stale".into(),
        }],
    });
    assert!(poll_once(rejected.as_mut()).is_pending());
    let mut waiting = server.semantic_tokens_full(token_request(&uri));
    assert!(poll_once(waiting.as_mut()).is_pending());
    drop(project);
    rejected.await;
    let Some(SemanticTokensResult::Tokens(tokens)) = waiting.await.unwrap() else {
        panic!("expected retained document")
    };
    assert_eq!(tokens.data[0].length, 11);
    assert!(server.pending_text.is_empty());

    let project = server.project_gate.lock().await;
    let mut close = server.did_close(DidCloseTextDocumentParams {
        text_document: TextDocumentIdentifier::new(uri.clone()),
    });
    assert!(poll_once(close.as_mut()).is_pending());
    let mut closing = server.semantic_tokens_full(token_request(&uri));
    assert!(poll_once(closing.as_mut()).is_pending());
    drop(project);
    close.await;
    assert!(closing.await.unwrap().is_none());
    assert!(server.pending_text.is_empty());
    assert!(!server.has_cached_semantic_tokens(&uri));
}

#[tokio::test]
async fn superseded_requests_end_without_waiting_for_a_newer_edit() {
    let (service, _socket) = tower_lsp::LspService::new(Backend::new);
    let server = service.inner();
    let uri = Url::parse("file:///superseded.vr").unwrap();
    let project = server.project_gate.lock().await;
    let mut open = server.did_open(DidOpenTextDocumentParams {
        text_document: TextDocumentItem::new(uri.clone(), "verum".into(), 1, "// text".into()),
    });
    assert!(poll_once(open.as_mut()).is_pending());
    let mut stale = server.semantic_tokens_full(token_request(&uri));
    assert!(poll_once(stale.as_mut()).is_pending());
    let mut edit = server.did_change(DidChangeTextDocumentParams {
        text_document: VersionedTextDocumentIdentifier {
            uri: uri.clone(),
            version: 2,
        },
        content_changes: vec![TextDocumentContentChangeEvent {
            range: None,
            range_length: None,
            text: "// latest".into(),
        }],
    });
    assert!(poll_once(edit.as_mut()).is_pending());
    assert_eq!(
        stale.await.unwrap_err().code,
        tower_lsp::jsonrpc::ErrorCode::ContentModified,
    );
    let mut latest = server.semantic_tokens_full(token_request(&uri));
    assert!(poll_once(latest.as_mut()).is_pending());
    drop(project);
    open.await;
    assert!(poll_once(latest.as_mut()).is_pending());
    edit.await;
    let Some(SemanticTokensResult::Tokens(tokens)) = latest.await.unwrap() else {
        panic!("missing newer text")
    };
    assert_eq!(tokens.data[0].length, 9);
    assert!(server.pending_text.is_empty());
}

#[tokio::test]
async fn refinement_uses_the_open_buffer_and_refuses_stale_responses() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("draft.vr");
    std::fs::write(&path, "invalid disk source").unwrap();
    let uri = Url::from_file_path(&path).unwrap();
    let (service, _socket) = tower_lsp::LspService::new(Backend::new);
    let backend = service.inner();
    backend
        .documents
        .open(uri.clone(), "fn main() {}".into(), 1);
    let request = ValidateRefinementParams {
        text_document: TextDocumentIdentifier { uri: uri.clone() },
        position: Position::new(0, 3),
        mode: crate::lsp_config::ValidationMode::Quick,
    };
    let response = backend
        .handle_validate_refinement(request.clone())
        .await
        .unwrap();
    assert_eq!(response["status"], "not_applicable");
    assert_eq!(response["valid"], false);
    let snapshot = backend.refinement_snapshot(&uri).unwrap();
    backend
        .documents
        .try_update(&uri, "fn main(".into(), 2)
        .unwrap();
    assert!(backend.handle_validate_refinement(request).await.is_err());
    assert_eq!(
        backend
            .refinement_response(&uri, &snapshot, Ok(response))
            .unwrap_err()
            .code,
        tower_lsp::jsonrpc::ErrorCode::ContentModified
    );
}

#[tokio::test]
async fn old_revision_and_reopened_document_cannot_publish() {
    let (service, _socket) = tower_lsp::LspService::new(Backend::new);
    let backend = service.inner();
    let uri = Url::parse("file:///late-diagnostics.vr").unwrap();
    backend.documents.open(uri.clone(), String::new(), 1);
    let old = backend.documents.diagnostic_snapshot(&uri).unwrap();
    backend
        .documents
        .try_update(&uri, "// changed".into(), 2)
        .unwrap();
    let guard = backend.project_gate.clone().lock_owned().await;
    assert!(!backend.checks.publish_snapshot(&guard, &uri, &old, vec![]).await);
    backend.documents.close(&uri);
    backend.documents.open(uri.clone(), String::new(), 1);
    assert!(!backend.checks.publish_snapshot(&guard, &uri, &old, vec![]).await);
}

#[tokio::test]
async fn initialized_keeps_the_clients_workspace_root() {
    let root = tempfile::tempdir().unwrap();
    let (service, _socket) = tower_lsp::LspService::new(Backend::new);
    let backend = service.inner();
    #[allow(deprecated)]
    let params = InitializeParams {
        root_uri: Some(Url::from_directory_path(root.path()).unwrap()),
        ..Default::default()
    };
    backend.initialize(params).await.unwrap();
    // Created after initialize: resolution must use the selected root,
    // not an old entry retained by the initial directory scan.
    let path = root.path().join("late.vr");
    std::fs::write(&path, "fn answer() -> Int { 42 }").unwrap();
    backend.initialized(InitializedParams {}).await;
    let uri = Url::from_file_path(&path).unwrap();
    assert_eq!(
        backend.workspace_index.resolve_mount(&uri, "late"),
        Some(uri)
    );
}

#[tokio::test]
async fn invalid_and_closed_documents_remove_stale_exports() {
    let (service, _socket) = tower_lsp::LspService::new(Backend::new);
    let backend = service.inner();
    backend
        .config
        .apply_json(&serde_json::json!({"lintEnabled": false}));
    let uri = Url::parse("file:///stale-index.vr").unwrap();
    backend
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem {
                uri: uri.clone(),
                language_id: "verum".into(),
                version: 1,
                text: "fn answer() -> Int { 42 }".into(),
            },
        })
        .await;
    assert_eq!(
        backend
            .workspace_index
            .find_symbol_across_workspace("answer")
            .len(),
        1
    );
    backend
        .did_change(DidChangeTextDocumentParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: uri.clone(),
                version: 2,
            },
            content_changes: vec![TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text: "fn answer() -> Int {".into(),
            }],
        })
        .await;
    assert!(
        backend
            .workspace_index
            .find_symbol_across_workspace("answer")
            .is_empty()
    );
    backend
        .did_change(DidChangeTextDocumentParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: uri.clone(),
                version: 3,
            },
            content_changes: vec![TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text: "fn answer() -> Int { 42 }".into(),
            }],
        })
        .await;
    assert_eq!(
        backend
            .workspace_index
            .find_symbol_across_workspace("answer")
            .len(),
        1
    );
    backend
        .did_close(DidCloseTextDocumentParams {
            text_document: TextDocumentIdentifier { uri },
        })
        .await;
    assert!(
        backend
            .workspace_index
            .find_symbol_across_workspace("answer")
            .is_empty()
    );
}

mod project;
