//! Regression tests for `did_close` cache eviction (T0746) and avoiding
//! redundant disk reads on unchanged read-only queries (T0752).

use tower_lsp::lsp_types::*;
use tower_lsp::{LanguageServer, LspService};
use verum_lsp::Backend;

#[tokio::test]
async fn did_close_evicts_semantic_token_cache() {
    let (service, _socket) = LspService::new(Backend::new);
    let backend = service.inner();

    let uri = Url::parse("file:///tmp/verum_lsp_eviction_test.vr").unwrap();
    let text = "fn greet(name: Text) -> Text {\n    name\n}\n".to_string();

    backend
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem {
                uri: uri.clone(),
                language_id: "verum".to_string(),
                version: 1,
                text: text.clone(),
            },
        })
        .await;

    // Populate semantic_token_cache via semantic_tokens_full_delta
    let first = backend
        .semantic_tokens_full_delta(SemanticTokensDeltaParams {
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
            text_document: TextDocumentIdentifier { uri: uri.clone() },
            previous_result_id: "none".to_string(),
        })
        .await
        .unwrap()
        .expect("semantic tokens returned");

    let first_id = match first {
        SemanticTokensFullDeltaResult::Tokens(tokens) => {
            tokens.result_id.expect("result_id assigned")
        }
        other => panic!("expected full Tokens on initial request, got {other:?}"),
    };
    assert!(
        backend.has_cached_semantic_tokens(&uri),
        "semantic_token_cache should contain the open URI"
    );

    // Close the document -> cache entry must be evicted
    backend
        .did_close(DidCloseTextDocumentParams {
            text_document: TextDocumentIdentifier { uri: uri.clone() },
        })
        .await;

    assert!(
        !backend.has_cached_semantic_tokens(&uri),
        "did_close must evict the closed URI from semantic_token_cache"
    );

    // Reopen and request delta with the stale result_id -> must fall back to full Tokens
    backend
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem {
                uri: uri.clone(),
                language_id: "verum".to_string(),
                version: 1,
                text,
            },
        })
        .await;

    let after_reopen = backend
        .semantic_tokens_full_delta(SemanticTokensDeltaParams {
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
            text_document: TextDocumentIdentifier { uri: uri.clone() },
            previous_result_id: first_id,
        })
        .await
        .unwrap()
        .expect("semantic tokens returned after reopen");

    assert!(
        matches!(after_reopen, SemanticTokensFullDeltaResult::Tokens(_)),
        "after eviction on did_close, stale previous_result_id must yield full Tokens, got: {after_reopen:?}"
    );
}

#[tokio::test]
async fn unchanged_read_only_queries_do_not_reread_disk_files() {
    let dir = tempfile::tempdir().unwrap();
    let dep_path = dir.path().join("helper.vr");
    let main_path = dir.path().join("main.vr");

    std::fs::write(&dep_path, "public fn answer() -> Int { 42 }\n").unwrap();
    let main_src = "mount helper.answer;\nfn run() -> Int { answer() }\n";
    std::fs::write(&main_path, main_src).unwrap();

    let root_uri = Url::from_directory_path(dir.path()).unwrap();
    let main_uri = Url::from_file_path(&main_path).unwrap();

    let (service, _socket) = LspService::new(Backend::new);
    let backend = service.inner();

    backend
        .initialize(InitializeParams {
            root_uri: Some(root_uri),
            ..Default::default()
        })
        .await
        .unwrap();

    backend
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem {
                uri: main_uri.clone(),
                language_id: "verum".to_string(),
                version: 1,
                text: main_src.to_string(),
            },
        })
        .await;

    let reads_after_open = backend.project_disk_read_count();
    assert!(
        reads_after_open >= 1,
        "initial open should have read closed dependency helper.vr from disk"
    );

    // Repeated read-only queries (hover, completion, goto_definition) must NOT re-read unchanged disk files
    let pos = Position::new(1, 20);
    let hover = backend
        .hover(HoverParams {
            text_document_position_params: TextDocumentPositionParams {
                text_document: TextDocumentIdentifier {
                    uri: main_uri.clone(),
                },
                position: pos,
            },
            work_done_progress_params: Default::default(),
        })
        .await
        .unwrap();
    assert!(hover.is_some(), "hover should resolve imported `answer`");

    let _ = backend
        .completion(CompletionParams {
            text_document_position: TextDocumentPositionParams {
                text_document: TextDocumentIdentifier {
                    uri: main_uri.clone(),
                },
                position: pos,
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
            context: None,
        })
        .await
        .unwrap();

    let def = backend
        .goto_definition(GotoDefinitionParams {
            text_document_position_params: TextDocumentPositionParams {
                text_document: TextDocumentIdentifier {
                    uri: main_uri.clone(),
                },
                position: pos,
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        })
        .await
        .unwrap();
    assert!(def.is_some(), "goto_definition should resolve imported `answer`");

    assert_eq!(
        backend.project_disk_read_count(),
        reads_after_open,
        "unchanged read-only queries (hover, completion, goto_definition) must not redundantly re-read disk files"
    );

    // Modifying helper.vr on disk (or watched-file notification) must invalidate cache and re-read
    std::fs::write(&dep_path, "public fn answer() -> Bool { true }\n").unwrap();
    let _ = backend
        .hover(HoverParams {
            text_document_position_params: TextDocumentPositionParams {
                text_document: TextDocumentIdentifier {
                    uri: main_uri.clone(),
                },
                position: pos,
            },
            work_done_progress_params: Default::default(),
        })
        .await
        .unwrap();

    assert!(
        backend.project_disk_read_count() > reads_after_open,
        "modifying helper.vr on disk must trigger a fresh read"
    );
}

#[tokio::test]
async fn unrelated_watched_file_changes_do_not_invalidate_cache_or_rescan() {
    let dir = tempfile::tempdir().unwrap();
    let dep_path = dir.path().join("helper.vr");
    let main_path = dir.path().join("main.vr");

    std::fs::write(&dep_path, "public fn answer() -> Int { 42 }\n").unwrap();
    let main_src = "mount helper.answer;\nfn run() -> Int { answer() }\n";
    std::fs::write(&main_path, main_src).unwrap();

    let root_uri = Url::from_directory_path(dir.path()).unwrap();
    let main_uri = Url::from_file_path(&main_path).unwrap();

    let (service, _socket) = LspService::new(Backend::new);
    let backend = service.inner();
    backend
        .initialize(InitializeParams {
            root_uri: Some(root_uri),
            ..Default::default()
        })
        .await
        .unwrap();
    backend
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem {
                uri: main_uri.clone(),
                language_id: "verum".to_string(),
                version: 1,
                text: main_src.to_string(),
            },
        })
        .await;

    let reads_before = backend.project_disk_read_count();
    let refreshes_before = backend.project_refresh_count();

    // Send 50 watched-file events for non-Verum / ignored paths (.git, target, README, .rs)
    let ignored_paths = [
        dir.path().join(".git/index"),
        dir.path().join("target/debug/deps/foo.d"),
        dir.path().join("README.md"),
        dir.path().join("notes.rs"),
        dir.path().join(".taskpool/open/T0001.md"),
    ];
    for _ in 0..10 {
        let changes: Vec<FileEvent> = ignored_paths
            .iter()
            .map(|p| FileEvent {
                uri: Url::from_file_path(p).unwrap(),
                typ: FileChangeType::CHANGED,
            })
            .collect();
        backend
            .did_change_watched_files(DidChangeWatchedFilesParams { changes })
            .await;
    }

    assert_eq!(
        backend.project_disk_read_count(),
        reads_before,
        "unrelated watched-file churn must cause 0 disk reads"
    );
    assert_eq!(
        backend.project_refresh_count(),
        refreshes_before,
        "unrelated watched-file churn must cause 0 project refreshes"
    );

    // Negative control: modifying a real `.vr` dependency and notifying via
    // `did_change_watched_files` MUST invalidate ONLY that path and refresh.
    let sibling_path = dir.path().join("sibling.vr");
    std::fs::write(&sibling_path, "public fn other() -> Int { 7 }\n").unwrap();
    backend
        .did_change_watched_files(DidChangeWatchedFilesParams {
            changes: vec![FileEvent {
                uri: Url::from_file_path(&sibling_path).unwrap(),
                typ: FileChangeType::CREATED,
            }],
        })
        .await;
    let reads_after_sibling = backend.project_disk_read_count();
    assert!(reads_after_sibling > reads_before);

    std::fs::write(&dep_path, "public fn answer() -> Int { 99 }\n").unwrap();
    backend
        .did_change_watched_files(DidChangeWatchedFilesParams {
            changes: vec![FileEvent {
                uri: Url::from_file_path(&dep_path).unwrap(),
                typ: FileChangeType::CHANGED,
            }],
        })
        .await;
    assert_eq!(
        backend.project_disk_read_count(),
        reads_after_sibling + 1,
        "watched `.vr` edit must invalidate only the changed file, not re-read untouched siblings"
    );
}

#[tokio::test]
async fn open_close_churn_does_not_leak_pending_notifications_or_caches() {
    let (service, _socket) = LspService::new(Backend::new);
    let backend = service.inner();

    for i in 0..100 {
        let uri = Url::parse(&format!("file:///tmp/verum_lsp_churn_{i}.vr")).unwrap();
        backend
            .did_open(DidOpenTextDocumentParams {
                text_document: TextDocumentItem {
                    uri: uri.clone(),
                    language_id: "verum".to_string(),
                    version: 1,
                    text: format!("fn f_{i}() -> Int {{ {i} }}\n"),
                },
            })
            .await;
        backend
            .did_close(DidCloseTextDocumentParams {
                text_document: TextDocumentIdentifier { uri: uri.clone() },
            })
            .await;
        assert!(!backend.has_cached_semantic_tokens(&uri));
    }

    assert_eq!(backend.open_document_count(), 0);
    assert_eq!(
        backend.pending_text_document_count(),
        0,
        "closing documents must retire pending notifications"
    );
}

#[tokio::test]
async fn oversized_workspace_does_not_thrash_disk_on_subsequent_queries() {
    let dir = tempfile::tempdir().unwrap();
    for i in 0..8 {
        std::fs::write(
            dir.path().join(format!("m_{i}.vr")),
            format!("public fn v_{i}() -> Int {{ {i} }}\n"),
        )
        .unwrap();
    }
    let main_path = dir.path().join("m_0.vr");
    let root_uri = Url::from_directory_path(dir.path()).unwrap();
    let main_uri = Url::from_file_path(&main_path).unwrap();

    let (service, _socket) = LspService::new(Backend::new);
    let backend = service.inner();
    backend.set_project_source_limit(4);

    backend
        .initialize(InitializeParams {
            root_uri: Some(root_uri),
            ..Default::default()
        })
        .await
        .unwrap();

    backend
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem {
                uri: main_uri.clone(),
                language_id: "verum".to_string(),
                version: 1,
                text: "public fn v_0() -> Int { 0 }\n".to_string(),
            },
        })
        .await;

    let reads_after_limit = backend.project_disk_read_count();
    let refreshes_after_limit = backend.project_refresh_count();

    // Subsequent hover, completion, and unrelated watched-file events MUST NOT
    // re-walk the oversized workspace.
    for _ in 0..10 {
        let _ = backend
            .hover(HoverParams {
                text_document_position_params: TextDocumentPositionParams {
                    text_document: TextDocumentIdentifier {
                        uri: main_uri.clone(),
                    },
                    position: Position::new(0, 12),
                },
                work_done_progress_params: Default::default(),
            })
            .await;
        let _ = backend
            .completion(CompletionParams {
                text_document_position: TextDocumentPositionParams {
                    text_document: TextDocumentIdentifier {
                        uri: main_uri.clone(),
                    },
                    position: Position::new(0, 12),
                },
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
                context: None,
            })
            .await;
    }

    assert_eq!(
        backend.project_disk_read_count(),
        reads_after_limit,
        "oversized workspace must stay sticky and not thrash disk reads on queries"
    );
    assert_eq!(
        backend.project_refresh_count(),
        refreshes_after_limit,
        "oversized workspace must stay sticky and not repeat full refreshes"
    );
}
