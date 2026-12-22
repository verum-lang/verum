//! Exercise the same full → incremental → full sequence as an editor.
use std::{sync::mpsc, time::Duration};
use tower_lsp::{LanguageServer, LspService, lsp_types::*};
use verum_ast::FileId;
use verum_lsp::{Backend, SemanticTokenProvider};

const ORIGINAL: &str = "fn run(x: Int) {\n  print(x);\n}";
const EDITED: &str = "fn run(x: Int) {\n  /* 😀 */ print(x + 7);\n}";
const PROOF: &str = "@verify(certified)\npublic theorem bound(n: Int):\n    n >= 0 -> good(n)\n{ proof { have h: good(1) by smt; smt } }\nfn good(n: Int) -> Bool { n >= 0 }";

fn uri() -> Url {
    Url::parse("file:///verum-semantic-token-test.vr").unwrap()
}

async fn open(server: &Backend, src: &str) {
    server
        .did_open(DidOpenTextDocumentParams {
            text_document: TextDocumentItem::new(uri(), "verum".into(), 1, src.into()),
        })
        .await;
}

async fn change(server: &Backend, version: i32, src: &str) {
    server
        .did_change(DidChangeTextDocumentParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: uri(),
                version,
            },
            content_changes: vec![TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text: src.into(),
            }],
        })
        .await;
}

async fn close(server: &Backend) {
    server
        .did_close(DidCloseTextDocumentParams {
            text_document: TextDocumentIdentifier::new(uri()),
        })
        .await;
}

fn full_request() -> SemanticTokensParams {
    SemanticTokensParams {
        text_document: TextDocumentIdentifier::new(uri()),
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    }
}

async fn full(server: &Backend) -> SemanticTokens {
    let Some(SemanticTokensResult::Tokens(tokens)) =
        server.semantic_tokens_full(full_request()).await.unwrap()
    else {
        panic!("expected a full response, including for an empty file");
    };
    assert!(tokens.result_id.is_some());
    tokens
}

async fn delta(server: &Backend, id: &str) -> SemanticTokensFullDeltaResult {
    server
        .semantic_tokens_full_delta(SemanticTokensDeltaParams {
            text_document: TextDocumentIdentifier::new(uri()),
            previous_result_id: id.into(),
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        })
        .await
        .unwrap()
        .unwrap()
}

fn standalone(source: &str) -> SemanticTokens {
    let SemanticTokensResult::Tokens(tokens) =
        SemanticTokenProvider::new().compute(source, FileId::new(0))
    else {
        unreachable!()
    };
    tokens
}

// A Tokio timer can't interrupt a blocking lock acquisition on the same
// worker. The external deadline must also catch a synchronous deadlock.
fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap()
}

fn with_deadline(f: impl std::future::Future<Output = ()> + Send + 'static) {
    let (tx, rx) = mpsc::channel();
    let worker = std::thread::spawn(move || {
        runtime().block_on(f);
        let _ = tx.send(());
    });
    assert!(
        !matches!(
            rx.recv_timeout(Duration::from_secs(15)),
            Err(mpsc::RecvTimeoutError::Timeout)
        ),
        "semantic token request did not complete"
    );
    worker.join().unwrap();
}

#[test]
fn overlapping_reads_edits_and_close_never_resurrect_a_snapshot() {
    with_deadline(async {
        let (service, _socket) = LspService::new(Backend::new);
        let server = service.inner();
        for _ in 0..4 {
            open(server, ORIGINAL).await;
            full(server).await;
            let start = std::sync::Barrier::new(3);
            std::thread::scope(|scope| {
                for _ in 0..2 {
                    scope.spawn(|| {
                        let reader = runtime();
                        start.wait();
                        for _ in 0..8 {
                            match reader.block_on(server.semantic_tokens_full(full_request())) {
                                Ok(Some(SemanticTokensResult::Tokens(t))) => {
                                    assert!(
                                        t.data == standalone(ORIGINAL).data
                                            || t.data == standalone(EDITED).data
                                    );
                                }
                                Ok(None) => {}
                                Err(e) => assert_eq!(
                                    e.code,
                                    tower_lsp::jsonrpc::ErrorCode::ContentModified
                                ),
                                _ => panic!("unexpected partial result"),
                            }
                        }
                    });
                }
                // Run writes on another thread so the reader and writer
                // can overlap even when a handler never yields.
                scope.spawn(|| {
                    let writer = runtime();
                    start.wait();
                    writer.block_on(async {
                        change(server, 2, EDITED).await;
                        assert_eq!(full(server).await.data, standalone(EDITED).data);
                        close(server).await;
                    });
                });
            });
            assert!(!server.has_cached_semantic_tokens(&uri()));
            assert_eq!(server.pending_text_document_count(), 0);
        }
    });
}

#[test]
fn matching_result_id_cannot_reenter_the_cache_lock() {
    with_deadline(async {
        let (service, _socket) = LspService::new(Backend::new);
        let server = service.inner();
        open(server, ORIGINAL).await;
        let SemanticTokensFullDeltaResult::Tokens(initial) = delta(server, "unknown").await else {
            panic!("an unknown ID needs a full snapshot");
        };
        let id = initial.result_id.unwrap();
        let SemanticTokensFullDeltaResult::TokensDelta(unchanged) = delta(server, &id).await else {
            panic!("the same revision needs an empty delta");
        };
        assert!(unchanged.edits.is_empty());
        assert_eq!(unchanged.result_id.as_deref(), Some(id.as_str()));
    });
}

#[test]
fn full_and_delta_reconstruct_wire_integers_across_edits_and_clear() {
    with_deadline(async {
        let (service, _socket) = LspService::new(Backend::new);
        let server = service.inner();
        open(server, ORIGINAL).await;
        let first = full(server).await;
        assert_eq!(first.data, standalone(ORIGINAL).data);
        let mut wire = serde_json::to_value(&first).unwrap()["data"]
            .as_array()
            .unwrap()
            .clone();
        let mut id = first.result_id.unwrap();
        for (version, source) in [
            (2, EDITED),
            (3, ORIGINAL),
            (4, ""),
            (5, EDITED),
            (6, PROOF),
            (7, "@verify(certified)\npublic theorem bound("),
            (8, PROOF),
            (9, ORIGINAL),
        ] {
            change(server, version, source).await;
            // An intervening viewport request must not replace the client's base.
            let request = SemanticTokensRangeParams {
                range: Range::new(Position::new(1, 2), Position::new(1, 13)),
                text_document: TextDocumentIdentifier::new(uri()),
                work_done_progress_params: Default::default(),
                partial_result_params: Default::default(),
            };
            let viewport = server.semantic_tokens_range(request.clone()).await.unwrap();
            let SemanticTokensFullDeltaResult::TokensDelta(reply) = delta(server, &id).await else {
                panic!("full response did not seed a usable delta");
            };
            let response = serde_json::to_value(&reply).unwrap();
            let edits = response["edits"].as_array().unwrap();
            assert!(!edits.is_empty());
            for edit in edits.iter().rev() {
                let start = edit["start"].as_u64().unwrap() as usize;
                let delete = edit["deleteCount"].as_u64().unwrap() as usize;
                assert_eq!((start % 5, delete % 5), (0, 0));
                let data = edit["data"].as_array().into_iter().flatten().cloned();
                wire.splice(start..start + delete, data);
            }
            let expected = serde_json::to_value(standalone(source)).unwrap();
            assert_eq!(&wire, expected["data"].as_array().unwrap());
            let prior = id;
            id = reply.result_id.unwrap();
            assert_ne!(prior, id);
            assert_eq!(
                server.semantic_tokens_range(request).await.unwrap(),
                viewport
            );
            assert!(
                matches!(delta(server, &prior).await, SemanticTokensFullDeltaResult::Tokens(t)
            if t.result_id.as_deref() == Some(&id) && t.data == standalone(source).data)
            );
        }
    });
}

#[test]
fn same_uri_and_version_after_reopen_are_a_new_incarnation() {
    with_deadline(async {
        let (service, _socket) = LspService::new(Backend::new);
        let server = service.inner();
        open(server, ORIGINAL).await;
        let first_id = full(server).await.result_id.unwrap();
        assert!(server.has_cached_semantic_tokens(&uri()));
        close(server).await;
        assert!(
            server
                .semantic_tokens_full(full_request())
                .await
                .unwrap()
                .is_none()
        );
        assert!(!server.has_cached_semantic_tokens(&uri()));
        open(server, EDITED).await;
        let SemanticTokensFullDeltaResult::Tokens(reopened) = delta(server, &first_id).await else {
            panic!("closed revision reused")
        };
        assert_ne!(reopened.result_id.as_deref(), Some(first_id.as_str()));
        assert_eq!(reopened.data, standalone(EDITED).data);
        close(server).await;
        assert_eq!(server.pending_text_document_count(), 0);
    });
}
