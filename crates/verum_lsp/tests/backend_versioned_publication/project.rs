use super::*;
use crate::project::SnapshotParams;
use serde_json::{Value, json};

struct Project {
    root: tempfile::TempDir,
    service: tower_lsp::LspService<Backend>,
    _socket: tower_lsp::ClientSocket,
}
impl Project {
    fn new() -> Self {
        Self::with_library(None)
    }
    fn with_library(
        library: Option<std::sync::Arc<crate::library_metadata::LibraryMetadata>>,
    ) -> Self {
        let root = tempfile::tempdir().unwrap();
        let (service, socket) = crate::service::service_with_library(library);
        service
            .inner()
            .project
            .lock()
            .configure(root.path().to_path_buf(), None);
        service
            .inner()
            .config
            .apply_json(&json!({"lintEnabled":false}));
        Self {
            root,
            service,
            _socket: socket,
        }
    }
    fn file(&self, name: &str, source: &str) -> Url {
        let path = self.root.path().join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, source).unwrap();
        Url::from_file_path(path).unwrap()
    }
    fn open(&self, name: &str, source: &str) -> Url {
        let uri = self.file(name, source);
        self.service
            .inner()
            .documents
            .open(uri.clone(), source.into(), 1);
        uri
    }
    async fn snapshot(&self, uri: &Url) -> Value {
        self.service
            .inner()
            .handle_document_snapshot(SnapshotParams {
                text_document: TextDocumentIdentifier { uri: uri.clone() },
                version: 1,
            })
            .await
            .unwrap()
    }
}
fn errors(snapshot: &Value) -> Vec<&Value> {
    snapshot["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|d| d["severity"] == 1)
        .collect()
}
const DEP: &str = "public type Token is { public id: Int }; public fn answer() -> Int { 42 }";
const MAIN: &str =
    "mount dependency.{Token, answer};\nfn read(value: Token) -> Int { value.id + answer() }";

async fn wait_for_check(server: &Backend) {
    let mut wave = server.checks.diagnostic_generation.subscribe();
    tokio::time::timeout(std::time::Duration::from_secs(5), async {
        while wave.borrow_and_update().is_some() {
            wave.changed().await.unwrap();
        }
    }).await.expect("edit check never completed");
}

#[tokio::test(start_paused = true)]
async fn watching_files_yields_before_reading_busy_project_state() {
    let project = Project::new();
    let server = project.service.inner();
    let guard = server.project_gate.lock().await;
    let mut event = server.did_change_watched_files(DidChangeWatchedFilesParams {
        changes: vec![],
    });
    assert!(poll_once(event.as_mut()).is_pending());
    drop(guard);
    event.await;
    assert_eq!(server.project_refresh_count(), 0);
}

#[tokio::test(start_paused = true)]
async fn shutdown_releases_workers_with_an_edit_still_pending() {
    let project = Project::new();
    let server = project.service.inner();
    let uri = project.open("main.vr", "");
    server.did_change(DidChangeTextDocumentParams {
        text_document: VersionedTextDocumentIdentifier { uri, version: 2 },
        content_changes: vec![TextDocumentContentChangeEvent {
            range: None, range_length: None, text: "fn next() {}".to_owned(),
        }],
    }).await;
    assert!(server.checks.diagnostic_generation.borrow().is_some());
    let session = std::sync::Arc::downgrade(&server.checks);
    server.shutdown().await.unwrap();
    assert!(server.workers.lock().is_none());
    drop(project);
    tokio::task::yield_now().await;
    assert!(session.upgrade().is_none());
}

#[tokio::test(start_paused = true)]
async fn typing_exposes_current_tokens_before_one_project_check_of_the_last_revision() {
    let project = Project::new();
    let uri = project.open("main.vr", "fn first() -> Int { 1 }");
    let server = project.service.inner();
    let change = |version, text: &str| {
        server.did_change(DidChangeTextDocumentParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: uri.clone(),
                version,
            },
            content_changes: vec![TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text: text.to_owned(),
            }],
        })
    };
    let before = server.project_refresh_count();
    change(2, "fn second() -> Int { 2 }").await;
    change(3, "fn newest_name() -> MissingType { 3 }").await;
    let Some(SemanticTokensResult::Tokens(tokens)) = server
        .semantic_tokens_full(token_request(&uri))
        .await
        .unwrap()
    else {
        panic!("missing tokens while project diagnostics are queued")
    };
    assert_eq!(server.project_refresh_count(), before);
    assert_eq!(tokens.data[1].length, "newest_name".len() as u32);
    wait_for_check(server).await;
    assert_eq!(server.project_refresh_count(), before + 1);
    let snapshot = server.documents.diagnostic_snapshot(&uri).unwrap();
    assert_eq!(snapshot.version, 3);
    assert!(!snapshot.diagnostics.is_empty());
}

#[tokio::test(start_paused = true)]
async fn navigation_promotes_one_shared_edit_check_before_or_during_sleep() {
    for worker_asleep in [false, true] {
        let project = Project::new();
        let server = project.service.inner();
        let dependency = project.file("dependency.vr", DEP);
        let main = project.open("main.vr", "");
        server
            .did_change(DidChangeTextDocumentParams {
                text_document: VersionedTextDocumentIdentifier::new(main.clone(), 2),
                content_changes: vec![TextDocumentContentChangeEvent {
                    range: None,
                    range_length: None,
                    text: MAIN.to_owned(),
                }],
            })
            .await;
        let params = json!({"textDocument":{"uri":main},"position":{"line":1,"character":44}});
        let mut hover = server.hover(serde_json::from_value(params.clone()).unwrap());
        assert!(poll_once(hover.as_mut()).is_pending());
        if worker_asleep {
            tokio::task::yield_now().await;
            tokio::time::advance(std::time::Duration::from_millis(100)).await;
            tokio::task::yield_now().await;
        }
        let now = tokio::time::Instant::now();
        assert!(matches!(
            *server.checks.diagnostic_generation.borrow(),
            Some(checks::EditWindow::Waiting { due, .. }) if due > now
        ));
        let request = || server.goto_definition(serde_json::from_value(params.clone()).unwrap());
        let mut cancelled = request();
        assert!(poll_once(cancelled.as_mut()).is_pending());
        let mut wave = server.checks.diagnostic_generation.subscribe();
        let mut current = request();
        assert!(poll_once(current.as_mut()).is_pending());
        assert!(!wave.has_changed().unwrap(), "promoted the same edit twice");
        drop(cancelled);
        wait_for_check(server).await;
        assert_eq!(
            tokio::time::Instant::now(),
            now,
            "waited out the typing timer"
        );
        let target = current.await.unwrap().unwrap();
        assert_eq!(
            serde_json::to_value(target).unwrap()["uri"],
            dependency.as_str()
        );
        assert!(hover.await.unwrap().is_some());
        assert!(wave.borrow_and_update().is_none());
        tokio::time::advance(std::time::Duration::from_secs(1)).await;
        tokio::task::yield_now().await;
        assert_eq!(server.project_refresh_count(), 1);
    }
}

#[tokio::test(start_paused = true)]
async fn superseding_an_urgent_edit_retires_the_reader_and_restores_the_typing_window() {
    let project = Project::new();
    let server = project.service.inner();
    let uri = project.open("main.vr", "");
    let change = |version| {
        server.did_change(DidChangeTextDocumentParams {
            text_document: VersionedTextDocumentIdentifier::new(uri.clone(), version),
            content_changes: vec![TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text: MAIN.to_owned(),
            }],
        })
    };
    change(2).await;
    let mut stale = server.goto_definition(
        serde_json::from_value(
            json!({"textDocument":{"uri":uri},"position":{"line":1,"character":44}}),
        )
        .unwrap(),
    );
    assert!(poll_once(stale.as_mut()).is_pending());
    let now = tokio::time::Instant::now();
    assert!(matches!(
        *server.checks.diagnostic_generation.borrow(),
        Some(checks::EditWindow::Waiting { due, .. }) if due <= now
    ));
    change(3).await;
    assert_eq!(
        stale.await.unwrap_err().code,
        tower_lsp::jsonrpc::Error::content_modified().code
    );
    assert!(matches!(
        *server.checks.diagnostic_generation.borrow(),
        Some(checks::EditWindow::Waiting { due, .. }) if due > now
    ));
    wait_for_check(server).await;
    assert_eq!(server.project_refresh_count(), 1);
    assert_eq!(
        server.documents.diagnostic_snapshot(&uri).unwrap().version,
        3
    );
}

#[tokio::test(start_paused = true)]
async fn typing_at_the_deadline_checks_even_if_the_timer_has_not_been_polled() {
    let project = Project::new();
    let uri = project.open("main.vr", "");
    let server = project.service.inner();
    let change = |version| {
        server.did_change(DidChangeTextDocumentParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: uri.clone(),
                version,
            },
            content_changes: vec![TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text: format!("fn test() -> Int {{ {version} }}"),
            }],
        })
    };
    change(2).await;
    tokio::time::advance(std::time::Duration::from_secs(1)).await;
    let start = tokio::time::Instant::now();
    change(3).await;
    wait_for_check(server).await;
    assert_eq!(tokio::time::Instant::now(), start);
    assert_eq!(server.project_refresh_count(), 1);
    assert_eq!(
        server.documents.diagnostic_snapshot(&uri).unwrap().version,
        3
    );
}

#[tokio::test]
async fn cancelled_worker_releases_project_before_the_join_is_polled() {
    let (service, _socket) = tower_lsp::LspService::new(Backend::new);
    let server = service.inner();
    let uri = Url::parse("file:///waiting.vr").unwrap();
    let gate = server.project_gate.clone().lock_owned().await;
    let mut check = std::pin::pin!(server.checks.check_latest(gate));
    let writer = {
        let _state = server.project.lock();
        assert!(poll_once(check.as_mut()).is_pending());
        assert!(server.checks.interactive_check.lock().is_some());
        server.queue_text_write(&uri)
    };
    // The background future stays parked while the new editor write runs.
    let guard = tokio::time::timeout(
        std::time::Duration::from_secs(5),
        server.project_gate.lock(),
    )
    .await
    .expect("cancelled job retained the gate in its JoinHandle");
    drop(writer);
    drop(guard);
    check.await;
}

#[tokio::test]
async fn completed_worker_holds_no_gate_or_claim_to_a_newer_generation() {
    let (service, _socket) = tower_lsp::LspService::new(Backend::new);
    let server = service.inner();
    let uri = Url::parse("file:///finished.vr").unwrap();
    let gate = server.project_gate.clone().lock_owned().await;
    let mut check = std::pin::pin!(server.checks.check_latest(gate));
    assert!(poll_once(check.as_mut()).is_pending());
    // No cancellation yet. Wait until the blocking worker itself has
    // released the gate, keeping the result future parked throughout.
    let next = tokio::time::timeout(
        std::time::Duration::from_secs(5),
        server.project_gate.clone().lock_owned(),
    )
    .await
    .expect("successful result retained the gate in its JoinHandle");
    let writer = server.queue_text_write(&uri);
    drop(writer);
    server.checks.schedule_edit(next);
    let generation = server.checks.diagnostic_generation.subscribe();
    check.await;
    assert!(
        !generation.has_changed().unwrap(),
        "old result displaced the new edit"
    );
}

#[test]
fn cancelling_a_queued_worker_releases_the_gate_before_a_thread_is_available() {
    tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .max_blocking_threads(1)
        .build()
        .unwrap()
        .block_on(async {
            let (service, _socket) = tower_lsp::LspService::new(Backend::new);
            let server = service.inner();
            let uri = Url::parse("file:///queued.vr").unwrap();
            let (release, resume) = std::sync::mpsc::channel();
            let (started, ready) = tokio::sync::oneshot::channel();
            let busy = tokio::task::spawn_blocking(move || {
                started.send(()).unwrap();
                let _ = resume.recv();
            });
            ready.await.unwrap();
            let gate = server.project_gate.clone().lock_owned().await;
            let mut check = std::pin::pin!(server.checks.check_latest(gate));
            assert!(poll_once(check.as_mut()).is_pending());
            let writer = server.queue_text_write(&uri);
            let next = server
                .project_gate
                .try_lock()
                .expect("queued job retained gate");
            drop(writer);
            drop(next);
            release.send(()).unwrap();
            busy.await.unwrap();
            check.await;
            assert!(server.checks.diagnostic_generation.borrow().is_some());
        });
}

#[tokio::test(start_paused = true)]
async fn queued_writer_overtakes_a_check_waiting_for_the_project_gate() {
    for version in [3, 2] {
        let project = Project::new();
        let uri = project.open("main.vr", "");
        let server = project.service.inner();
        let change = |version, text: &str| {
            server.did_change(DidChangeTextDocumentParams {
                text_document: VersionedTextDocumentIdentifier {
                    uri: uri.clone(),
                    version,
                },
                content_changes: vec![TextDocumentContentChangeEvent {
                    range: None,
                    range_length: None,
                    text: text.to_owned(),
                }],
            })
        };
        change(2, "fn first() -> MissingType { 2 }").await;
        // Queue the due worker first, then an edit, while a project reader
        // owns the gate. No running control yet exists for the edit to cancel.
        let reader = server.project_gate.lock().await;
        tokio::task::yield_now().await;
        tokio::time::advance(std::time::Duration::from_millis(300)).await;
        tokio::task::yield_now().await;
        let mut edit = change(version, "fn corrected() -> Int { 3 }");
        assert!(poll_once(edit.as_mut()).is_pending());
        assert!(server.checks.interactive_check.lock().is_none());
        let mut request = server.semantic_tokens_full(token_request(&uri));
        assert!(poll_once(request.as_mut()).is_pending());
        drop(reader);
        edit.await;
        let Some(SemanticTokensResult::Tokens(tokens)) = request.await.unwrap() else {
            panic!("expected current tokens before project analysis");
        };
        let name = if version == 3 { "corrected" } else { "first" };
        assert_eq!(tokens.data[1].length, name.len() as u32);
        assert_eq!(
            server.project_refresh_count(),
            0,
            "checked the superseded revision"
        );
        wait_for_check(server).await;
        assert_eq!(server.project_refresh_count(), 1);
        let snapshot = server.documents.diagnostic_snapshot(&uri).unwrap();
        assert_eq!(snapshot.version, version);
        assert_eq!(snapshot.diagnostics.is_empty(), version == 3);
    }
}

#[tokio::test(start_paused = true)]
async fn typing_supersedes_inflight_checks_but_refused_edits_keep_the_last_verdict() {
    // Interrupt both an early quiet-period check and one that started at
    // the hard limit of the typing burst.
    for (version, delay) in [(2, 300), (3, 300), (2, 1_000), (3, 1_000)] {
        let project = Project::new();
        let uri = project.open("main.vr", "");
        let server = project.service.inner();
        let change = |version, text: &str| {
            server.did_change(DidChangeTextDocumentParams {
                text_document: VersionedTextDocumentIdentifier { uri: uri.clone(), version },
                content_changes: vec![TextDocumentContentChangeEvent {
                    range: None, range_length: None, text: text.to_owned(),
                }],
            })
        };
        change(2, "fn original() -> MissingType { 2 }").await;
        // Hold the worker before its first check, independently of CPU speed.
        let state = server.project.clone();
        let (locked, ready) = tokio::sync::oneshot::channel();
        let (release, resume) = std::sync::mpsc::channel();
        let blocker = tokio::task::spawn_blocking(move || {
            let _lock = state.lock();
            locked.send(()).unwrap();
            let _ = resume.recv();
        });
        ready.await.unwrap();
        tokio::time::advance(std::time::Duration::from_millis(delay)).await;
        tokio::task::yield_now().await;
        let running = server.checks.interactive_check.lock().clone().unwrap();
        // Wait for the running case, distinct from cancelling a queued job.
        while running.queued.lock().is_some() {
            tokio::task::yield_now().await;
        }
        let mut next = change(version, "fn corrected() -> Int { 3 }");
        assert!(poll_once(next.as_mut()).is_pending());
        assert!(running.control.is_cancelled());
        release.send(()).unwrap();
        blocker.await.unwrap();
        next.await;
        if version == 3 {
            let Some(checks::EditWindow::Waiting { due, limit }) =
                *server.checks.diagnostic_generation.borrow()
            else {
                panic!("an interrupting edit must get its own scheduling window");
            };
            assert!(due > tokio::time::Instant::now(), "reused an expired deadline");
            assert_eq!(limit - due, std::time::Duration::from_millis(750));
        }
        wait_for_check(server).await;
        let snapshot = server.documents.diagnostic_snapshot(&uri).unwrap();
        assert_eq!(snapshot.version, version);
        assert!(snapshot.analysis_revision.is_some());
        assert_eq!(snapshot.diagnostics.is_empty(), version == 3);
        assert!(server.checks.interactive_check.lock().is_none());
        assert!(server.checks.diagnostic_generation.borrow().is_none());
    }
}

#[tokio::test(start_paused = true)]
async fn typing_preserves_imported_signatures_and_links_and_retires_old_readers() {
    let project = Project::new();
    let dependency = project.file("dependency.vr", DEP);
    let uri = project.open("main.vr", "");
    let server = project.service.inner();
    let change = |version| {
        server.did_change(DidChangeTextDocumentParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: uri.clone(),
                version,
            },
            content_changes: vec![TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text: MAIN.to_owned(),
            }],
        })
    };
    let signature =
        || {
            let line = MAIN.lines().nth(1).unwrap();
            server.signature_help(serde_json::from_value(json!({
            "textDocument": {"uri":uri},
            "position":{"line":1, "character":line.find("answer(").unwrap() + "answer(".len()}
        })).unwrap())
        };
    change(2).await;
    let mut obsolete = signature();
    assert!(poll_once(obsolete.as_mut()).is_pending());
    change(3).await;
    assert_eq!(
        obsolete.await.unwrap_err().code,
        tower_lsp::jsonrpc::Error::content_modified().code
    );
    let mut current = signature();
    let mut links = server.document_link(DocumentLinkParams {
        text_document: TextDocumentIdentifier { uri: uri.clone() },
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    });
    assert!(poll_once(current.as_mut()).is_pending());
    assert!(poll_once(links.as_mut()).is_pending());
    wait_for_check(server).await;
    let help = current.await.unwrap().unwrap();
    assert!(help.signatures[0].label.contains("answer("), "{help:?}");
    let targets = links.await.unwrap().unwrap();
    assert!(
        targets
            .iter()
            .any(|l| l.target.as_ref() == Some(&dependency)),
        "{targets:?}"
    );
    assert_eq!(server.project_refresh_count(), 1);
}

#[tokio::test]
async fn private_field_diagnostic_links_to_the_selected_declaration_in_the_open_revision() {
    let project = Project::new();
    let initial = "public type Packet is { public secret: Int };";
    let dependency = project.open("provider.vr", initial);
    project.file("decoy.vr", "public type Packet is { secret: Bool };");
    let source = "mount provider.{Packet as Selected};\nfn read(p: Selected) -> Int { /* 🧭 */ p.secret }";
    let main = project.open("main.vr", source);
    assert!(errors(&project.snapshot(&main).await).is_empty());

    let edited = "public type Packet is {\n    /* 📦 */ secret: Int\n};";
    let backend = project.service.inner();
    backend.documents.try_update(&dependency, edited.into(), 2).unwrap();
    let pulled = backend.diagnostic(DocumentDiagnosticParams {
        text_document: TextDocumentIdentifier { uri: main },
        identifier: None, previous_result_id: None,
        work_done_progress_params: Default::default(), partial_result_params: Default::default(),
    }).await.unwrap();
    let report = serde_json::to_value(pulled).unwrap();
    let diagnostic = report["items"].as_array().unwrap().iter()
        .find(|item| item["code"] == "E202").unwrap_or_else(|| panic!("{report:#}"));
    let field_range = |source: &str| {
        let line = source.lines().nth(1).unwrap();
        let start = line.split_once("secret").unwrap().0.encode_utf16().count();
        json!({"start":{"line":1,"character":start}, "end":{"line":1,"character":start + 6}})
    };
    assert_eq!(diagnostic["range"], field_range(source));
    let related = diagnostic["relatedInformation"].as_array().unwrap();
    assert_eq!(related.len(), 1);
    assert_eq!(related[0]["location"], json!({"uri":dependency, "range":field_range(edited)}));
    assert_eq!(std::fs::read_to_string(dependency.to_file_path().unwrap()).unwrap(), initial);
}

#[tokio::test]
async fn contextual_sum_policy_follows_the_current_unsaved_mount() {
    let project = Project::new();
    project.file("public_payload.vr", "public type Envelope<T> is Empty | Ready(T);");
    project.file("private_payload.vr", "public type Envelope<T> is Empty | Ready { payload:T };");
    let source = "mount public_payload.Envelope; fn forward<T>(value:T)->T {value}
        fn make()->Envelope<Int> {forward(Envelope.Ready(73))}";
    let main = project.open("main.vr", source);
    let initial = project.snapshot(&main).await;
    assert!(errors(&initial).is_empty(), "{initial:#}");
    for (version, text, allowed) in [
        (2, source.replace("public_payload", "private_payload"), false),
        (3, source.to_owned(), true),
        (4, source.replace("mount public_payload.Envelope;", ""), false),
    ] {
        project.service.inner().documents.try_update(&main, text, version).unwrap();
        let snapshot = project.service.inner().handle_document_snapshot(SnapshotParams {
            text_document: TextDocumentIdentifier { uri: main.clone() }, version,
        }).await.unwrap();
        let found = errors(&snapshot);
        assert_eq!(found.is_empty(), allowed, "version {version}: {snapshot:#}");
        if version == 2 {
            assert!(found.iter().any(|error| error["code"] == "E202"), "{snapshot:#}");
        }
    }
    assert_eq!(std::fs::read_to_string(main.to_file_path().unwrap()).unwrap(), source);
}

#[tokio::test]
async fn dependency_diagnostics_keep_their_own_file_and_unicode_range() {
    let project = Project::new();
    let dependency_source = "// distinct dependency revision\npublic type Broken is { public value: /* Ω🙂 */ MissingType };";
    let dependency = project.file("dependency.vr", dependency_source);
    let source = "mount dependency.Broken;\n// This comment must never receive a foreign type error.\nfn main(value: Broken) -> Int { value.value }";
    let main = project.open("main.vr", source);
    let snapshot = project.snapshot(&main).await;
    assert!(errors(&snapshot).iter().all(|d| !d["message"].as_str().unwrap().contains("MissingType")), "{snapshot:#}");
    let foreign = snapshot["dependency_diagnostics"].as_array().unwrap();
    let error = foreign.iter().find(|d| d["diagnostic"]["message"].as_str().unwrap().contains("MissingType"))
        .unwrap_or_else(|| panic!("dependency failure must remain visible: {snapshot:#}"));
    assert_eq!(error["uri"], dependency.as_str());
    let line = dependency_source.lines().nth(1).unwrap();
    let start = line[..line.find("MissingType").unwrap()].encode_utf16().count();
    assert_eq!(error["diagnostic"]["range"], json!({
        "start":{"line":1,"character":start}, "end":{"line":1,"character":start+11},
    }));
    use sha2::{Digest, Sha256};
    assert_eq!(error["source_hash"], hex::encode(Sha256::digest(dependency_source.as_bytes())));
    let pulled = project.service.inner().diagnostic(DocumentDiagnosticParams {
        text_document: TextDocumentIdentifier { uri: main.clone() },
        identifier: None, previous_result_id: None,
        work_done_progress_params: Default::default(), partial_result_params: Default::default(),
    }).await.unwrap();
    let pulled = serde_json::to_value(pulled).unwrap();
    assert!(pulled["items"].as_array().unwrap().iter().all(|d|
        !d["message"].as_str().unwrap().contains("MissingType")), "{pulled:#}");
    assert!(pulled["relatedDocuments"][dependency.as_str()]["items"].as_array().unwrap().iter().any(|d|
        d["message"].as_str().unwrap().contains("MissingType")), "{pulled:#}");
    std::fs::write(dependency.to_file_path().unwrap(), dependency_source.replace("MissingType", "Int")).unwrap();
    let repaired = project.snapshot(&main).await;
    assert!(repaired["dependency_diagnostics"].as_array().unwrap().is_empty(), "{repaired:#}");
    assert!(errors(&repaired).is_empty(), "{repaired:#}");
}

#[tokio::test]
async fn related_pull_report_preserves_an_open_dependency_body_errors() {
    let project = Project::new();
    let dependency = project.open("dependency.vr",
        "public type Broken is { public value: MissingType }; fn local() { unresolved_value; }");
    let main = project.open("main.vr",
        "mount dependency.Broken; fn read(value: Broken) -> Int { value.value }");
    let pulled = project.service.inner().diagnostic(DocumentDiagnosticParams {
        text_document: TextDocumentIdentifier { uri: main },
        identifier: None, previous_result_id: None,
        work_done_progress_params: Default::default(), partial_result_params: Default::default(),
    }).await.unwrap();
    let pulled = serde_json::to_value(pulled).unwrap();
    let items = pulled["relatedDocuments"][dependency.as_str()]["items"].as_array().unwrap();
    for name in ["MissingType", "unresolved_value"] {
        assert!(items.iter().any(|item| item["message"].as_str().unwrap().contains(name)), "{pulled:#}");
    }
}

#[tokio::test]
async fn local_diagnostics_cover_the_complete_identifier_after_unicode() {
    let project = Project::new();
    let source = "fn main() { /* Ω🙂 */ let result = missing_identifier; }";
    let main = project.open("main.vr", source);
    let snapshot = project.snapshot(&main).await;
    let error = errors(&snapshot).into_iter().find(|d| d["message"].as_str().unwrap().contains("missing_identifier")).unwrap();
    let start = source[..source.find("missing_identifier").unwrap()].encode_utf16().count();
    assert_eq!(error["range"], json!({
        "start":{"line":0,"character":start}, "end":{"line":0,"character":start+18},
    }));
    assert!(snapshot["dependency_diagnostics"].as_array().unwrap().is_empty());
}

#[tokio::test]
async fn architecture_projection_preserves_explicit_arguments_owner_and_evidence_revision() {
    let project = Project::new();
    let source = "// 😀 source identity\n@arch_module(\n    foundation: Foundation.ZfcTwoInacc,\n    stratum: MsfsStratum.LFnd,\n    lifecycle: Lifecycle.Definition\n)\nmodule example.main;\nfn main() -> Int { 42 }";
    let uri = project.open("main.vr", source);
    let snapshot = project.snapshot(&uri).await;
    assert_eq!(snapshot["parsed"], true, "{snapshot:#}");
    assert_eq!(snapshot["architecture"], json!([]), "item attributes must not move to the AST root");
    let module = snapshot["declarations"].as_array().unwrap().iter().find(|item| item["kind"] == "module").unwrap();
    let annotation = &module["architecture"][0];
    assert_eq!(annotation["state"], "declared");
    assert_eq!(annotation["canonical"]["foundation"], "ZfcTwoInacc");
    assert_eq!(annotation["canonical"]["stratum"], "LFnd");
    assert_eq!(annotation["canonical"]["lifecycle"], "Definition");
    assert_eq!(annotation["supplied"].as_array().unwrap().len(), 3);
    assert_eq!(annotation["supplied"][0]["name"], "foundation");
    assert_eq!(annotation["supplied"][0]["value"]["source"], "Foundation.ZfcTwoInacc");
    assert_eq!(annotation["supplied"][0]["value"]["range"]["start"], json!({"line":2,"character":16}));
    assert_eq!(annotation["attribute"]["range"]["start"], json!({"line":1,"character":0}));
    assert!(annotation["canonical"].get("at_tier").is_some());
    assert!(annotation["supplied"].as_array().unwrap().iter().all(|argument| argument["name"] != "at_tier"), "canonical defaults must not become explicit arguments");
    assert!(snapshot["declarations"].as_array().unwrap().iter().filter(|item| item["kind"] == "function").all(|item| item["architecture"] == json!([])));
    let params = crate::project::EvidenceParams {
        snapshot: SnapshotParams { text_document: TextDocumentIdentifier { uri: uri.clone() }, version: 1 },
        expected_source_hash: snapshot["source_hash"].as_str().unwrap().into(),
        expected_project_revision: snapshot["project_revision"].as_str().map(str::to_owned),
        declaration_id: Some(module["id"].as_str().unwrap().into()),
    };
    let evidence = project.service.inner().handle_document_evidence(params).await.unwrap();
    assert_eq!(evidence["declaration"]["architecture"], module["architecture"]);
    let changed = source.replace("Lifecycle.Definition", "Lifecycle.Theorem");
    project.service.inner().documents.try_update(&uri, changed, 2).unwrap();
    let next = project.service.inner().handle_document_snapshot(SnapshotParams {
        text_document: TextDocumentIdentifier { uri }, version: 2,
    }).await.unwrap();
    assert_ne!(next["source_hash"], snapshot["source_hash"]);
    let next_module = next["declarations"].as_array().unwrap().iter().find(|item| item["kind"] == "module").unwrap();
    assert_eq!(next_module["architecture"][0]["state"], "declared", "a lifecycle marker is not verification evidence");
    assert!(next_module["architecture"][0].get("verified").is_none());
}

#[tokio::test]
async fn architecture_projection_keeps_invalid_unrelated_and_unparsed_states_distinct() {
    let project = Project::new();
    let uri = project.open("invalid.vr", "@arch_module(stratum: MsfsStratum.DoesNotExist)\nmodule invalid;");
    let invalid = project.snapshot(&uri).await;
    assert_eq!(invalid["parsed"], true, "{invalid:#}");
    let annotation = &invalid["declarations"][0]["architecture"][0];
    assert_eq!(annotation["state"], "invalid");
    assert!(annotation["message"].as_str().unwrap().contains("DoesNotExist"));
    assert!(annotation.get("canonical").is_none());
    assert_eq!(annotation["supplied"][0]["value"]["source"], "MsfsStratum.DoesNotExist");
    let unrelated = project.open("unrelated.vr", "@deprecated(\"arch_module foundation: Foundation.ZfcTwoInacc\")\nfn ordinary() -> Int { 1 }");
    let unrelated = project.snapshot(&unrelated).await;
    assert_eq!(unrelated["parsed"], true, "{unrelated:#}");
    assert_eq!(unrelated["declarations"][0]["architecture"], json!([]));
    let broken = project.open("broken.vr", "@arch_module(stratum:");
    let broken = project.snapshot(&broken).await;
    assert_eq!(broken["parsed"], false);
    assert_eq!(broken["architecture"], Value::Null, "failed parsing is not an empty declaration set");
}

#[tokio::test]
async fn explicit_script_language_changes_project_semantics_without_changing_source() {
    let project = Project::new();
    let source = "public fn value() -> Int { 42 } let mut i = 0; while i < 3 { i = i + 1; }";
    let uri = project.open("entry.vr", source);
    let before = project.snapshot(&uri).await;
    assert_eq!(before["parsed"], false);
    project.service.inner().did_close(DidCloseTextDocumentParams {
        text_document: TextDocumentIdentifier { uri: uri.clone() },
    }).await;
    project.service.inner().did_open(DidOpenTextDocumentParams {
        text_document: TextDocumentItem {
            uri: uri.clone(), language_id: "verum-script".into(),
            version: 1, text: source.into(),
        },
    }).await;
    let script = project.snapshot(&uri).await;
    assert_eq!(script["parsed"], true, "{script:#}");
    assert!(errors(&script).is_empty(), "{script:#}");
    assert_ne!(before["project_revision"], script["project_revision"]);
    let consumer = project.open("consumer.vr", "mount entry.value; fn f() -> Int { value() }");
    let imported = project.snapshot(&consumer).await;
    assert!(!errors(&imported).is_empty(), "an entry's explicit script mode cannot authorize importing its unmarked statements: {imported:#}");
    project.service.inner().did_close(DidCloseTextDocumentParams {
        text_document: TextDocumentIdentifier { uri: consumer.clone() },
    }).await;
    std::fs::remove_file(consumer.to_file_path().unwrap()).unwrap();
    project.service.inner().did_close(DidCloseTextDocumentParams {
        text_document: TextDocumentIdentifier { uri: uri.clone() },
    }).await;
    project.service.inner().did_open(DidOpenTextDocumentParams {
        text_document: TextDocumentItem {
            uri: uri.clone(), language_id: "verum".into(),
            version: 1, text: source.into(),
        },
    }).await;
    let restored = project.snapshot(&uri).await;
    assert_eq!(restored["parsed"], false);
    assert_eq!(restored["project_revision"], before["project_revision"]);
}

#[tokio::test]
async fn project_mount_failure_carries_its_source_range_and_clears_after_repair() {
    let project = Project::new();
    let dependency = project.file("dependency.vr", DEP);
    let uri = project.open("main.vr", "mount dependency.missing;");
    let before = project.snapshot(&uri).await;
    let mount = &before["mounts"][0];
    assert_eq!(mount["resolution"]["state"], "unresolved", "{before:#}");
    assert!(mount["resolution"]["reason"].as_str().is_some_and(|s| !s.is_empty()));
    assert_eq!(mount["range"]["start"]["line"], 0);
    std::fs::write(dependency.to_file_path().unwrap(), "public fn missing() -> Int { 1 }").unwrap();
    let after = project.snapshot(&uri).await;
    assert_eq!(after["mounts"][0]["resolution"]["state"], "resolved", "{after:#}");
    assert_ne!(before["project_revision"], after["project_revision"]);
}

#[tokio::test]
async fn project_topology_resolves_consumers_in_closed_sources() {
    let project = Project::new();
    let dep = project.open("dependency.vr", DEP);
    let consumer = project.file("consumer.vr", MAIN);
    let broken = project.file("broken.vr", "@cfg(feature = \"disabled_in_test\") mount dependency.*;\nmount dependency.missing;");
    let _ = project.snapshot(&dep).await;
    let snapshot = project.service.inner().handle_project_snapshot(Value::Null).await.unwrap();
    let graph = &snapshot["import_topology"];
    assert_eq!(graph["scope"], "indexed-source-mounts");
    assert_eq!(graph["project_revision"], snapshot["project_revision"]);
    assert_eq!(graph["uninspected_sources"], json!([]));
    assert_eq!(graph["inspected_modules"], 3, "{snapshot:#}");
    assert_eq!(graph["unresolved_mounts"], 1);
    let failures = graph["failures"].as_array().unwrap();
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0]["location"]["uri"], broken.to_string());
    assert_eq!(failures[0]["location"]["range"]["start"]["line"], 1);
    assert_eq!(failures[0]["source"], "mount dependency.missing;");
    assert!(failures[0]["reason"].as_str().unwrap().contains("missing"));
    assert_eq!(graph["edges"].as_array().unwrap().len(), 1);
    let edge = &graph["edges"][0];
    assert_eq!(edge["location"]["uri"], consumer.to_string());
    assert_eq!(&edge["origin"], snapshot["sources"].as_array().unwrap().iter()
        .find(|source| source["uri"] == consumer.as_str()).unwrap());
    assert_eq!(edge["names"], json!(["Token", "answer"]));
    assert_eq!(snapshot["documents"].as_array().unwrap().len(), 1);
}

#[tokio::test]
async fn project_topology_preserves_unknown_sources_and_unsaved_origin_revisions() {
    let project = Project::new();
    project.file("dependency.vr", DEP);
    project.open("main.vr", MAIN);
    let invalid = "mount dependency.answer; fn incomplete(";
    let broken = project.file("broken.vr", invalid);
    let script = Url::from_file_path(project.root.path().join("entry.vr")).unwrap();
    let backend = project.service.inner();
    backend.documents.open_with_source_mode(
        script.clone(), "let mut i = 0; while i < 3 { i = i + 1; }".into(), 1,
        verum_common::source_mode::SourceMode::Script,
    );
    let before = backend.handle_project_snapshot(Value::Null).await.unwrap();
    let graph = &before["import_topology"];
    assert_eq!(graph["inspected_modules"], 2, "{before:#}");
    assert_eq!(graph["unresolved_mounts"], 0);
    assert_eq!(graph["edges"].as_array().unwrap().len(), 1,
        "a lexical mount in an unparsed source must not become a dependency");
    let gaps = graph["uninspected_sources"].as_array().unwrap();
    assert_eq!(gaps.len(), 2, "{before:#}");
    for (uri, reason, parsed) in [
        (&broken, "parse_unavailable", false), (&script, "module_unavailable", true),
    ] {
        let gap = gaps.iter().find(|gap| gap["origin"]["uri"] == uri.as_str()).unwrap();
        assert_eq!(gap["reason"], reason);
        assert_eq!(gap["origin"]["parsed"], parsed);
        assert_eq!(&gap["origin"], before["sources"].as_array().unwrap().iter()
            .find(|source| source["uri"] == uri.as_str()).unwrap());
    }

    let repaired = "mount dependency.answer;";
    backend.documents.open(broken.clone(), repaired.into(), 7);
    let after = backend.handle_project_snapshot(Value::Null).await.unwrap();
    assert_ne!(after["project_revision"], before["project_revision"]);
    assert_eq!(after["import_topology"]["project_revision"], after["project_revision"]);
    assert_eq!(after["import_topology"]["inspected_modules"], 3);
    assert_eq!(after["import_topology"]["uninspected_sources"].as_array().unwrap().len(), 1);
    let edge = after["import_topology"]["edges"].as_array().unwrap().iter()
        .find(|edge| edge["origin"]["uri"] == broken.as_str()).unwrap();
    assert_eq!(edge["origin"]["version"], 7);
    assert_eq!(edge["source"], repaired);
    assert_ne!(edge["origin"]["source_hash"], gaps.iter()
        .find(|gap| gap["origin"]["uri"] == broken.as_str()).unwrap()["origin"]["source_hash"]);
    assert_eq!(std::fs::read_to_string(broken.to_file_path().unwrap()).unwrap(), invalid);

    // A cached semantic graph still needs the current editor source receipts.
    backend.documents.try_update(&broken, repaired.into(), 8).unwrap();
    let version_only = backend.handle_project_snapshot(Value::Null).await.unwrap();
    assert_eq!(version_only["project_revision"], after["project_revision"]);
    let edge = version_only["import_topology"]["edges"].as_array().unwrap().iter()
        .find(|edge| edge["origin"]["uri"] == broken.as_str()).unwrap();
    assert_eq!(edge["origin"]["version"], 8);
    assert_eq!(&edge["origin"], version_only["sources"].as_array().unwrap().iter()
        .find(|source| source["uri"] == broken.as_str()).unwrap());

    backend.documents.close(&broken);
    let closed = backend.handle_project_snapshot(Value::Null).await.unwrap();
    assert_eq!(closed["project_revision"], before["project_revision"]);
    assert_eq!(closed["import_topology"], before["import_topology"]);
}

#[tokio::test]
async fn imports_supply_real_types_completion_hover_and_definition() {
    let project = Project::new();
    let dep = project.file("dependency.vr", DEP);
    let main = project.open("main.vr", MAIN);
    let snapshot = project.snapshot(&main).await;
    assert!(errors(&snapshot).is_empty(), "{snapshot:#}");
    assert_eq!(snapshot["analysis_scope"], "project-sources-with-builtins");
    assert_eq!(snapshot["bindings"].as_array().unwrap().len(), 2);
    assert!(
        snapshot["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .all(|binding| !binding["type_display"].as_str().unwrap().is_empty()),
        "{snapshot:#}"
    );
    assert_eq!(snapshot["mounts"][0]["resolution"], json!({"state":"resolved","bindings":{"start":0,"end":2}}));
    let backend = project.service.inner();
    let result = backend
        .completion(
            serde_json::from_value(
                json!({"textDocument":{"uri":main},"position":{"line":1,"character":0}}),
            )
            .unwrap(),
        )
        .await
        .unwrap()
        .unwrap();
    let items = serde_json::to_value(result).unwrap();
    assert!(
        items
            .as_array()
            .unwrap()
            .iter()
            .any(|i| i["label"] == "answer" && i["detail"].as_str().unwrap().contains("Int")),
        "{items}"
    );
    let params = json!({"textDocument":{"uri":main},"position":{"line":1,"character":44}});
    let hover = backend
        .hover(serde_json::from_value(params.clone()).unwrap())
        .await
        .unwrap()
        .unwrap();
    assert!(serde_json::to_string(&hover).unwrap().contains("Int"));
    let definition = backend
        .goto_definition(serde_json::from_value(params).unwrap())
        .await
        .unwrap()
        .unwrap();
    assert_eq!(
        serde_json::to_value(definition).unwrap()["uri"],
        dep.as_str()
    );
}

#[tokio::test]
async fn dependency_edits_invalidate_unchanged_consumers_and_publication() {
    let project = Project::new();
    let dep = project.open("dependency.vr", DEP);
    let main = project.open("main.vr", MAIN);
    let before = project.snapshot(&main).await;
    assert!(errors(&before).is_empty(), "{before:#}");
    let backend = project.service.inner();
    let receipt = backend.documents.diagnostic_snapshot(&main).unwrap();
    backend
        .documents
        .try_update(&dep, DEP.replace("-> Int { 42 }", "-> Bool { true }"), 2)
        .unwrap();
    let after = project.snapshot(&main).await;
    assert!(!errors(&after).is_empty(), "{after:#}");
    assert_eq!(after["version"], 1);
    assert_ne!(before["project_revision"], after["project_revision"]);
    assert!(!backend.documents.is_current_snapshot(&main, &receipt));
    backend.documents.close(&dep);
    let reverted = project.snapshot(&main).await;
    assert!(errors(&reverted).is_empty(), "{reverted:#}");
    assert_ne!(after["project_revision"], reverted["project_revision"]);
}

#[tokio::test]
async fn broken_removed_and_private_dependencies_do_not_leave_exports() {
    let project = Project::new();
    let dep = project.file("dependency.vr", DEP);
    let main = project.open("main.vr", MAIN);
    assert!(errors(&project.snapshot(&main).await).is_empty());
    for invalid in [
        "public fn answer(",
        "type Token is { public id: Int }; fn answer() -> Int { 42 }",
    ] {
        std::fs::write(dep.to_file_path().unwrap(), invalid).unwrap();
        let result = project.snapshot(&main).await;
        assert!(!errors(&result).is_empty(), "{result:#}");
        assert!(
            result["bindings"].as_array().unwrap().is_empty(),
            "{result:#}"
        );
    }
    std::fs::remove_file(dep.to_file_path().unwrap()).unwrap();
    assert!(!errors(&project.snapshot(&main).await).is_empty());
}

#[tokio::test]
async fn aliases_reexports_and_path_dependencies_share_compiler_resolution() {
    let project = Project::new();
    project.file(
        "Verum.toml",
        "[cog]\nname='demo'\n[dependencies]\nmath={path='vendor/math'}\n",
    );
    project.file("vendor/math/Verum.toml", "[cog]\nname='math'\n");
    project.file("vendor/math/src/lib.vr", "public fn answer() -> Int { 42 }");
    let dep = project.file("src/dependency.vr", DEP);
    project.file(
        "src/facade.vr",
        "public mount demo.dependency.{Token, answer};",
    );
    let main = project.open("src/main.vr", "mount demo.facade.{Token, answer as local}; mount math.{answer}; fn read(value: Token) -> Int { value.id + local() + answer() }");
    let result = project.snapshot(&main).await;
    assert!(errors(&result).is_empty(), "{result:#}");
    let local = result["bindings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|b| b["name"] == "local")
        .unwrap();
    assert_eq!(local["definition"]["uri"], dep.as_str());
}

#[tokio::test]
async fn source_collisions_and_bad_manifests_fail_closed_and_recover() {
    let project = Project::new();
    project.file("dependency.vr", DEP);
    let main = project.open("main.vr", MAIN);
    assert!(errors(&project.snapshot(&main).await).is_empty());
    let manifest = project.file("Verum.toml", "invalid manifest !");
    let broken = project.snapshot(&main).await;
    assert!(!errors(&broken).is_empty());
    assert!(broken["project_revision"].is_null());
    std::fs::remove_file(manifest.to_file_path().unwrap()).unwrap();
    assert!(errors(&project.snapshot(&main).await).is_empty());
    project.file("dependency/mod.vr", DEP);
    let collision = project.snapshot(&main).await;
    assert!(!errors(&collision).is_empty(), "{collision:#}");
}

#[tokio::test]
async fn glob_reexports_preserve_types_and_omit_disabled_declarations() {
    let project = Project::new();
    project.file("dependency.vr", "@cfg(feature = \"unavailable\") public fn hidden() -> Missing { absent } public fn answer() -> Int { 42 }");
    project.file("facade.vr", "public mount dependency.*;");
    let main = project.open("main.vr", "mount facade.*; fn main() -> Int { answer() }");
    let snapshot = project.snapshot(&main).await;
    assert!(errors(&snapshot).is_empty(), "{snapshot:#}");
    assert_eq!(snapshot["bindings"].as_array().unwrap().len(), 1);
    assert_eq!(snapshot["bindings"][0]["name"], "answer");
}

fn navigation_library() -> std::sync::Arc<crate::library_metadata::LibraryMetadata> {
    use verum_types::core_metadata::*;
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    for (owner, name) in [
        ("core.io.file", "read_to_string"),
        ("core.base.env", "args"),
        ("core.prelude", "marker"),
    ] {
        metadata.functions.insert(
            format!("{owner}.{name}").into(),
            FunctionDescriptor {
                source_signature: None,
                is_public: true,
                name: name.into(),
                module_path: owner.into(),
                origin_module_path: None,
                generic_params: Default::default(),
                params: Default::default(),
                return_type: "Int".into(),
                contexts: Default::default(),
                is_async: false,
                is_unsafe: false,
                intrinsic_id: None,
                parent_type: None,
                explicit_type_param_ids: None,
                impl_generic_names: Default::default(),
                is_const: false,
                decl_span: None,
            },
        );
    }
    let library =
        crate::library_metadata::LibraryMetadata::decode(&encode_metadata(&metadata).unwrap())
            .unwrap();
    library
        .with_sources(crate::library_source::LibrarySources::new(
            b"navigation-library",
            |path| match path {
                "io/file.vr" => Some("public fn read_to_string() -> Int { 1 }"),
                "base/env.vr" => Some("public fn args() -> Int { 2 }"),
                "prelude.vr" => Some("public fn marker() -> Int { 3 }"),
                _ => None,
            },
        ))
        .unwrap()
}

#[tokio::test]
async fn public_reexport_retains_the_declaring_sdk_symbol_through_both_aliases() {
    let project = Project::with_library(Some(navigation_library()));
    project.file(
        "facade.vr",
        "public mount core.io.file.{read_to_string as fetch};",
    );
    let main = project.open(
        "main.vr",
        "mount facade.{fetch as load};\nfn read() -> Int { load() }",
    );
    let server = project.service.inner();
    server.virtual_sources.set(true).unwrap();
    let snapshot = project.snapshot(&main).await;
    assert_eq!(snapshot["bindings"][0]["name"], "load", "{snapshot:#}");
    let target = server
        .goto_definition(
            serde_json::from_value(json!({
                "textDocument":{"uri":main},"position":{"line":1,"character":19}
            }))
            .unwrap(),
        )
        .await
        .unwrap()
        .unwrap();
    let GotoDefinitionResponse::Scalar(target) = target else {
        panic!("single SDK owner")
    };
    assert_eq!(target.uri.scheme(), "verum-stdlib");
    assert_eq!(target.uri.path(), "/core/io/file.vr");
    assert_eq!(
        target.range,
        Range::new(Position::new(0, 10), Position::new(0, 24))
    );
}

async fn navigate(server: &Backend, uri: &Url, line: u32, column: u32) -> Option<Location> {
    let result = server
        .goto_definition(
            serde_json::from_value(json!({
                "textDocument":{"uri":uri},"position":{"line":line,"character":column}
            }))
            .unwrap(),
        )
        .await
        .unwrap()?;
    let GotoDefinitionResponse::Scalar(location) = result else {
        panic!("expected exactly one definition")
    };
    Some(location)
}

#[tokio::test]
async fn workspace_definition_respects_the_type_namespace() {
    let project = Project::new();
    let dep = project.file("dep.vr", "public fn answer() -> Int { 42 }");
    let main = project.open(
        "main.vr",
        "mount dep.{answer as count};\nfn read(x: count) -> Int { count() }",
    );
    let snapshot = project.snapshot(&main).await;
    assert_eq!(snapshot["bindings"][0]["name"], "count", "{snapshot:#}");
    let server = project.service.inner();
    assert!(navigate(server, &main, 1, 12).await.is_none());
    assert_eq!(navigate(server, &main, 1, 28).await.unwrap().uri, dep);
}

#[tokio::test]
async fn broken_explicit_import_never_redirects_its_local_name_to_the_prelude() {
    for (mount, implicit) in [
        ("mount absent.marker;", false),
        ("mount absent.{other as marker};", false),
        ("mount absent.{marker as other};", true),
        ("mount absent.other;", true),
    ] {
        let project = Project::with_library(Some(navigation_library()));
        let main = project.open(
            "main.vr",
            &format!("{mount}\nfn read() -> Int {{ marker() }}"),
        );
        let server = project.service.inner();
        server.virtual_sources.set(true).unwrap();
        let snapshot = project.snapshot(&main).await;
        assert_eq!(snapshot["parsed"], true, "{snapshot:#}");
        let location = navigate(server, &main, 1, 20).await;
        assert_eq!(
            location.as_ref().map(|l| l.uri.path()),
            implicit.then_some("/core/prelude.vr"),
            "{mount} {snapshot:#}"
        );
    }
}

#[tokio::test]
async fn inactive_mount_cannot_be_revived_by_the_embedded_source_resolver() {
    let library = navigation_library();
    for (path, name) in [
        ("read_to_string", "read_to_string"),
        ("{read_to_string as fetch}", "fetch"),
        ("*", "read_to_string"),
    ] {
        for enabled in [false, true] {
            let project = Project::with_library(Some(library.clone()));
            let cfg = if enabled {
                ""
            } else {
                r#"@cfg(feature = "disabled_in_test") "#
            };
            let main = project.open(
                "main.vr",
                &format!("{cfg}mount core.io.file.{path};\nfn read() -> Int {{ {name}() }}"),
            );
            let server = project.service.inner();
            server.virtual_sources.set(true).unwrap();
            let snapshot = project.snapshot(&main).await;
            assert_eq!(snapshot["parsed"], true, "{snapshot:#}");
            let target = navigate(server, &main, 1, 20).await;
            assert_eq!(
                target.as_ref().map(|loc| loc.uri.path()),
                enabled.then_some("/core/io/file.vr"),
                "{cfg}{path} {snapshot:#}"
            );
        }
    }
}

#[tokio::test]
async fn sdk_view_does_not_become_a_workspace_overlay_or_diagnostics_owner() {
    let project = Project::with_library(Some(navigation_library()));
    let main = project.open("main.vr", "fn read() -> Int { marker() }");
    let server = project.service.inner();
    server.virtual_sources.set(true).unwrap();
    project.snapshot(&main).await;
    let sdk = navigate(server, &main, 0, 20).await.unwrap().uri;
    server.did_open(DidOpenTextDocumentParams {
        text_document: TextDocumentItem {
            uri: sdk.clone(),
            language_id: "verum".into(),
            version: 1,
            text: "untrusted client text".into(),
        },
    }).await;
    assert_eq!(server.open_document_count(), 2);
    assert_eq!(
        server.documents.get_text(&sdk).as_deref(),
        Some("public fn marker() -> Int { 3 }")
    );
    let snapshot = server.handle_project_snapshot(Value::Null).await.unwrap();
    let documents = snapshot["documents"].as_array().unwrap();
    assert_eq!(documents.len(), 1);
    assert_eq!(documents[0]["uri"], main.as_str());
    assert!(!server.checks.refresh_dependency_diagnostics().contains(&sdk));
    assert_eq!(navigate(server, &main, 0, 20).await.unwrap().uri, sdk);
}

#[tokio::test]
async fn script_imports_follow_compiler_demand_and_do_not_own_document_mount_ranges() {
    let project = Project::with_library(Some(navigation_library()));
    let uri = project.open(
        "entry.vr",
        "#!/usr/bin/env verum\nread_file();\nenv.args();\n",
    );
    let server = project.service.inner();
    let snapshot = project.snapshot(&uri).await;
    assert_eq!(snapshot["parsed"], true, "{snapshot:#}");
    server
        .documents
        .with_document(&uri, |doc| {
            assert!(doc.mount_resolutions.is_empty());
            let file = doc
                .project_bindings
                .iter()
                .find(|b| b.name == "read_file")
                .expect("script alias");
            assert_eq!(
                file.sdk_export,
                Some(("core.io.file".into(), "read_to_string".into()))
            );
            assert_eq!(
                crate::project_context::script_module_path(doc, "env").as_deref(),
                Some("core.base.env")
            );
            assert_eq!(crate::project_context::script_module_path(doc, "fs"), None);
        })
        .unwrap();

    // Metadata alone must not send a virtual URI to an unprepared client.
    assert!(navigate(server, &uri, 1, 3).await.is_none());
    assert!(navigate(server, &uri, 2, 5).await.is_none());
    server.virtual_sources.set(true).unwrap();
    for (line, column, path, end) in [
        (1, 3, "/core/io/file.vr", 24),
        (2, 5, "/core/base/env.vr", 14),
    ] {
        let target = navigate(server, &uri, line, column).await.unwrap();
        assert_eq!(target.uri.scheme(), "verum-stdlib");
        assert_eq!(target.uri.path(), path);
        assert_eq!(
            target.range,
            Range::new(Position::new(0, 10), Position::new(0, end))
        );
    }

    // A script declaration and a local receiver each shadow the implicit vocabulary.
    let shadow = project.open(
        "shadow.vr",
        "#!/usr/bin/env verum\nfn read_file() -> Int { 9 }\nlet env = 1;\nread_file();\nenv.args();\n",
    );
    let snapshot = project.snapshot(&shadow).await;
    assert_eq!(snapshot["parsed"], true, "{snapshot:#}");
    let local = navigate(server, &shadow, 3, 3).await.unwrap();
    assert_eq!(local.uri, shadow);
    assert_eq!(
        local.range,
        Range::new(Position::new(1, 3), Position::new(1, 12))
    );
    assert!(navigate(server, &shadow, 4, 5).await.is_none());
}

fn library_fixture(target: &str) -> std::sync::Arc<crate::library_metadata::LibraryMetadata> {
    use verum_common::{List, Maybe, ResourceDiscipline};
    use verum_types::core_metadata::*;
    let mut metadata = CoreMetadata::default();
    for (name, is_public) in [("Count", true), ("Hidden", false)] {
        metadata.types.insert(
            name.into(),
            TypeDescriptor {
                source_declaration: None,
                name: name.into(),
                module_path: "portable.units".into(),
                origin_module_path: Maybe::None,
                generic_params: List::new(),
                kind: TypeDescriptorKind::Alias {
                    target: target.into(),
                },
                size: Maybe::None,
                alignment: Maybe::None,
                methods: List::new(),
                implements: List::new(),
                decl_span: Maybe::None,
                is_transparent_wrapper: false,
                resource_discipline: ResourceDiscipline::default(),
                is_public,
            },
        );
    }
    metadata.version = verum_types::core_metadata::CORE_METADATA_VERSION;
    let library = crate::library_metadata::LibraryMetadata::decode(
        &verum_types::core_metadata::encode_metadata(&metadata).unwrap(),
    )
    .unwrap();
    let units = library.registry.get_by_path("portable.units").unwrap();
    assert!(units.exports.get(&"Count".into()).is_some());
    assert!(units.exports.get(&"Hidden".into()).is_none());
    library
}

#[tokio::test]
async fn release_metadata_supplies_import_types_without_inventing_source_locations() {
    let library = library_fixture("Int");
    let project = Project::with_library(Some(library.clone()));
    let uri = project.open(
        "main.vr",
        "mount portable.units.{Count}; fn read(value: Count) -> Int { value }",
    );
    let snapshot = project.snapshot(&uri).await;
    assert!(errors(&snapshot).is_empty(), "{snapshot:#}");
    assert_eq!(
        snapshot["analysis_scope"],
        "project-sources-with-library-metadata"
    );
    assert_eq!(
        snapshot["library_metadata"]["sha256"],
        library.identity.sha256.as_str()
    );
    assert_eq!(snapshot["bindings"][0]["type_display"], "Int");
    assert_eq!(snapshot["bindings"][0]["source_module"], "portable.units");
    assert!(snapshot["bindings"][0]["definition"].is_null());
    let private = project.open("private.vr", "mount portable.units.{Hidden}; fn main() {} ");
    assert!(!errors(&project.snapshot(&private).await).is_empty());
}

#[tokio::test]
#[ignore = "requires matching VERUM_TEST_LIBRARY_METADATA from a fresh stdlib bake"]
async fn actual_stdlib_nominal_universes_reach_project_analysis() {
    let path = std::env::var_os("VERUM_TEST_LIBRARY_METADATA").expect("fresh metadata path");
    let library = crate::library_metadata::LibraryMetadata::load(std::path::Path::new(&path)).unwrap();
    let project = Project::with_library(Some(library.clone()));
    let uri = project.open("main.vr", "mount core.math.hott.{NType}; fn keep(x: &NType<0>) -> &NType<0> { x }");
    let snapshot = project.snapshot(&uri).await;
    assert!(errors(&snapshot).is_empty(), "{snapshot:#}");
    assert_eq!(snapshot["analysis_scope"], "project-sources-with-library-metadata");
    assert_eq!(snapshot["library_metadata"]["sha256"], library.identity.sha256.as_str());
    assert!(snapshot["bindings"].as_array().unwrap().iter().any(|binding|
        binding["source_module"] == "core.math.hott" && binding["name"] == "NType"
    ), "{snapshot:#}");
    for (body, diagnostic) in [
        ("fn change(x: &NType<0>) -> &NType<1> { x }", "mismatch"),
        ("fn read(x: &NType<0>) -> Type { x.carrier }", "private"),
    ] {
        let rejected = Project::with_library(Some(library.clone()));
        let uri = rejected.open("bad.vr", &format!("mount core.math.hott.{{NType}}; {body}"));
        let snapshot = rejected.snapshot(&uri).await;
        assert!(errors(&snapshot).iter().any(|d| d["message"].as_str()
            .is_some_and(|m| m.to_lowercase().contains(diagnostic))), "{snapshot:#}");
    }
}

#[tokio::test]
async fn library_artifact_identity_invalidates_project_generation() {
    let project = Project::with_library(Some(library_fixture("Int")));
    let uri = project.open(
        "main.vr",
        "mount portable.units.{Count}; fn read(value: Count) -> Int { value }",
    );
    let before = project.snapshot(&uri).await;
    assert!(errors(&before).is_empty(), "{before:#}");
    let mut context =
        crate::project_context::ProjectContext::with_library(Some(library_fixture("Bool")));
    context.configure(project.root.path().to_path_buf(), None);
    *project.service.inner().project.lock() = context;
    let after = project.snapshot(&uri).await;
    assert_ne!(before["project_revision"], after["project_revision"]);
    assert_ne!(before["library_metadata"], after["library_metadata"]);
    assert!(!errors(&after).is_empty(), "{after:#}");
}

fn nominal_library_fixture(target: &str) -> std::sync::Arc<crate::library_metadata::LibraryMetadata> {
    use verum_types::core_metadata::*;
    let mut metadata = CoreMetadata { version: CORE_METADATA_VERSION, ..Default::default() };
    for (owner, source) in [
        ("portable.levels", "public type Level is { public value: Type(1) };"),
        ("foreign.levels", "public type Level is { public value: Type(1) };"),
        ("portable.api", "public type Carrier is { public value: Type(1), public nested: PrivateLevel, secret: Int };"),
    ] {
        // An archive's parser can assign the same FileId as a later editor session.
        let ast = crate::source_parsing::parse(source, verum_ast::FileId::new(1)).unwrap();
        let verum_ast::ItemKind::Type(decl) = &ast.items[0].kind else { panic!("type") };
        let verum_ast::TypeDeclBody::Record(fields) = &decl.body else { panic!("record") };
        let key: verum_common::Text = format!("{owner}.{}", decl.name.name).into();
        metadata.type_declaration_order.push(key.clone());
        metadata.types.insert(key, TypeDescriptor {
            source_declaration: verum_ast::source_signature::source_type_declaration(decl).unwrap(),
            name: decl.name.name.clone(), module_path: owner.into(), origin_module_path: None,
            generic_params: Default::default(),
            kind: TypeDescriptorKind::Record { fields: fields.iter().map(|field| FieldDescriptor {
                name: field.name.name.clone(), ty: "__opaque_src".into(), is_public: field.visibility.is_public(),
                declared_visibility: Some(field.visibility.clone()),
            }).collect() },
            size: None, alignment: None, methods: Default::default(), implements: Default::default(),
            decl_span: None, is_public: true, is_transparent_wrapper: false,
            resource_discipline: Default::default(),
        });
    }
    let mut bindings = verum_common::OrderedMap::new();
    bindings.insert("PrivateLevel".into(), Some(target.into()));
    metadata.declaration_type_bindings.insert("portable.api".into(), bindings);
    crate::library_metadata::LibraryMetadata::decode(&encode_metadata(&metadata).unwrap()).unwrap()
}

#[tokio::test]
async fn archive_only_private_field_diagnostic_cannot_link_into_the_consumer() {
    let library = nominal_library_fixture("portable.levels.Level");
    let carrier = library.metadata().types.get(&verum_common::Text::from("portable.api.Carrier")).unwrap();
    let declaration = carrier.source_declaration.as_ref().unwrap();
    let verum_ast::TypeDeclBody::Record(fields) = &declaration.body else { panic!("expected record") };
    let archived = fields.iter().find(|field| field.name.name.as_str() == "secret").unwrap().name.span;
    let project = Project::with_library(Some(library));
    let source = "mount portable.api.Carrier;\nfn read(x: Carrier) -> Int { /* archive offsets can land here */ x.secret }";
    let uri = project.open("main.vr", source);
    let id = project.service.inner().documents.with_document(&uri, |doc| doc.file_id).unwrap();
    assert_eq!(id, archived.file_id);
    let unrelated = source.get(archived.start as usize..archived.end as usize).unwrap();
    assert_ne!(unrelated, "secret");
    let snapshot = project.snapshot(&uri).await;
    let error = errors(&snapshot).into_iter().find(|item| item["code"] == "E202")
        .unwrap_or_else(|| panic!("{snapshot:#}"));
    assert!(error["relatedInformation"].is_null(), "{error:#}");
    let start = source.lines().nth(1).unwrap().find("secret").unwrap();
    assert_eq!(error["range"], json!({"start":{"line":1,"character":start},
        "end":{"line":1,"character":start + 6}}));
}

#[tokio::test]
async fn nominal_library_levels_and_private_scopes_reach_project_analysis() {
    let library = nominal_library_fixture("portable.levels.Level");
    let project = Project::with_library(Some(library.clone()));
    let uri = project.open("main.vr", "mount portable.api.{Carrier}; fn read(x: &Carrier) -> Type(1) { x.value } fn nested(x: &Carrier) -> portable.levels.Level { x.nested }");
    let before = project.snapshot(&uri).await;
    assert!(errors(&before).is_empty(), "{before:#}");
    assert_eq!(before["library_metadata"]["sha256"], library.identity.sha256.as_str());
    let negative = Project::with_library(Some(library));
    let bad = negative.open("bad.vr", "mount portable.api.{Carrier}; fn bad(x: &Carrier) -> Type(0) { x.value }");
    assert!(!errors(&negative.snapshot(&bad).await).is_empty(), "LSP erased a universe level");

    let changed = nominal_library_fixture("foreign.levels.Level");
    let mut context = crate::project_context::ProjectContext::with_library(Some(changed));
    context.configure(project.root.path().to_path_buf(), None);
    *project.service.inner().project.lock() = context;
    let after = project.snapshot(&uri).await;
    assert_ne!(before["project_revision"], after["project_revision"]);
    assert!(!errors(&after).is_empty(), "changed private binding reused stale successful analysis: {after:#}");
    assert!(errors(&after).iter().any(|diagnostic| diagnostic["message"].as_str().is_some_and(|message|
        message.contains("portable.levels.Level") && message.contains("foreign.levels.Level"))),
        "expected the changed nominal owner mismatch: {after:#}");
}

#[tokio::test]
async fn tab_lifecycle_reuses_semantics_without_reusing_publication_incarnations() {
    let project = Project::new();
    let dependency = project.file("dependency.vr", DEP);
    let main = project.open("main.vr", MAIN);
    let before = project.snapshot(&main).await;
    let backend = project.service.inner();
    let checks = |uri: &Url| backend.documents.with_document(uri, |doc| doc.project_check_count).unwrap();
    assert_eq!(checks(&main), 1);
    backend.documents.open(dependency.clone(), DEP.into(), 1);
    let opened = project.snapshot(&dependency).await;
    assert_eq!(opened["project_revision"], before["project_revision"]);
    assert_eq!(checks(&main), 1, "opening unchanged source must not recheck consumers");
    assert_eq!(checks(&dependency), 1);
    let old = backend.documents.diagnostic_snapshot(&dependency).unwrap();
    backend.documents.close(&dependency);
    let closed = project.snapshot(&main).await;
    assert_eq!(closed["project_revision"], before["project_revision"]);
    assert_eq!(checks(&main), 1);
    let inventory = backend.handle_project_snapshot(json!({})).await.unwrap();
    assert!(inventory["sources"].as_array().unwrap().iter()
        .find(|s| s["uri"] == dependency.as_str()).unwrap()["version"].is_null());
    backend.documents.open(dependency.clone(), DEP.into(), 1);
    project.snapshot(&dependency).await;
    assert!(!backend.documents.is_current_snapshot(&dependency, &old));
    assert_eq!(checks(&main), 1);
    assert_eq!(checks(&dependency), 1, "new incarnation must be checked independently");
    backend.documents.try_update(&dependency, DEP.into(), 2).unwrap();
    let unchanged = project.snapshot(&main).await;
    assert_eq!(unchanged["project_revision"], before["project_revision"]);
    assert_eq!(checks(&main), 1);
    assert_eq!(checks(&dependency), 2, "new document version needs its own result");
    backend.documents.try_update(&dependency, DEP.replace("-> Int { 42 }", "-> Bool { true }"), 3).unwrap();
    let changed = project.snapshot(&main).await;
    assert_ne!(changed["project_revision"], before["project_revision"]);
    assert!(!errors(&changed).is_empty());
    assert_eq!(checks(&main), 2, "real dependency changes invalidate consumers");
}

#[tokio::test]
async fn interrupted_project_has_no_stale_verdict_and_recovers_on_next_request() {
    let project = Project::new();
    project.file("dependency.vr", DEP);
    let main = project.open("main.vr", MAIN);
    let before = project.snapshot(&main).await;
    assert!(errors(&before).is_empty());
    let backend = project.service.inner();
    let control = crate::AnalysisControl::default();
    control.cancel();
    backend.set_analysis_control(Some(control));
    let interrupted = project.snapshot(&main).await;
    assert!(interrupted["project_revision"].is_null());
    assert!(interrupted["bindings"].as_array().unwrap().is_empty());
    assert!(interrupted["declarations"].as_array().unwrap().iter().all(|d| d["type_display"].is_null()));
    assert!(errors(&interrupted).iter().any(|d| d["message"].as_str().unwrap().contains("cancelled")));
    backend.set_analysis_control(None);
    let recovered = project.snapshot(&main).await;
    assert!(errors(&recovered).is_empty(), "{recovered:#}");
    assert_eq!(recovered["project_revision"], before["project_revision"]);
    assert_eq!(recovered["bindings"], before["bindings"]);
}

#[tokio::test]
async fn independent_edits_reuse_checked_modules_but_advance_publication_revision() {
    let project = Project::new();
    let dependency = project.file("dependency.vr", DEP);
    let main = project.open("main.vr", MAIN);
    let before = project.snapshot(&main).await;
    let backend = project.service.inner();
    let checks = || backend.documents.with_document(&main, |doc| doc.project_check_count).unwrap();
    let old = backend.documents.diagnostic_snapshot(&main).unwrap();
    // Opening a previously captured dependency gives it a new editor incarnation,
    // but must preserve the compiler identity of its unchanged source.
    backend.documents.open(dependency.clone(), DEP.into(), 1);
    project.snapshot(&dependency).await;
    // Insert before existing paths in lexical order: IDs must not be renumbered.
    let independent = project.open("aaa.vr", "fn unrelated() -> Int { 1 }");
    project.snapshot(&independent).await;
    assert_eq!(checks(), 1);
    let after = project.snapshot(&main).await;
    assert_ne!(before["project_revision"], after["project_revision"]);
    assert!(!backend.documents.is_current_snapshot(&main, &old));
    assert_eq!(before["bindings"], after["bindings"]);
    backend.documents.try_update(&independent, "fn unrelated() -> Int { true }".into(), 2).unwrap();
    assert!(errors(&project.snapshot(&main).await).is_empty());
    assert_eq!(checks(), 1);
    backend.documents.close(&dependency);
    std::fs::write(dependency.to_file_path().unwrap(), DEP.replace("-> Int { 42 }", "-> Bool { true }")).unwrap();
    assert!(!errors(&project.snapshot(&main).await).is_empty());
    assert_eq!(checks(), 2);
}

#[tokio::test]
async fn reexport_changes_and_new_previously_missing_modules_invalidate_observations() {
    let project = Project::new();
    let dependency = project.file("dependency.vr", DEP);
    project.file("facade.vr", "public mount dependency.*;");
    let main = project.open("main.vr", &MAIN.replace("dependency", "facade"));
    let initial = project.snapshot(&main).await;
    assert!(errors(&initial).is_empty(), "{initial:#}");
    std::fs::write(dependency.to_file_path().unwrap(), DEP.replace("-> Int { 42 }", "-> Bool { true }")).unwrap();
    assert!(!errors(&project.snapshot(&main).await).is_empty());
    std::fs::remove_file(dependency.to_file_path().unwrap()).unwrap();
    assert!(!errors(&project.snapshot(&main).await).is_empty());
    project.file("dependency.vr", DEP);
    assert!(errors(&project.snapshot(&main).await).is_empty());
}

#[tokio::test]
async fn unsaved_project_entries_share_dependency_types_and_retire_on_close() {
    for (relative, owner) in [
        ("draft.vr", "demo.draft"),
        ("research/draft.vr", "demo.research.draft"),
        ("src/draft.vr", "demo.draft"),
    ] {
        let project = Project::new();
        project.file("Verum.toml", "[cog]\nname='demo'\n");
        let dependency = project.file("src/dependency.vr", DEP);
        let path = project.root.path().join(relative);
        let uri = Url::from_file_path(&path).unwrap();
        let source = "mount demo.dependency.{Token, answer}; public fn read(value: Token) -> Int { value.id + answer() }";
        let backend = project.service.inner();
        backend.documents.open(uri.clone(), source.into(), 1);
        assert!(!path.exists(), "the entry must remain unsaved");
        let first = project.snapshot(&uri).await;
        assert!(first["parsed"].as_bool().unwrap());
        assert!(errors(&first).is_empty(), "{relative}: {first:#}");
        let token = first["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .find(|binding| binding["name"] == "Token")
            .unwrap();
        assert_eq!(token["definition"]["uri"], dependency.as_str());
        assert!(!token["type_display"].as_str().unwrap().is_empty());
        let consumer = project.open("src/consumer.vr", &format!("mount {owner}.read;"));
        assert!(errors(&project.snapshot(&consumer).await).is_empty());
        backend
            .documents
            .try_update(&uri, source.replace("value.id + answer()", "true"), 2)
            .unwrap();
        let invalid = backend
            .handle_document_snapshot(SnapshotParams {
                text_document: TextDocumentIdentifier { uri: uri.clone() },
                version: 2,
            })
            .await
            .unwrap();
        assert!(
            !errors(&invalid).is_empty(),
            "invalid return type must be diagnosed: {invalid:#}"
        );
        assert!(
            errors(&invalid).iter().all(|error| !error["message"]
                .as_str()
                .unwrap()
                .contains("unavailable in this source generation")),
            "{invalid:#}"
        );
        assert_ne!(first["project_revision"], invalid["project_revision"]);
        backend.documents.close(&uri);
        let closed = project.snapshot(&consumer).await;
        assert!(
            !errors(&closed).is_empty(),
            "closed unsaved entry cannot leave stale exports: {closed:#}"
        );
        let graph = backend.handle_project_snapshot(Value::Null).await.unwrap();
        assert!(
            graph["sources"]
                .as_array()
                .unwrap()
                .iter()
                .all(|entry| entry["uri"] != uri.as_str())
        );
        assert!(!path.exists());
    }
}

#[tokio::test]
async fn root_entry_uses_buffer_bytes_but_cannot_shadow_a_source_module() {
    let project = Project::new();
    project.file("Verum.toml", "[cog]\nname='demo'\n");
    project.file("src/dependency.vr", DEP);
    let uri = project.file("draft.vr", "invalid disk contents");
    let source = "mount demo.dependency.answer; public fn read() -> Int { answer() }";
    project
        .service
        .inner()
        .documents
        .open(uri.clone(), source.into(), 1);
    assert!(errors(&project.snapshot(&uri).await).is_empty());
    let collision = project.file("src/draft.vr", "public fn other() -> Bool { true }");
    let ambiguous = project.snapshot(&uri).await;
    assert!(!errors(&ambiguous).is_empty(), "{ambiguous:#}");
    let graph = project
        .service
        .inner()
        .handle_project_snapshot(Value::Null)
        .await
        .unwrap();
    assert!(
        graph["issues"]
            .as_array()
            .unwrap()
            .iter()
            .any(|issue| issue.as_str().unwrap().contains("E_MODULE_PATH_COLLISION")),
        "{graph:#}"
    );
    std::fs::remove_file(collision.to_file_path().unwrap()).unwrap();
    assert!(errors(&project.snapshot(&uri).await).is_empty());
}

#[tokio::test]
async fn unsaved_script_entry_obeys_the_same_source_ownership_collisions() {
    let project = Project::new();
    project.file("Verum.toml", "[cog]\nname='demo'\n");
    project.file("src/dependency.vr", DEP);
    let uri = Url::from_file_path(project.root.path().join("draft.vr")).unwrap();
    project.service.inner().documents.open_with_source_mode(
        uri.clone(),
        "mount demo.dependency.answer; let value = answer();".into(),
        1,
        verum_common::source_mode::SourceMode::Script,
    );
    let valid = project.snapshot(&uri).await;
    assert!(errors(&valid).is_empty(), "{valid:#}");
    let collision = project.file("src/draft.vr", "public fn other() -> Bool { true }");
    let invalid = project.snapshot(&uri).await;
    assert!(!errors(&invalid).is_empty(), "script parsing cannot grant owner override: {invalid:#}");
    std::fs::remove_file(collision.to_file_path().unwrap()).unwrap();
    assert!(errors(&project.snapshot(&uri).await).is_empty());
}

#[tokio::test]
async fn script_entry_cannot_replace_an_installed_library_owner() {
    let project = Project::with_library(Some(library_fixture("Int")));
    project.file("Verum.toml", "[cog]\nname='portable'\n");
    let consumer = project.open("src/main.vr", "mount portable.units.Count; fn read(value: Count) -> Int { value }");
    let uri = Url::from_file_path(project.root.path().join("units.vr")).unwrap();
    let source = "let value = 42; print(value);";
    assert!(crate::source_parsing::parse(source, verum_ast::FileId::new(0)).is_err(),
        "this control must exercise the script-only checker path");
    project.service.inner().documents.open_with_source_mode(
        uri.clone(), source.into(), 1,
        verum_common::source_mode::SourceMode::Script,
    );
    let refused = project.snapshot(&uri).await;
    assert!(!errors(&refused).is_empty(), "an entry must not be checked using a library's source identity: {refused:#}");
    let imported = project.snapshot(&consumer).await;
    assert!(errors(&imported).is_empty(), "library ownership must survive an invalid entry: {imported:#}");
    assert_eq!(imported["bindings"][0]["type_display"], "Int");
}

#[tokio::test]
async fn project_root_and_main_lib_modules_do_not_alias_each_others_source() {
    let project = Project::new();
    let root = project.open("mod.vr", "public fn root_value() -> Int { 1 }");
    let main = project.open("main.vr", "fn main() -> Int { 2 }");
    let lib = project.open("lib.vr", "public fn library_value() -> Int { 3 }");
    for uri in [&root, &main, &lib] {
        let snapshot = project.snapshot(uri).await;
        assert!(errors(&snapshot).is_empty(), "{snapshot:#}");
    }
    let graph = project.service.inner().handle_project_snapshot(Value::Null).await.unwrap();
    for (uri, owner) in [(root, "<root>"), (main, "main"), (lib, "lib")] {
        let source = graph["sources"].as_array().unwrap().iter()
            .find(|source| source["uri"] == uri.as_str()).unwrap();
        assert_eq!(source["module"], owner);
    }
    assert!(graph["issues"].as_array().unwrap().is_empty(), "{graph:#}");
}

#[tokio::test]
async fn local_and_external_modules_keep_distinct_owners_and_binding_types() {
    let project = Project::new();
    project.file(
        "Verum.toml",
        "[cog]\nname='demo'\n[dependencies]\nmath={path='vendor/math'}\n",
    );
    project.file("vendor/math/Verum.toml", "[cog]\nname='math'\n");
    let external = project.file("vendor/math/src/item.vr", "public fn value() -> Bool { true }");
    let local = project.file("src/math/item.vr", "public fn value() -> Int { 42 }");
    let entry = project.open("src/main.vr", "mount math.item.value as external; mount demo.math.item.value as local; fn first() -> Bool { external() } fn second() -> Int { local() }");
    let result = project.snapshot(&entry).await;
    assert!(errors(&result).is_empty(), "{result:#}");
    for (name, uri, expected) in [("external", external, "Bool"), ("local", local, "Int")] {
        let binding = result["bindings"].as_array().unwrap().iter()
            .find(|binding| binding["name"] == name).unwrap();
        assert_eq!(binding["definition"]["uri"], uri.as_str());
        assert!(binding["type_display"].as_str().unwrap().contains(expected), "{binding:#}");
    }
}

#[tokio::test]
async fn source_library_owner_conflict_refuses_the_generation_and_recovers_on_close() {
    let project = Project::with_library(Some(library_fixture("Int")));
    project.file("Verum.toml", "[cog]\nname='portable'\n");
    let consumer = project.open("src/main.vr", "mount portable.units.Count; fn read(value: Count) -> Int { value }");
    let before = project.snapshot(&consumer).await;
    assert!(errors(&before).is_empty(), "{before:#}");
    assert_eq!(before["bindings"][0]["type_display"], "Int");
    let uri = Url::from_file_path(project.root.path().join("units.vr")).unwrap();
    let source = "let value = 42;";
    assert!(crate::source_parsing::parse(source, verum_ast::FileId::new(0)).is_ok(),
        "this control must exercise importable source declarations");
    project.service.inner().documents.open_with_source_mode(
        uri.clone(), source.into(), 1, verum_common::source_mode::SourceMode::Script,
    );
    let refused = project.snapshot(&uri).await;
    assert!(!errors(&refused).is_empty(), "{refused:#}");
    let conflicted = project.snapshot(&consumer).await;
    assert!(errors(&conflicted).iter().any(|diagnostic| diagnostic["message"].as_str().unwrap().contains("conflicts with an installed library module")), "{conflicted:#}");
    assert!(conflicted["project_revision"].is_null());
    assert!(conflicted["bindings"].as_array().unwrap().is_empty());
    project.service.inner().documents.close(&uri);
    let recovered = project.snapshot(&consumer).await;
    assert!(errors(&recovered).is_empty(), "{recovered:#}");
    assert_eq!(recovered["bindings"], before["bindings"]);
    assert_eq!(recovered["library_metadata"], before["library_metadata"]);
    assert_eq!(recovered["project_revision"], before["project_revision"]);
}

#[tokio::test]
async fn arity_diagnostics_keep_distinct_source_ranges_and_independent_bodies() {
    let project = Project::new();
    let uri = project.open(
        "main.vr",
        "type Pair<A, B> is { a: A, b: B };\n\
         type Broken is { p: Pair<Int> };\n\
         fn first(p: Pair<Int>) {}\n\
         fn second(p: Pair<Int>) {}\n\
         fn independent() -> Int { false }",
    );
    let snapshot = project.snapshot(&uri).await;
    let diagnostics = errors(&snapshot);
    assert_eq!(diagnostics.len(), 4, "{snapshot:#}");
    for (line, code) in [(1, "E407"), (2, "E407"), (3, "E407"), (4, "E400")] {
        assert!(
            diagnostics
                .iter()
                .any(|error| { error["code"] == code && error["range"]["start"]["line"] == line }),
            "{snapshot:#}"
        );
    }
}

#[tokio::test]
async fn t5636_body_only_dependency_edit_skips_consumer_recheck_and_guards_properties_and_const() {
    // 1. Body-only edit in dependency that preserves callable interface, properties,
    //    and cleanup/sync summary must NOT re-typecheck importing consumer, must refresh
    //    Go-to-Definition line ranges when newlines shift a symbol, and must match a cold
    //    check bit-for-bit.
    let project = Project::new();
    let dep_v1 = "public const LIMIT: Int = 10;\n\
                  public fn helper() -> Int {\n\
                      let tmp = 1;\n\
                      tmp\n\
                  }\n\
                  public fn answer() -> Int { 40 + 2 }\n";
    let main_src = "mount dependency.{LIMIT, helper, answer};\n\
                    fn call_helper() -> Int { helper() }\n\
                    fn use_all() -> Int { LIMIT + answer() + call_helper() }\n";
    let dependency = project.open("dependency.vr", dep_v1);
    let main = project.open("main.vr", main_src);

    let initial = project.snapshot(&main).await;
    assert!(errors(&initial).is_empty(), "{initial:#}");
    let backend = project.service.inner();
    let checks = |uri: &Url| {
        backend
            .documents
            .with_document(uri, |doc| doc.project_check_count)
            .unwrap()
    };
    assert_eq!(checks(&main), 1);
    assert_eq!(checks(&dependency), 1);

    // Body-only edit inside `helper` + extra lines shifting `answer` from line 5 -> line 7!
    let dep_v2 = "public const LIMIT: Int = 10;\n\
                  public fn helper() -> Int {\n\
                      let tmp = 2;\n\
                      let extra = 1;\n\
                      // comment shifting answer down\n\
                      tmp - extra\n\
                  }\n\
                  public fn answer() -> Int { 100 - 58 }\n";
    backend
        .documents
        .try_update(&dependency, dep_v2.into(), 2)
        .unwrap();
    let warm = project.snapshot(&main).await;
    assert!(errors(&warm).is_empty(), "{warm:#}");
    assert_ne!(warm["project_revision"], initial["project_revision"]);
    assert_eq!(
        checks(&dependency),
        2,
        "edited dependency itself must re-check"
    );
    assert_eq!(
        checks(&main),
        1,
        "body-only edit in dependency must NOT re-typecheck consumer"
    );
    // Definition location of `answer` must reflect its shifted line (line 7, 0-based)!
    let answer_binding = warm["bindings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|b| b["name"] == "answer")
        .unwrap();
    assert_eq!(
        answer_binding["definition"]["range"]["start"]["line"], 7,
        "refreshed definition must track shifted line after body-only edit: {answer_binding:#}"
    );

    // Cold-vs-warm parity check against a fresh workspace containing dep_v2.
    let cold_project = Project::new();
    cold_project.file("dependency.vr", dep_v2);
    let cold_main = cold_project.open("main.vr", main_src);
    let cold = cold_project.snapshot(&cold_main).await;
    assert_eq!(errors(&warm), errors(&cold));
    assert_eq!(
        warm["bindings"].as_array().unwrap().len(),
        cold["bindings"].as_array().unwrap().len()
    );
    for (w, c) in warm["bindings"]
        .as_array()
        .unwrap()
        .iter()
        .zip(cold["bindings"].as_array().unwrap().iter())
    {
        assert_eq!(w["name"], c["name"]);
        assert_eq!(w["type_display"], c["type_display"]);
        assert_eq!(w["definition"]["range"], c["definition"]["range"]);
    }

    // 2. Negative control: cleanup-transition soundness guard! Introducing a `let`
    //    local inside `answer` changes `source_callable_requirement` (`fn() -> Int`
    //    to `async fn() -> Int`), so it MUST invalidate consumer and match cold.
    let dep_v2b_cleanup = dep_v2.replace(
        "public fn answer() -> Int { 100 - 58 }",
        "public fn answer() -> Int {\n    let v = 42;\n    v\n}",
    );
    backend
        .documents
        .try_update(&dependency, dep_v2b_cleanup.clone(), 3)
        .unwrap();
    let warm_cleanup = project.snapshot(&main).await;
    assert_eq!(
        checks(&main),
        2,
        "body edit changing source_callable_requirement MUST invalidate consumer"
    );
    let cold_cleanup_project = Project::new();
    cold_cleanup_project.file("dependency.vr", &dep_v2b_cleanup);
    let cold_cleanup_main = cold_cleanup_project.open("main.vr", main_src);
    let cold_cleanup = cold_cleanup_project.snapshot(&cold_cleanup_main).await;
    for (w, c) in warm_cleanup["bindings"]
        .as_array()
        .unwrap()
        .iter()
        .zip(cold_cleanup["bindings"].as_array().unwrap().iter())
    {
        assert_eq!(w["name"], c["name"]);
        assert_eq!(w["type_display"], c["type_display"]);
        assert_eq!(w["definition"]["range"], c["definition"]["range"]);
    }

    // 3. Negative control: properties_hash pure-fn guard! Adding IO inside `helper()`
    //    leaves its syntactic signature identical, yet MUST invalidate consumer.
    let dep_v3_impure = "public const LIMIT: Int = 10;\n\
                         public fn helper() -> Int {\n\
                             print(\"side-effect\");\n\
                             1\n\
                         }\n\
                         public fn answer() -> Int { 100 - 58 }\n";
    backend
        .documents
        .try_update(&dependency, dep_v3_impure.into(), 4)
        .unwrap();
    let _impure = project.snapshot(&main).await;
    assert_eq!(
        checks(&main),
        3,
        "changing inferred computational properties of dependency body MUST invalidate consumer"
    );

    // 4. Negative control: changing a `const` initializer value MUST invalidate consumer.
    let dep_v4_const = dep_v3_impure.replace("LIMIT: Int = 10", "LIMIT: Int = 20");
    backend
        .documents
        .try_update(&dependency, dep_v4_const.clone(), 5)
        .unwrap();
    let _const_changed = project.snapshot(&main).await;
    assert_eq!(
        checks(&main),
        4,
        "changing a const initializer value MUST invalidate consumer"
    );

    // 5. Negative control: signature return-type change MUST invalidate and report error.
    let dep_v5_sig = dep_v4_const.replace("fn answer() -> Int { 100 - 58 }", "fn answer() -> Bool { true }");
    backend
        .documents
        .try_update(&dependency, dep_v5_sig.into(), 6)
        .unwrap();
    let sig_changed = project.snapshot(&main).await;
    assert_eq!(checks(&main), 5, "signature change MUST invalidate consumer");
    assert!(!errors(&sig_changed).is_empty(), "{sig_changed:#}");
}

#[tokio::test(start_paused = true)]
async fn lost_file_notifications_refresh_once_after_the_project_gate_opens() {
    let project = Project::new();
    let server = project.service.inner();
    let guard = server.project_gate.lock().await;
    let mut rescan = Box::pin(server.rescan_workspace());
    assert!(poll_once(rescan.as_mut()).is_pending());
    drop(guard);
    rescan.await;
    assert_eq!(server.project_refresh_count(), 1);
}

#[tokio::test]
async fn repeated_definition_and_hover_borrow_unchanged_editor_trees() {
    use verum_common::source_mode::SourceMode;

    let project = Project::new();
    let server = project.service.inner();
    let dependency = project.file("dependency.vr", "public fn answer() -> Int { 42 }");
    let source = "mount dependency.answer;\nfn read() -> Int { answer() }";
    let main = project.open("main.vr", source);
    // Many real declarations and several KiB per editor. Use clone counts
    // rather than a wall-clock threshold that depends on the CI host.
    let mut buffer = verum_common::Text::new();
    for index in 0..32 {
        buffer.push_str(&format!(
            "/// Independent function with a parameter and a local binding.\n\
             public fn sample_{index}(arg: Int) -> Int {{ let value = arg; value }}\n"
        ));
    }
    for index in 0..51 {
        let tab = project.file(&format!("buffer_{index}.vr"), &buffer);
        server.documents.open_with_source_mode_deferred(
            tab, buffer.as_str().into(), 1, SourceMode::Source,
        );
    }
    let copies = || server.project.lock().editor_ast_copies();
    let cold = project.snapshot(&main).await;
    assert!(errors(&cold).is_empty(), "{cold:#}");
    assert_eq!(copies(), 52);
    let reads = server.project_disk_read_count();
    let params = json!({"textDocument":{"uri":main},"position":{"line":1,"character":20}});
    for _ in 0..3 {
        let target = server.goto_definition(serde_json::from_value(params.clone()).unwrap())
            .await.unwrap().unwrap();
        assert_eq!(target, GotoDefinitionResponse::Scalar(Location::new(
            dependency.clone(), Range::new(Position::new(0, 10), Position::new(0, 16)),
        )));
        assert!(server.hover(serde_json::from_value(params.clone()).unwrap()).await.unwrap().is_some());
    }
    assert_eq!(copies(), 52, "warm reads copied editor trees");
    assert_eq!(server.project_disk_read_count(), reads);

    // Closed dependencies must still be refreshed, even for a body-only
    // edit that keeps the interface but moves a declaration.
    std::fs::write(
        dependency.to_file_path().unwrap(),
        "// revised\npublic fn answer() -> Int { 17 }",
    ).unwrap();
    let moved = server.goto_definition(serde_json::from_value(params).unwrap())
        .await.unwrap().unwrap();
    assert_eq!(moved, GotoDefinitionResponse::Scalar(Location::new(
        dependency, Range::new(Position::new(1, 10), Position::new(1, 16)),
    )));
    assert_eq!(copies(), 52);
    assert!(server.project_disk_read_count() > reads);

    // Identical text with a new editor FileId must give local symbols the
    // new incarnation, without reading any of the 51 unrelated trees.
    let previous = server.documents.diagnostic_snapshot(&main).unwrap();
    server.documents.close(&main);
    let id = server.documents.open_with_source_mode_deferred(
        main.clone(), source.into(), 1, SourceMode::Source,
    );
    let reopened = project.snapshot(&main).await;
    assert!(errors(&reopened).is_empty(), "{reopened:#}");
    assert!(!server.documents.is_current_snapshot(&main, &previous));
    let symbol_id = server.documents.with_document(&main, |doc| {
        doc.get_symbol("read").unwrap().def_span.file_id
    });
    assert_eq!(symbol_id, Some(id));
    assert_eq!(copies(), 53);
}

#[tokio::test]
async fn reopened_document_keeps_exact_receiver_and_binding_spans() {
    use verum_common::source_mode::SourceMode;

    let project = Project::new();
    let server = project.service.inner();
    let source = "type Other is { value: Bool };\n\
                  type Sample is { value: Int };\n\
                  fn make(seed: Int) -> Sample { Sample { value: seed } }\n\
                  fn read(n: Int) -> Int { make(n).value }";
    let uri = project.file("main.vr", source);
    let field = source.lines().nth(1).unwrap().find("value").unwrap() as u32;
    let use_site = source.lines().nth(3).unwrap().find("value").unwrap() as u32;
    let params = json!({"textDocument":{"uri":uri},"position":{"line":3,"character":use_site}});
    let mut previous = None;
    for _ in 0..2 {
        let id = server.documents.open_with_source_mode_deferred(
            uri.clone(), source.into(), 1, SourceMode::Source,
        );
        assert_ne!(previous, Some(id));
        let snapshot = project.snapshot(&uri).await;
        assert!(errors(&snapshot).is_empty(), "{snapshot:#}");
        server.documents.with_document(&uri, |doc| {
            let binding = doc.local_bindings.iter().find(|b| b.name == "n")
                .unwrap_or_else(|| panic!("missing parameter binding {id:?}, previous {previous:?}: {:?}", doc.local_bindings));
            assert_eq!(binding.def_span.file_id, id);
            assert_eq!(binding.scope_span.file_id, id);
            assert!(doc.expr_types.iter().any(|(span, _)| {
                span.file_id == id && &source[span.start as usize..span.end as usize] == "make(n)"
            }), "missing receiver {id:?}, previous {previous:?}: {:?}", doc.expr_types);
        }).unwrap();
        let target = server.goto_definition(serde_json::from_value(params.clone()).unwrap())
            .await.unwrap();
        assert_eq!(target, Some(GotoDefinitionResponse::Scalar(Location::new(
            uri.clone(), Range::new(Position::new(1, field), Position::new(1, field + 5)),
        ))), "editor {id:?}, previous {previous:?}");
        previous = Some(id);
        server.documents.close(&uri);
    }
}

#[tokio::test]
async fn an_inferred_external_owner_must_not_select_a_same_named_local_record() {
    let project = Project::new();
    let dependency = "public type Sample is { public value: Int };\n\
                      public fn make(n: Int) -> Sample { Sample { value: n } }";
    let other = project.file("other.vr", dependency);
    let source = "mount other.make;\n\
                  type Sample is { value: Bool };\n\
                  fn read(n: Int) -> Int { make(n).value }";
    let uri = project.open("main.vr", source);
    let snapshot = project.snapshot(&uri).await;
    assert!(errors(&snapshot).is_empty(), "{snapshot:#}");
    let field = source.lines().nth(2).unwrap().find("value").unwrap() as u32;
    let target = navigate(project.service.inner(), &uri, 2, field).await.unwrap();
    let offset = dependency.find("value").unwrap() as u32;
    assert_eq!(target.uri, other);
    assert_eq!(target.range, Range::new(Position::new(0, offset), Position::new(0, offset + 5)));
}

#[tokio::test]
async fn local_record_hover_keeps_the_fields_of_the_exact_definition() {
    let project = Project::new();
    let uri = project.open(
        "hover.vr",
        "/// Source record.\ntype Source is { value: Int };\nfn read(item: Source) -> Int { item.value }",
    );
    let backend = project.service.inner();
    for (line, character) in [(1, 5), (2, 14)] {
        let params = json!({"textDocument":{"uri":uri},"position":{"line":line,"character":character}});
        let result = backend
            .hover(serde_json::from_value(params).unwrap())
            .await
            .unwrap()
            .unwrap();
        let rendered = serde_json::to_value(result).unwrap();
        let markdown = rendered["contents"]["value"].as_str().unwrap();
        assert!(markdown.contains("value: Int"), "{markdown}");
        assert!(markdown.contains("Source record."), "{markdown}");
        assert_eq!(markdown.matches("Source record.").count(), 1, "{markdown}");
    }
}
