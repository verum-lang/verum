//! Verum Studio S1 integration tests:
//! - Real-time SSE EventHub + exposed-path filtering (positive & negative controls)
//! - Workspace File CRUD + security boundaries
//! - Bounded workspace full-text search (`workspace.grep`)
//! - User-initiated Git stage/unstage/commit
//! - Expanded LSP & Verum-native requests (`semanticTokens`, `foldingRange`, `inlayHint`, `getEscapeAnalysis`, `getProfile`)

use serde_json::json;
use std::process::Command;
use verum_workbench::{
    Config, Studio,
    events::{EventHub, StudioEvent},
    workspace::Workspace,
};

fn test_studio(root: &std::path::Path) -> Studio {
    Studio::open(Config {
        workspace: root.to_path_buf(),
        verum: "verum".into(),
        proof: "verum".into(),
        codex: "codex".into(),
        port: 0,
    })
    .expect("open studio")
}

#[tokio::test]
async fn event_hub_emits_sequenced_sse_frames_and_filters_hidden_paths() {
    let hub = EventHub::new();
    let mut rx = hub.subscribe();

    // Negative control: hidden and excluded paths must never emit events.
    hub.emit_file_changed(".git/HEAD");
    hub.emit_file_changed("target/debug/verum");
    hub.emit_file_changed(".env");
    assert_eq!(hub.current_seq(), 0);

    // Positive: exposed workspace path emits a sequenced SSE frame.
    hub.emit_file_changed("src/main.vr");
    let ev = rx.recv().await.expect("receive files_changed");
    assert_eq!(ev.seq, 1);
    let frame = String::from_utf8(ev.to_sse_frame().to_vec()).expect("utf8 SSE frame");
    assert!(frame.starts_with("id: 1\nevent: files_changed\ndata: "));
    assert!(frame.contains("\"src/main.vr\""));
    assert!(frame.ends_with("\n\n"));

    hub.emit_operation_updated("op-42", "succeeded");
    let op_ev = rx.recv().await.expect("receive operation_updated");
    assert_eq!(op_ev.seq, 2);
    assert_eq!(op_ev.event.event_name(), "operation_updated");

    let seq = hub.emit(StudioEvent::AgentUpdated {
        provider: "codex".into(),
    });
    assert_eq!(seq, 3);
}

#[tokio::test]
async fn workspace_crud_enforces_boundaries_and_emits_events() {
    let dir = tempfile::tempdir().expect("tempdir");
    let studio = test_studio(dir.path());
    let mut rx = studio.events.subscribe();

    // Create directory and file.
    let mk = studio
        .call("workspace.mkdir", json!({"path": "src"}))
        .await
        .expect("mkdir src");
    assert_eq!(mk["kind"], "directory");

    let created = studio
        .call(
            "workspace.create",
            json!({"path": "src/app.vr", "content": "fn main() {}\n"}),
        )
        .await
        .expect("create src/app.vr");
    assert_eq!(created["path"], "src/app.vr");

    // Verify at least one real-time FilesChanged event arrived.
    let ev = rx.recv().await.expect("files_changed event");
    assert_eq!(ev.event.event_name(), "files_changed");

    // Negative controls: clobber existing, hidden path, traversal outside workspace.
    assert!(
        studio
            .call(
                "workspace.create",
                json!({"path": "src/app.vr", "content": "overwrite"}),
            )
            .await
            .is_err(),
        "creating over an existing file must fail"
    );
    assert!(
        studio
            .call(
                "workspace.create",
                json!({"path": ".secret.vr", "content": "bad"}),
            )
            .await
            .is_err(),
        "hidden file creation must be refused"
    );
    assert!(
        studio
            .call(
                "workspace.create",
                json!({"path": "../escape.vr", "content": "bad"}),
            )
            .await
            .is_err(),
        "workspace escape must be refused"
    );

    // Rename file.
    studio
        .call(
            "workspace.rename",
            json!({"from": "src/app.vr", "to": "src/main.vr"}),
        )
        .await
        .expect("rename");
    assert!(!dir.path().join("src/app.vr").exists());
    assert!(dir.path().join("src/main.vr").is_file());

    // Negative control: non-empty directory cannot be deleted blindly.
    assert!(
        studio
            .call("workspace.delete", json!({"path": "src"}))
            .await
            .is_err(),
        "deleting non-empty directory must fail cleanly"
    );

    // Delete file, then empty directory.
    studio
        .call("workspace.delete", json!({"path": "src/main.vr"}))
        .await
        .expect("delete file");
    studio
        .call("workspace.delete", json!({"path": "src"}))
        .await
        .expect("delete empty dir");
    assert!(!dir.path().join("src").exists());
}

#[tokio::test]
async fn workspace_grep_finds_matches_and_skips_binary_and_hidden_files() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::create_dir_all(dir.path().join("src")).unwrap();
    std::fs::create_dir_all(dir.path().join(".hidden")).unwrap();
    std::fs::write(
        dir.path().join("src/math.vr"),
        "fn add(a: Int, b: Int) -> Int {\n    a + b\n}\n",
    )
    .unwrap();
    std::fs::write(dir.path().join("src/bin.dat"), b"fn add\0binary").unwrap();
    std::fs::write(dir.path().join(".hidden/secret.vr"), "fn add() {}\n").unwrap();

    let ws = Workspace::open(dir.path()).expect("open ws");
    let found = ws.grep("fn ADD", false, None).expect("case-insensitive grep");
    assert_eq!(found.matches.len(), 1);
    assert_eq!(found.matches[0].path.as_str(), "src/math.vr");
    assert_eq!(found.matches[0].line, 1);
    assert_eq!(found.matches[0].column, 1);

    let sensitive = ws.grep("fn ADD", true, None).expect("case-sensitive grep");
    assert_eq!(sensitive.matches.len(), 0);
}

#[tokio::test]
async fn user_git_stage_unstage_and_commit_work_in_repo() {
    let dir = tempfile::tempdir().expect("tempdir");
    let ok = Command::new("git")
        .args(["init", "-q"])
        .current_dir(dir.path())
        .status()
        .expect("git init")
        .success();
    assert!(ok, "git init");
    Command::new("git")
        .args(["config", "user.email", "studio-test@verum.local"])
        .current_dir(dir.path())
        .status()
        .unwrap();
    Command::new("git")
        .args(["config", "user.name", "Verum Studio Test"])
        .current_dir(dir.path())
        .status()
        .unwrap();

    std::fs::write(dir.path().join("demo.vr"), "fn main() {}\n").unwrap();
    let studio = test_studio(dir.path());

    // Negative control: empty commit message must be refused.
    assert!(
        studio
            .call("workspace.git_commit", json!({"message": "   "}))
            .await
            .is_err()
    );

    // Stage -> verify staged -> unstage -> re-stage -> commit.
    let staged = studio
        .call("workspace.git_stage", json!({"path": "demo.vr"}))
        .await
        .expect("stage demo.vr");
    assert_eq!(staged["staged"], true);

    let unstaged = studio
        .call("workspace.git_unstage", json!({"path": "demo.vr"}))
        .await
        .expect("unstage demo.vr");
    assert_eq!(unstaged["staged"], false);

    studio
        .call("workspace.git_stage", json!({"path": "demo.vr"}))
        .await
        .expect("re-stage demo.vr");
    let committed = studio
        .call("workspace.git_commit", json!({"message": "Initial demo"}))
        .await
        .expect("commit demo.vr");
    assert_eq!(committed["committed"], true);
}

#[tokio::test]
async fn expanded_studio_lsp_and_verum_native_methods_succeed() {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = "fn greet(x: &Int) -> Int {\n    *x + 1\n}\n";
    std::fs::write(dir.path().join("sample.vr"), source).unwrap();
    let studio = test_studio(dir.path());

    let tokens = studio
        .call(
            "language.request",
            json!({
                "path": "sample.vr",
                "source": source,
                "method": "textDocument/semanticTokens/full"
            }),
        )
        .await
        .expect("semanticTokens/full");
    assert!(tokens.get("source_hash").is_some());

    let folds = studio
        .call(
            "language.request",
            json!({
                "path": "sample.vr",
                "source": source,
                "method": "textDocument/foldingRange"
            }),
        )
        .await
        .expect("foldingRange");
    assert!(folds.get("source_hash").is_some());

    let hints = studio
        .call(
            "language.request",
            json!({
                "path": "sample.vr",
                "source": source,
                "method": "textDocument/inlayHint",
                "range": {
                    "start": {"line": 0, "character": 0},
                    "end": {"line": 2, "character": 1}
                }
            }),
        )
        .await
        .expect("inlayHint");
    assert!(hints.get("source_hash").is_some());

    let escape = studio
        .call(
            "language.request",
            json!({
                "path": "sample.vr",
                "source": source,
                "method": "verum/getEscapeAnalysis",
                "position": {"line": 0, "character": 12}
            }),
        )
        .await
        .expect("verum/getEscapeAnalysis");
    assert!(escape["result"]["markdown"].is_string());

    let profile = studio
        .call(
            "language.request",
            json!({
                "path": "sample.vr",
                "source": source,
                "method": "verum/getProfile"
            }),
        )
        .await
        .expect("verum/getProfile");
    assert!(profile.get("result").is_some());
}

#[test]
fn watcher_recovers_from_lost_changes_without_emitting_partial_paths() {
    use notify_debouncer_mini::{DebouncedEvent, DebouncedEventBatch, DebouncedEventKind};
    let root = tempfile::tempdir().unwrap();
    let hub = EventHub::new();
    let mut rx = hub.subscribe();
    let event = |name: &str| DebouncedEvent::new(root.path().join(name), DebouncedEventKind::Any);
    let batch = |count: usize| {
        let mut paths: verum_common::List<_> =
            (0..count).map(|i| event(&format!("src/f{i}.vr"))).collect();
        paths.push(event("src/f0.vr"));
        paths.push(event("target/private.vr"));
        paths.push(event(".hidden.vr"));
        DebouncedEventBatch::Events(paths.into_iter().collect())
    };
    hub.emit_watch_batch(root.path(), Ok(DebouncedEventBatch::Rescan));
    hub.emit_watch_batch(root.path(), Err(notify::Error::generic("watch lost")));
    hub.emit_watch_batch(root.path(), Ok(batch(129)));
    for _ in 0..3 {
        assert!(matches!(rx.try_recv().unwrap().event, StudioEvent::Resync));
    }
    hub.emit_watch_batch(root.path(), Ok(batch(128)));
    let StudioEvent::FilesChanged { paths } = rx.try_recv().unwrap().event else {
        panic!("a complete batch must stay incremental")
    };
    assert_eq!(paths.len(), 128);
    assert!(paths.iter().all(|path| path.starts_with("src/")));
    assert!(rx.try_recv().is_err());
}

#[tokio::test]
async fn lagged_workspace_updates_resume_after_a_single_rescan() {
    let hub = EventHub::new();
    let mut updates = hub.workspace_updates();
    for _ in 0..1024 {
        hub.emit_file_changed("src/lib.vr");
    }
    assert!(matches!(updates.recv().await, Some(StudioEvent::Resync)));
    hub.emit_debug_updated("running");
    hub.emit_file_changed("src/next.vr");
    drop(hub);
    let Some(StudioEvent::FilesChanged { paths }) = updates.recv().await else {
        panic!("watcher did not recover")
    };
    assert_eq!(paths.len(), 1);
    assert_eq!(paths[0].as_str(), "src/next.vr");
    assert!(updates.recv().await.is_none());
}
