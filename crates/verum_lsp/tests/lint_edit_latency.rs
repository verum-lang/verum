//! Exercise overlapping lint and editor traffic through the real JSON-RPC transport.
#![cfg(unix)]

use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, os::unix::fs::PermissionsExt, path::Path, time::Duration};
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufStream, DuplexStream};
use tower_lsp::{LspService, Server, lsp_types::Url};
use verum_ast::FileId;
use verum_lsp::{Backend, SemanticTokenProvider};

const A: &str = "fn alpha() -> Int { 1 }";
const B: &str = "fn beta() -> Int { 2 }";
const SAVED: &str = "fn alpha_saved() -> Int { 3 }";
const EDITED: &str = "fn alpha_edited(x: Int) -> Int { x + 4 }";

fn write_report(root: &Path, source: &str) {
    let file = |path: &str, text: &str| {
        json!({
            "path": path, "source_hash": hex::encode(Sha256::digest(text)), "parsed": true,
            "findings": [{"rule":"sample", "severity":2, "message":path, "edits":[]}]
        })
    };
    let report = json!({"schema_version":1, "files":[file("a.vr", source), file("b.vr", B)]});
    fs::write(root.join("report"), report.to_string()).unwrap();
}

struct Editor(BufStream<DuplexStream>);

impl Editor {
    async fn send(&mut self, mut message: Value) {
        message["jsonrpc"] = json!("2.0");
        let body = message.to_string();
        self.0
            .write_all(format!("Content-Length: {}\r\n\r\n{body}", body.len()).as_bytes())
            .await
            .unwrap();
        self.0.flush().await.unwrap();
    }

    async fn receive(&mut self) -> Value {
        let mut size = None;
        while let Some(line) = (&mut self.0).lines().next_line().await.unwrap() {
            if line.is_empty() {
                break;
            }
            if let Some(length) = line.strip_prefix("Content-Length: ") {
                size = Some(length.parse::<usize>().unwrap());
            }
        }
        let mut body = vec![0; size.expect("missing response header")];
        self.0.read_exact(&mut body).await.unwrap();
        serde_json::from_slice(&body).unwrap()
    }

    async fn open(&mut self, uri: &Url, source: &str) {
        self.send(json!({"method":"textDocument/didOpen","params":{
            "textDocument":{"uri":uri,"version":1,"languageId":"verum","text":source}
        }}))
        .await;
    }

    async fn change(&mut self, uri: &Url, version: i32, source: &str) {
        self.send(json!({"method":"textDocument/didChange","params":{
            "textDocument":{"uri":uri,"version":version},"contentChanges":[{"text":source}]
        }}))
        .await;
    }

    async fn configure_lint(&mut self, enabled: bool) {
        self.send(
            json!({"method":"workspace/didChangeConfiguration","params":{
                "settings":{"verum":{"lint":{"enabled":enabled}}}
            }}),
        )
        .await;
    }

    async fn expect_fresh_lint(&mut self, edited: &Url, saved: &Url) {
        loop {
            let msg = self.receive().await;
            if msg["params"]["uri"] == edited.as_str() {
                assert_eq!(msg["params"]["version"], 3, "{msg}");
                assert!(!has_lint(&msg), "late lint on an unsaved revision: {msg}");
            } else if has_lint(&msg) {
                assert_eq!(msg["params"]["uri"], saved.as_str());
                assert_eq!(msg["params"]["version"], 1);
                // Even B's unmodified source can have different findings when A changes.
                let findings = msg["params"]["diagnostics"].as_array().unwrap();
                assert!(findings.iter().any(|d| d["code"] == "sample"), "{msg}");
                assert!(findings.iter().all(|d| d["code"] != "held"), "{msg}");
                return;
            }
        }
    }
}

fn has_lint(message: &Value) -> bool {
    assert_eq!(
        message["method"], "textDocument/publishDiagnostics",
        "{message}"
    );
    message["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .any(|d| d["source"] == "verum-lint")
}

#[tokio::test]
async fn saved_documents_share_one_scan_and_typing_does_not_wait_for_it() {
    let temp = tempfile::Builder::new()
        .prefix("verum-lint-")
        .tempdir()
        .unwrap();
    let root = temp.path();
    fs::write(root.join("Verum.toml"), "").unwrap();
    fs::write(root.join("a.vr"), A).unwrap();
    fs::write(root.join("b.vr"), B).unwrap();
    let a = Url::from_file_path(root.join("a.vr")).unwrap();
    let b = Url::from_file_path(root.join("b.vr")).unwrap();
    let binary = root.join("lint-host");
    fs::write(
        &binary,
        r#"#!/bin/sh
set -eu
test "$*" = 'lint --inspect'
echo scan >> runs
if test -f hold; then
    touch started
    while test -f hold; do sleep 0.02; done
    sed 's/"sample"/"held"/g' report
else
    cat report
fi
"#,
    )
    .unwrap();
    fs::set_permissions(&binary, fs::Permissions::from_mode(0o700)).unwrap();
    write_report(root, A);

    let (service, socket) = LspService::new(Backend::new);
    let config = service.inner().config().clone();
    let (client, server) = tokio::io::duplex(65536);
    let (r, w) = tokio::io::split(server);
    let server = Server::new(r, w, socket).serve(service);
    let mut editor = Editor(BufStream::new(client));
    let interaction = async {
        editor
            .send(json!({"id":1,"method":"initialize","params":{
                "rootUri":Url::from_directory_path(root).unwrap(),
                "capabilities":{},"initializationOptions":{"lint":{"enabled":true,"binary":binary}}
            }}))
            .await;
        assert_eq!(editor.receive().await["id"], 1);
        editor.open(&a, A).await;
        while !has_lint(&editor.receive().await) {}
        editor.open(&b, B).await;
        let mut seen = verum_common::Set::new();
        while seen.len() < 2 {
            let msg = editor.receive().await;
            if has_lint(&msg) {
                assert_eq!(msg["params"]["version"], 1);
                seen.insert(serde_json::from_value::<Url>(msg["params"]["uri"].clone()).unwrap());
            }
        }
        assert!(seen.contains(&a) && seen.contains(&b));
        assert_eq!(
            fs::read_to_string(root.join("runs")).unwrap(),
            "scan\nscan\n"
        );

        // Hold the subprocess until the next revision has arrived in full.
        // A short sleep would mask a gate held across the linter's await.
        fs::write(root.join("hold"), "").unwrap();
        fs::write(root.join("a.vr"), SAVED).unwrap();
        write_report(root, SAVED);
        editor.change(&a, 2, SAVED).await;
        while !root.join("started").exists() {
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        editor.change(&a, 3, EDITED).await;
        loop {
            let msg = editor.receive().await;
            assert!(!has_lint(&msg), "{msg}");
            if msg["params"]["uri"] == a.as_str() && msg["params"]["version"] == 3 {
                break;
            }
        }
        editor
            .send(json!({"id":2,"method":"textDocument/semanticTokens/full",
                "params":{"textDocument":{"uri":a}}
            }))
            .await;
        loop {
            let msg = editor.receive().await;
            if msg["id"] == 2 {
                let expected = SemanticTokenProvider::new().compute(EDITED, FileId::new(0));
                assert_eq!(msg["result"]["data"], json!(expected)["data"]);
                assert!(!msg["result"]["data"].as_array().unwrap().is_empty());
                break;
            }
            assert!(!has_lint(&msg), "{msg}");
        }
        fs::remove_file(root.join("hold")).unwrap();
        editor.expect_fresh_lint(&a, &b).await;
        assert_eq!(
            fs::read_to_string(root.join("runs")).unwrap(),
            "scan\nscan\nscan\nscan\n"
        );

        // No document version changes here. A settings change alone must
        // invalidate a running scan, even if lint gets enabled again.
        fs::remove_file(root.join("started")).unwrap();
        fs::write(root.join("hold"), "").unwrap();
        editor.configure_lint(true).await;
        while !root.join("started").exists() {
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        editor.configure_lint(false).await;
        for _ in 0..4 {
            assert!(!has_lint(&editor.receive().await));
        }
        assert!(!config.snapshot().lint_enabled);
        fs::remove_file(root.join("hold")).unwrap();
        editor.configure_lint(true).await;
        editor.expect_fresh_lint(&a, &b).await;
        assert!(config.snapshot().lint_enabled);
        assert_eq!(
            fs::read_to_string(root.join("runs"))
                .unwrap()
                .lines()
                .count(),
            6
        );

        // A watcher notification following save and closing another tab
        // both republish compiler findings. Neither may erase B's lint.
        editor
            .send(json!({"method":"workspace/didChangeWatchedFiles","params":{
                "changes":[{"uri":b, "type":2}]
            }}))
            .await;
        editor.expect_fresh_lint(&a, &b).await;
        editor
            .send(json!({"method":"textDocument/didClose","params":{
                "textDocument":{"uri":a}
            }}))
            .await;
        editor.expect_fresh_lint(&a, &b).await;
        assert_eq!(
            fs::read_to_string(root.join("runs"))
                .unwrap()
                .lines()
                .count(),
            8
        );
    };
    tokio::time::timeout(Duration::from_secs(15), async {
        tokio::select! { _ = server => panic!("server exited early"), _ = interaction => {} }
    })
    .await
    .expect("typing and semantic tokens must progress before the held linter is released");
}

/// tower-lsp polls at most four handlers. The edit and three semantic readers
/// used to occupy all four until the quiet interval had elapsed.
#[tokio::test(start_paused = true)]
async fn token_requests_pass_three_analysis_readers_during_the_quiet_interval() {
    for navigation in [false, true] {
        tokens_during_analysis(navigation).await;
    }
}

async fn tokens_during_analysis(navigation: bool) {
    let temp = tempfile::Builder::new()
        .prefix("verum-slot-")
        .tempdir()
        .unwrap();
    let root = temp.path();
    fs::write(root.join("Verum.toml"), "").unwrap();
    fs::write(root.join("a.vr"), A).unwrap();
    let uri = Url::from_file_path(root.join("a.vr")).unwrap();
    let (service, socket) = LspService::new(Backend::new);
    let (client, server) = tokio::io::duplex(65536);
    let (r, w) = tokio::io::split(server);
    let server = Server::new(r, w, socket).serve(service);
    let mut editor = Editor(BufStream::new(client));
    let interaction = async {
        editor
            .send(json!({"id":1,"method":"initialize","params":{
                "rootUri":Url::from_directory_path(root).unwrap(),
                "capabilities":{},"initializationOptions":{"lint":{"enabled":false}}
            }}))
            .await;
        assert_eq!(editor.receive().await["id"], 1);
        editor.open(&uri, A).await;
        assert_eq!(editor.receive().await["params"]["version"], 1);
        let start = tokio::time::Instant::now();
        editor.change(&uri, 2, EDITED).await;
        let doc = json!({"uri": uri});
        let pos = json!({"line":0,"character":3});
        if navigation {
            for (id, method) in [(2, "completion"), (3, "hover"), (4, "definition")] {
                editor
                    .send(json!({"id":id,"method":format!("textDocument/{method}"),
                        "params":{"textDocument":doc, "position":pos}
                    }))
                    .await;
            }
        } else {
            editor
            .send(
                json!({"id":2,"method":"textDocument/documentLink","params":{"textDocument":doc}}),
            )
            .await;
            editor
                .send(
                    json!({"id":3,"method":"textDocument/signatureHelp","params":{
                        "textDocument":doc, "position":pos
                    }}),
                )
                .await;
            editor
            .send(json!({"id":4,"method":"textDocument/codeAction","params":{
                "textDocument":doc, "range":{"start":pos,"end":pos}, "context":{"diagnostics":[]}
            }}))
            .await;
        }
        editor
            .send(
                json!({"id":5,"method":"textDocument/semanticTokens/full","params":{
                    "textDocument":doc
                }}),
            )
            .await;
        let reply = editor.receive().await;
        assert_eq!(reply["id"], 5, "{reply}");
        assert_eq!(tokio::time::Instant::now(), start);
        let expected = SemanticTokenProvider::new().compute(EDITED, FileId::new(0));
        assert_eq!(reply["result"]["data"], json!(expected)["data"]);
        let mut replies = verum_common::Set::new();
        let mut published = false;
        while replies.len() < 3 || !published {
            let msg = editor.receive().await;
            assert!(msg.get("error").is_none(), "{msg}");
            if let Some(id) = msg["id"].as_u64() {
                assert!((2..=4).contains(&id) && replies.insert(id));
            } else {
                assert_eq!(msg["method"], "textDocument/publishDiagnostics");
                assert_eq!(msg["params"]["version"], 2);
                published = true;
            }
        }
    };
    tokio::time::timeout(Duration::from_secs(8), async {
        tokio::select! { _ = server => panic!("server exited early"), _ = interaction => {} }
    })
    .await
    .unwrap();
}
