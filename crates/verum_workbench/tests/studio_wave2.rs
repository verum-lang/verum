use serde_json::json;
use verum_workbench::{Config, Studio};

fn open_studio(dir: &std::path::Path) -> Studio {
    Studio::open(Config {
        workspace: dir.to_path_buf(),
        verum: "verum".into(),
        proof: "verum".into(),
        codex: "codex".into(),
        port: 0,
    })
    .expect("open studio")
}

#[tokio::test]
async fn wave2_proof_tactic_try_and_suggestions_are_solver_agnostic() {
    let dir = tempfile::tempdir().unwrap();
    let src = r#"module proofs;

theorem add_zero(n: Int): n + 0 == n {
    proof by auto
}
"#;
    std::fs::write(dir.path().join("proofs.vr"), src).unwrap();
    let studio = open_studio(dir.path());

    // 1. Live Proof Infoview surfaces tactic suggestions on the active cursor goal.
    let info = studio
        .call(
            "inspect.proof_infoview",
            json!({ "path": "proofs.vr", "line": 4 }),
        )
        .await
        .expect("proof infoview");
    assert_eq!(info["parsed"], true);
    let items = info["items"].as_array().unwrap();
    assert_eq!(items.len(), 1);
    let goal = &items[0]["cursor_goal"];
    assert!(goal.is_object(), "active theorem must expose cursor_goal");
    let suggested = goal["suggested_tactics"].as_array().unwrap();
    assert!(
        !suggested.is_empty(),
        "cursor_goal should include suggested_tactics"
    );
    let serialized = serde_json::to_string(&info).unwrap().to_ascii_lowercase();
    assert!(
        !serialized.contains("smt"),
        "user-facing proof infoview must never mention internal SMT vocabulary: {serialized}"
    );

    // 2. Interactive `proof.tactic_try` accepts semantic tactics and closes goal.
    let tried = studio
        .call(
            "proof.tactic_try",
            json!({
                "path": "proofs.vr",
                "theorem": "add_zero",
                "tactics": ["auto"]
            }),
        )
        .await
        .expect("proof.tactic_try");
    assert_eq!(tried["parsed"], true);
    assert_eq!(tried["theorem"], "add_zero");
    assert_eq!(tried["complete"], true);
    assert_eq!(tried["remaining_goals"], 0);
    assert_eq!(tried["steps"][0]["status"], "accepted");

    // 3. Negative control: internal solver-named tactic token is rejected cleanly.
    let rejected = studio
        .call(
            "proof.tactic_try",
            json!({
                "path": "proofs.vr",
                "theorem": "add_zero",
                "tactics": ["smt"]
            }),
        )
        .await
        .expect("proof.tactic_try negative control");
    assert_eq!(rejected["steps"][0]["status"], "rejected");
    let msg = rejected["steps"][0]["message"].as_str().unwrap().to_ascii_lowercase();
    assert!(!msg.contains("smt"), "rejection message must stay solver-agnostic: {msg}");
}

#[tokio::test]
async fn wave2_proof_infoview_computes_transitive_axioms_and_unproved_deps() {
    let dir = tempfile::tempdir().unwrap();
    let src = r#"module chain;

axiom ext_ax(x: Int): x == x;

lemma helper_lemma(x: Int): x == x {
    proof {
        have h: x == x by ext_ax;
        show x == x by sorry;
    }
}

theorem top_theorem(x: Int): x == x {
    proof {
        have h: x == x by helper_lemma;
        show x == x by auto;
    }
}

theorem clean_theorem(x: Int): x == x {
    proof by auto
}
"#;
    std::fs::write(dir.path().join("chain.vr"), src).unwrap();
    let studio = open_studio(dir.path());

    let info = studio
        .call("inspect.proof_infoview", json!({ "path": "chain.vr" }))
        .await
        .expect("proof infoview");
    let items = info["items"].as_array().unwrap();
    let top = items
        .iter()
        .find(|i| i["name"] == "top_theorem")
        .expect("top_theorem present");
    let trans = top["transitive_axioms"]
        .as_array()
        .expect("top_theorem should carry transitive_axioms");
    assert!(
        trans.iter().any(|a| a.as_str() == Some("ext_ax")),
        "expected ext_ax in transitive_axioms, got {trans:?}"
    );
    assert_eq!(
        top["has_unproved_dep"], true,
        "top_theorem depends on helper_lemma containing sorry"
    );

    let clean = items
        .iter()
        .find(|i| i["name"] == "clean_theorem")
        .expect("clean_theorem present");
    assert!(
        clean.get("transitive_axioms").is_none()
            || clean["transitive_axioms"].as_array().unwrap().is_empty()
    );
    assert_eq!(clean["has_unproved_dep"], false);
}

#[tokio::test]
async fn wave2_workspace_apply_edits_is_atomic_with_cas_and_prevalidation() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("a.vr"), "fn old_name() -> Int { 1 }\n").unwrap();
    std::fs::write(dir.path().join("b.vr"), "fn caller() -> Int { old_name() }\n").unwrap();
    let studio = open_studio(dir.path());

    let a_doc = studio
        .call("document.read", json!({ "path": "a.vr" }))
        .await
        .unwrap();
    let b_doc = studio
        .call("document.read", json!({ "path": "b.vr" }))
        .await
        .unwrap();
    let a_hash = a_doc["hash"].as_str().unwrap().to_owned();
    let b_hash = b_doc["hash"].as_str().unwrap().to_owned();

    // Negative control: stale expected hash on b.vr MUST abort before modifying a.vr.
    let err = studio
        .call(
            "workspace.apply_edits",
            json!({
                "label": "Stale batch",
                "edits": [
                    { "path": "a.vr", "source": "fn new_name() -> Int { 1 }\n", "expected": a_hash },
                    { "path": "b.vr", "source": "fn caller() -> Int { new_name() }\n", "expected": "0000000000000000000000000000000000000000000000000000000000000000" }
                ]
            }),
        )
        .await;
    assert!(err.is_err(), "stale CAS hash must fail");
    assert_eq!(
        std::fs::read_to_string(dir.path().join("a.vr")).unwrap(),
        "fn old_name() -> Int { 1 }\n",
        "a.vr must remain untouched when batch pre-validation fails"
    );

    // Positive: valid CAS hashes apply both atomically and record a checkpoint.
    let ok = studio
        .call(
            "workspace.apply_edits",
            json!({
                "label": "Rename old_name -> new_name",
                "edits": [
                    { "path": "a.vr", "source": "fn new_name() -> Int { 1 }\n", "expected": a_hash },
                    { "path": "b.vr", "source": "fn caller() -> Int { new_name() }\n", "expected": b_hash }
                ]
            }),
        )
        .await
        .expect("atomic apply_edits");
    assert_eq!(ok["count"], 2);
    assert_eq!(
        std::fs::read_to_string(dir.path().join("a.vr")).unwrap(),
        "fn new_name() -> Int { 1 }\n"
    );
    assert_eq!(
        std::fs::read_to_string(dir.path().join("b.vr")).unwrap(),
        "fn caller() -> Int { new_name() }\n"
    );

    let cps = studio.call("checkpoint.list", json!({})).await.unwrap();
    assert!(
        cps.as_array()
            .unwrap()
            .iter()
            .any(|c| c["label"] == "Rename old_name -> new_name"),
        "atomic multi-file edit must record pre-apply checkpoint"
    );
}

#[tokio::test]
async fn wave2_workspace_grep_supports_regex_whole_word_case_and_path_filter() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join("sub")).unwrap();
    std::fs::write(
        dir.path().join("alpha.vr"),
        "fn foo_123() -> Int { 1 }\nfn FooBar() -> Int { 2 }\nlet foo = 3;\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("sub/beta.vr"),
        "fn foo_999() -> Int { 9 }\nlet foo = 4;\n",
    )
    .unwrap();
    let studio = open_studio(dir.path());

    // Regex search
    let regex_res = studio
        .call(
            "workspace.grep",
            json!({ "query": r"foo_\d+", "regex": true }),
        )
        .await
        .expect("regex grep");
    assert_eq!(regex_res["matches"].as_array().unwrap().len(), 2);

    // Whole word + case sensitive
    let word_res = studio
        .call(
            "workspace.grep",
            json!({ "query": "foo", "wholeWord": true, "caseSensitive": true }),
        )
        .await
        .expect("whole word grep");
    let word_matches = word_res["matches"].as_array().unwrap();
    assert_eq!(word_matches.len(), 2);
    assert!(word_matches.iter().all(|m| m["text"].as_str().unwrap().contains("let foo")));

    // Path prefix filter
    let path_res = studio
        .call(
            "workspace.grep",
            json!({ "query": "foo", "wholeWord": true, "path": "sub" }),
        )
        .await
        .expect("path-filtered grep");
    let path_matches = path_res["matches"].as_array().unwrap();
    assert_eq!(path_matches.len(), 1);
    assert_eq!(path_matches[0]["path"], "sub/beta.vr");

    // Negative control: invalid regex returns clean error.
    let bad = studio
        .call(
            "workspace.grep",
            json!({ "query": "[unclosed(", "regex": true }),
        )
        .await;
    assert!(bad.is_err(), "invalid regex should return an error");
}

#[tokio::test]
async fn wave2_native_test_operation_plan_and_structured_summary() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("sample.vr"), "fn main() {}\n").unwrap();

    // Create a mock `verum` executable script that emits JSON test output.
    let mock_bin = dir.path().join("mock-verum.sh");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::write(
            &mock_bin,
            "#!/bin/sh\necho '{\"passed\":2,\"failed\":1,\"skipped\":0,\"tests\":[{\"name\":\"math::add\",\"status\":\"passed\",\"duration_ms\":3},{\"name\":\"math::sub\",\"status\":\"passed\",\"duration_ms\":1},{\"name\":\"math::div_zero\",\"status\":\"failed\",\"duration_ms\":2,\"message\":\"expected Err\"}]}'\nexit 1\n",
        )
        .unwrap();
        let mut perms = std::fs::metadata(&mock_bin).unwrap().permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&mock_bin, perms).unwrap();
    }

    let studio = Studio::open(Config {
        workspace: dir.path().to_path_buf(),
        verum: mock_bin.clone(),
        proof: mock_bin,
        codex: "codex".into(),
        port: 0,
    })
    .expect("open studio with mock verum");

    let plan = studio
        .call(
            "operation.plan",
            json!({ "kind": "test", "test_filter": "math" }),
        )
        .await
        .expect("test plan");
    assert_eq!(plan["kind"], "test");
    assert_eq!(plan["test_filter"], "math");

    #[cfg(unix)]
    {
        let started = studio
            .call(
                "operation.start",
                json!({ "kind": "test", "test_filter": "math", "timeout_ms": 10000 }),
            )
            .await
            .expect("start test op");
        let id = started["id"].as_str().unwrap().to_owned();
        let mut receipt = json!({});
        for _ in 0..40 {
            receipt = studio
                .call("operation.read", json!({ "id": id }))
                .await
                .unwrap();
            if receipt["status"] != "running" {
                break;
            }
            tokio::time::sleep(std::time::Duration::from_millis(25)).await;
        }
        assert_eq!(receipt["status"], "failed");
        let summary = &receipt["test_summary"];
        assert_eq!(summary["passed"], 2);
        assert_eq!(summary["failed"], 1);
        assert_eq!(summary["total"], 3);
        assert_eq!(summary["cases"].as_array().unwrap().len(), 3);
    }
}

#[tokio::test]
async fn wave2_cbgr_heatmap_walks_nested_modules_match_and_local_let() {
    let dir = tempfile::tempdir().unwrap();
    let src = r#"module outer;

module inner {
    fn inspect(x: &Int) -> Int {
        let local_ref: &Int = x;
        match *local_ref {
            0 => {
                let branch_ref: &checked Int = &checked 0;
                *branch_ref
            },
            n => n,
        }
    }
}
"#;
    std::fs::write(dir.path().join("nested.vr"), src).unwrap();
    let studio = open_studio(dir.path());

    let heatmap = studio
        .call("inspect.cbgr_heatmap", json!({ "path": "nested.vr" }))
        .await
        .expect("cbgr heatmap");
    assert_eq!(heatmap["parsed"], true);
    let refs = heatmap["refs"].as_array().unwrap();
    assert!(
        refs.len() >= 3,
        "expected >= 3 refs across nested module, local let, and match arm; got {refs:?}"
    );
    assert!(
        refs.iter().any(|r| r["tier"] == 1),
        "expected Tier 1 &checked ref inside match arm"
    );
}

#[tokio::test]
async fn wave2_lsp_snapshot_extracts_context_provide_sites() {
    let dir = tempfile::tempdir().unwrap();
    let src = r#"module di_demo;

context Database {
    fn ping() -> Int;
}

context Logger {
    fn info(msg: Text);
}

fn boot(db: Int, log: Int) {
    provide Database = db;
    provide Logger = log in {
        let _ = 1;
    };
}
"#;
    std::fs::write(dir.path().join("di_demo.vr"), src).unwrap();
    let studio = open_studio(dir.path());

    let reply = studio
        .call(
            "language.request",
            json!({ "path": "di_demo.vr", "method": "analyze" }),
        )
        .await
        .expect("language analyze");
    let provides = reply["result"]["provides"]
        .as_array()
        .expect("DocumentSnapshot.provides should be present");
    assert_eq!(provides.len(), 2, "expected 2 provide sites: {provides:?}");
    let db_site = provides
        .iter()
        .find(|p| p["context"] == "Database")
        .expect("Database provide site");
    assert_eq!(db_site["scoped"], false);
    assert_eq!(db_site["enclosing"], "boot");

    let log_site = provides
        .iter()
        .find(|p| p["context"] == "Logger")
        .expect("Logger provide site");
    assert_eq!(log_site["scoped"], true);
    assert_eq!(log_site["enclosing"], "boot");
}
