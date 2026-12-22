//! The browser and agent share the evidence projection in this Studio route.
use serde_json::{Value, json};
use std::{fs, path::Path};
use verum_source_proof::SourceProfile;
use verum_workbench::{Config, Studio, workspace::digest};

const THEOREM: &str = "theorem identity(A: Type, x: A): A proof = x;";

fn studio(root: &Path) -> Studio {
    Studio::open(Config {
        workspace: root.into(),
        verum: "verum".into(),
        proof: "verum-source-replay".into(),
        codex: "codex".into(),
        port: 0,
    })
    .unwrap()
}

// Use the same checker and retained receipt decoding as Studio. Only these
// trusted test fixtures are evaluated in process.
fn retain(root: &Path, id: &str, started: u64, profile: SourceProfile, source: &str, name: &str) {
    let directory = root.join(".verum-studio/runs").join(id);
    fs::create_dir_all(&directory).unwrap();
    let request = json!({"profile":profile,"source":source,"declaration":name});
    let proof = verum_source_proof::replay(&serde_json::to_vec(&request).unwrap());
    assert_eq!(proof.status, "verified", "{proof:?}");
    let receipt = json!({
        "id":id,"kind":"proof","path":"original.vr","source_mode":"source",
        "source_hash":digest(source.as_bytes()),"proof_profile":profile,"declaration":name,
        "timeout_ms":10000,"executable":"verum-source-replay","status":"succeeded",
        "stdout":"","stderr":"","exit_code":0,"elapsed_ms":1,"started_unix_ms":started,
        "proof":proof,"evidence_path":directory,"termination":"done"
    });
    fs::write(
        directory.join("receipt.json"),
        serde_json::to_vec(&receipt).unwrap(),
    )
    .unwrap();
    fs::write(directory.join("source.vr"), source).unwrap();
}

async fn inspect(studio: &Studio, path: &str, source: &str) -> Value {
    let report = studio
        .call(
            "inspect.proof_infoview",
            json!({"path":path,"source":source}),
        )
        .await
        .unwrap();
    assert_eq!(report["parsed"], true, "{report}");
    report["items"][0].clone()
}

#[tokio::test]
async fn a_history_poll_retires_only_evicted_receipts_even_without_a_new_result() {
    let root = tempfile::tempdir().unwrap();
    retain(
        root.path(),
        "kept",
        1,
        SourceProfile::Logical,
        THEOREM,
        "identity",
    );
    let app = studio(root.path());
    let first = app.call("operation.list", json!({})).await.unwrap();
    let version = &first[0]["version"];
    assert!(version.is_u64());
    let known = json!({"kept":version, "gone":7, "older":9});
    let diff = app
        .call(
            "operation.list",
            json!({"known":known, "include_removed":true}),
        )
        .await
        .unwrap();
    assert_eq!(diff, json!({"changes":[], "removed":["gone","older"]}));
    let changed = app
        .call(
            "operation.list",
            json!({"known":{"kept":999}, "include_removed":true}),
        )
        .await
        .unwrap();
    assert_eq!(changed, json!({"changes":first, "removed":[]}));
    assert_eq!(
        app.call("operation.list", json!({"known":known}))
            .await
            .unwrap(),
        json!([])
    );
}

#[tokio::test]
async fn an_identical_source_in_another_file_cannot_inherit_a_proof() {
    let root = tempfile::tempdir().unwrap();
    retain(
        root.path(),
        "first",
        1,
        SourceProfile::Logical,
        THEOREM,
        "identity",
    );
    let app = studio(root.path());
    let original = inspect(&app, "original.vr", THEOREM).await;
    assert_eq!(original["verification_status"], "verified");
    assert_eq!(original["verification_receipt"], "first");
    for item in [
        inspect(&app, "copy.vr", THEOREM).await,
        inspect(&app, "original.vr", &format!("// edit\n{THEOREM}")).await,
    ] {
        assert_eq!(item["verification_status"], "unchecked");
        assert!(item.get("verification_receipt").is_none());
    }
}

#[tokio::test]
async fn a_new_attempt_supersedes_the_old_result_only_within_its_profile() {
    let root = tempfile::tempdir().unwrap();
    let source = "fn t(x:Bool)->Bool ensures result == x { x }";
    for (id, started) in [("earlier", 1), ("latest", 2)] {
        retain(root.path(), id, started, SourceProfile::Finite, source, "t");
    }
    let app = studio(root.path());
    let jobs = app.jobs.lock().await;
    let record = jobs.jobs[1].receipt.clone();
    drop(jobs);
    let view = || inspect(&app, "original.vr", source);
    assert_eq!(view().await["verification_receipt"], "latest");
    for (status, expected) in [
        ("running", "running"),
        ("exhausted", "inconclusive"),
        ("cancelled", "inconclusive"),
        ("failed", "inconclusive"),
    ] {
        let mut r = record.lock().await;
        r.status = status.into();
        r.proof = None;
        drop(r);
        let item = view().await;
        assert_eq!(item["verification_status"], expected);
        assert_eq!(item["verification_receipt"], "latest");
    }
    record.lock().await.plan.proof_profile = Some(SourceProfile::Logical);
    assert_eq!(view().await["verification_receipt"], "earlier");
    let first = app.jobs.lock().await.jobs[0].receipt.clone();
    first.lock().await.plan.source_mode = None;
    assert_eq!(view().await["verification_status"], "unchecked");
}

#[tokio::test]
async fn an_empty_domain_is_visible_without_rejecting_the_conditional_theorem() {
    let source = "fn t(x:Bool)->Bool requires x && !x ensures result { false }";
    let request = json!({"profile":SourceProfile::Finite,"source":source,"declaration":"t"});
    let report = verum_source_proof::replay_with_requires(&serde_json::to_vec(&request).unwrap());
    assert_eq!(report.status, "verified");
    let raw = serde_json::to_string(&report).unwrap();
    for (status, stdout, expected) in [
        ("failed",raw.as_str(),"saved"),
        ("succeeded",raw.as_str(),"inconclusive"),
        ("failed",&raw[..raw.len()-1],"inconclusive"),
    ] {
        let root = tempfile::tempdir().unwrap();
        retain(root.path(),"guarded",1,SourceProfile::Finite,source,"t");
        let path = root.path().join(".verum-studio/runs/guarded/receipt.json");
        let mut receipt: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        receipt["check_requires"] = json!(true);
        receipt["proof"] = json!(report);
        receipt["status"] = json!(status);
        receipt["stdout"] = json!(stdout);
        fs::write(path, serde_json::to_vec(&receipt).unwrap()).unwrap();
        let app = studio(root.path());
        let item = inspect(&app,"original.vr",source).await;
        assert_eq!(item["verification_status"], expected, "{item}");
        let history = app.call("operation.list", json!({})).await.unwrap();
        assert_eq!(history[0]["status"], "inconclusive");
        assert_eq!(history[0]["saved_requires"] == true, expected == "saved");
    }
}
