#![cfg(unix)]
use serde_json::{Value, json};
use std::{os::unix::fs::PermissionsExt, path::Path, time::Duration};
use verum_common::List;
use verum_workbench::{jobs::Jobs, workspace::digest};

fn runner(root: &Path, body: &str) -> Jobs {
    let executable = root.join("fixture");
    std::fs::write(&executable, format!("#!/bin/sh\n{body}\n")).unwrap();
    std::fs::set_permissions(&executable, std::fs::Permissions::from_mode(0o700)).unwrap();
    Jobs {
        jobs: List::new(),
        verum: executable.clone(),
        proof: executable,
        root: root.into(),
        events: None,
    }
}
async fn done(jobs: &Jobs) -> Value {
    tokio::time::timeout(Duration::from_secs(5), async {
        loop {
            let receipts = jobs.list().await;
            if receipts[0]["status"] != "running" {
                return receipts[0].clone();
            }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
    })
    .await
    .expect("runner must settle")
}
fn start(jobs: &mut Jobs, source: &str, timeout: u64) -> Value {
    jobs.start(
        &json!({"kind":"run","path":"lesson.vr","source":source,"timeout_ms":timeout}),
        jobs.root.join("lesson.vr"),
    )
    .unwrap()
}

#[tokio::test]
async fn plans_permissions_and_receipts_describe_the_actual_child_arguments() {
    for (policy, flag) in [("source", None), ("deny-all", Some("--deny-all")), ("allow-all", Some("--allow-all"))] {
        let dir = tempfile::tempdir().unwrap();
        let mut jobs = runner(dir.path(), "printf '%s\\n' \"$@\"\ncat >/dev/null");
        let request = json!({"kind":"run","path":"lesson.vr","source":"print(42);","permissions":policy,"timeout_ms":3000});
        let plan = serde_json::to_value(jobs.plan(&request).unwrap()).unwrap();
        assert!(jobs.jobs.is_empty());
        assert!(!dir.path().join(".verum-studio").exists(), "planning must not create run evidence");
        jobs.start(&request, dir.path().join("lesson.vr")).unwrap();
        let receipt = done(&jobs).await;
        assert_eq!(receipt["status"], "succeeded", "{receipt}");
        let expected = format!("run\n--interp\n{}--stdin-filepath\n{}\n-\n--stdin-mode\nsource\n",
            flag.map(|value| format!("{value}\n")).unwrap_or_default(),
            dir.path().join("lesson.vr").display());
        assert_eq!(receipt["stdout"], expected);
        for (key, value) in plan.as_object().unwrap() {
            assert_eq!(&receipt[key], value, "{key} must be the executed plan");
        }
        let mut restored = runner(dir.path(), "exit 0");
        restored.restore().unwrap();
        assert_eq!(restored.list().await[0]["permissions"], policy);
    }
}

#[tokio::test]
async fn explicit_script_mode_is_part_of_both_run_and_check_contracts() {
    for kind in ["run", "check"] {
        let dir = tempfile::tempdir().unwrap();
        let mut jobs = runner(dir.path(), "printf '%s\\n' \"$@\"\ncat >/dev/null");
        jobs.start(&json!({"kind":kind,"path":"entry.vr","source":"let x = 3;","source_mode":"script"}), dir.path().join("entry.vr")).unwrap();
        let receipt = done(&jobs).await;
        assert_eq!(receipt["source_mode"], "script");
        let arguments = receipt["stdout"].as_str().unwrap();
        if kind == "check" {
            let snapshot = Path::new(arguments.lines().nth(1).unwrap());
            assert_eq!(snapshot.parent(), Some(dir.path()));
            assert_eq!(receipt["check_snapshot"], snapshot.file_name().unwrap().to_str().unwrap());
            let mut restored = runner(dir.path(), "exit 0");
            restored.restore().unwrap();
            assert_eq!(restored.list().await[0]["check_snapshot"], receipt["check_snapshot"]);
        } else {
            assert!(receipt.get("check_snapshot").is_none());
        }
        assert!(arguments.contains(if kind == "run" { "--stdin-mode\nscript\n" } else { "--script\n" }), "{receipt}");
    }
}

#[tokio::test]
async fn invalid_policies_and_budgets_are_rejected_before_creating_or_running_anything() {
    let dir = tempfile::tempdir().unwrap();
    let mut jobs = runner(dir.path(), "touch executed");
    let base = json!({"kind":"run","path":"lesson.vr","source":"print(42);"});
    for (key, value) in [("permissions", json!("deny-al")), ("permissions", Value::Null),
        ("permissions", json!({"allow":"*"})), ("timeout_ms", json!("1000")),
        ("timeout_ms", json!(0)), ("timeout_ms", json!(300001)), ("declaration", json!("unused"))] {
        let mut request = base.clone();
        request[key] = value;
        assert!(jobs.plan(&request).is_err(), "{request}");
        assert!(jobs.start(&request, dir.path().join("lesson.vr")).is_err(), "{request}");
    }
    for kind in ["check", "proof"] {
        let mut request = base.clone();
        request["kind"] = json!(kind);
        request["permissions"] = json!("deny-all");
        assert!(jobs.start(&request, dir.path().join("lesson.vr")).is_err());
    }
    assert!(jobs.jobs.is_empty());
    assert!(!dir.path().join(".verum-studio").exists());
    assert!(!dir.path().join("executed").exists());
}

#[tokio::test]
async fn legacy_receipts_preserve_recorded_authority_without_inventing_a_policy_or_review() {
    let dir = tempfile::tempdir().unwrap();
    let mut jobs = runner(dir.path(), "cat >/dev/null");
    start(&mut jobs, "print(42);", 1000);
    let mut receipt = done(&jobs).await;
    assert_eq!(receipt["permissions"], "source");
    receipt.as_object_mut().unwrap().remove("permissions");
    receipt.as_object_mut().unwrap().remove("declaration");
    receipt["agent"] = json!({"connection":"previous","conversation":"author","turn":"A"});
    let path = Path::new(receipt["evidence_path"].as_str().unwrap()).join("receipt.json");
    std::fs::write(path, serde_json::to_vec(&receipt).unwrap()).unwrap();
    let mut restored = runner(dir.path(), "exit 0");
    restored.restore().unwrap();
    let entries = restored.list().await;
    assert_eq!(entries[0]["permissions"], Value::Null);
    assert_eq!(entries[0]["agent"], receipt["agent"]);
}
#[tokio::test]
async fn drains_both_pipes_and_runs_an_immutable_entry_snapshot() {
    let dir = tempfile::tempdir().unwrap();
    let mut jobs = runner(
        dir.path(),
        "sleep 0.1\ncat\ndd if=/dev/zero bs=4096 count=20 2>/dev/null\ndd if=/dev/zero bs=4096 count=20 >&2 2>/dev/null",
    );
    std::fs::write(dir.path().join("lesson.vr"), "disk").unwrap();
    start(&mut jobs, "exact submitted source", 3000);
    std::fs::write(dir.path().join("lesson.vr"), "changed during execution").unwrap();
    let receipt = done(&jobs).await;
    assert_eq!(receipt["status"], "succeeded");
    assert!(
        receipt["stdout"]
            .as_str()
            .unwrap()
            .starts_with("exact submitted source")
    );
    assert!(receipt["stderr"].as_str().unwrap().len() >= 81920);
    assert_eq!(
        receipt["source_hash"],
        json!(digest(b"exact submitted source"))
    );
    let saved = Path::new(receipt["evidence_path"].as_str().unwrap());
    assert_eq!(
        std::fs::read_to_string(saved.join("source.vr")).unwrap(),
        "exact submitted source"
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&std::fs::read(saved.join("receipt.json")).unwrap())
            .unwrap(),
        receipt
    );
}
#[tokio::test]
async fn output_budget_and_deadline_are_distinct_from_success() {
    let dir = tempfile::tempdir().unwrap();
    let mut jobs = runner(dir.path(), "dd if=/dev/zero bs=4096 count=1000 2>/dev/null");
    start(&mut jobs, "bounded", 3000);
    let receipt = done(&jobs).await;
    assert_eq!(receipt["status"], "exhausted");
    assert!(receipt["stdout"].as_str().unwrap().len() <= 262144);
    let mut jobs = runner(dir.path(), "sleep 30");
    start(&mut jobs, "deadline", 60);
    assert_eq!(done(&jobs).await["status"], "exhausted");
}
#[tokio::test]
async fn cancellation_settles_even_when_a_descendant_holds_output_open() {
    let dir = tempfile::tempdir().unwrap();
    let mut jobs = runner(dir.path(), "sleep 30 &\nwait");
    let run = start(&mut jobs, "cancel", 30000);
    jobs.cancel(run["id"].as_str().unwrap()).await.unwrap();
    assert_eq!(done(&jobs).await["status"], "cancelled");
}
#[tokio::test]
async fn zero_exit_is_not_sufficient_for_a_proof() {
    let dir = tempfile::tempdir().unwrap();
    let source = "theorem identity(A: Type, x: A): A proof = x;";
    let response = json!({"status":"rejected","source":{"sha256":digest(source.as_bytes())}});
    let mut jobs = runner(
        dir.path(),
        &format!("cat >/dev/null\nprintf '%s' '{}'", response),
    );
    jobs.start(
        &json!({"kind":"proof","path":"proof.vr","source":source,"declaration":"identity"}),
        dir.path().join("proof.vr"),
    )
    .unwrap();
    assert_eq!(done(&jobs).await["status"], "inconclusive", "An incomplete refusal is not validated evidence");
    let mut jobs = runner(
        dir.path(),
        "cat >/dev/null\nprintf '%s' '{\"status\":\"verified\",\"source\":{\"sha256\":\"another-source\"}}'",
    );
    jobs.start(
        &json!({"kind":"proof","path":"proof.vr","source":source,"declaration":"identity"}),
        dir.path().join("proof.vr"),
    )
    .unwrap();
    assert_eq!(done(&jobs).await["status"], "inconclusive");
}

#[tokio::test]
async fn proof_receipts_bind_scope_declaration_and_complete_native_evidence() {
    let source = "fn t(x:Bool)->Bool ensures result == x { x }";
    let request = verum_source_proof::SourceRequest {
        profile: verum_source_proof::SourceProfile::Finite.as_str().into(),
        source: source.into(), declaration: "t".into(),
    };
    let report = serde_json::to_value(verum_source_proof::replay(&serde_json::to_vec(&request).unwrap())).unwrap();
    for mutation in ["none", "declaration", "profile", "judgment", "native"] {
        let root = tempfile::tempdir().unwrap();
        let mut response = report.clone();
        match mutation {
            "declaration" => response["source"]["declaration"] = json!("other"),
            "profile" => response["profile"] = json!(verum_source_proof::SourceProfile::Logical),
            "judgment" => response["judgment"] = Value::Null,
            "native" => response["native"]["accepted"] = json!(false),
            _ => {}
        }
        std::fs::write(root.path().join("response.json"), serde_json::to_vec(&response).unwrap()).unwrap();
        let mut jobs = runner(root.path(), "cat >/dev/null\ncat response.json");
        jobs.start(&json!({"kind":"proof","path":"proof.vr","source":source,"declaration":"t","proof_profile":request.profile}), root.path().join("proof.vr")).unwrap();
        let receipt = done(&jobs).await;
        assert_eq!(receipt["status"], if mutation == "none" { "succeeded" } else { "inconclusive" }, "{mutation}: {receipt}");
        if mutation == "none" {
            assert_eq!(receipt["proof_profile"], request.profile);
            let mut restored = runner(root.path(), "exit 0");
            restored.restore().unwrap();
            assert_eq!(restored.list().await[0]["status"], "succeeded");
            let mut tampered = receipt.clone();
            tampered["proof"]["source"]["declaration"] = json!("other");
            std::fs::write(Path::new(receipt["evidence_path"].as_str().unwrap()).join("receipt.json"), serde_json::to_vec(&tampered).unwrap()).unwrap();
            let mut restored = runner(root.path(), "exit 0");
            restored.restore().unwrap();
            assert_eq!(restored.list().await[0]["status"], "inconclusive");
        }
    }
}

#[tokio::test]
async fn complete_proof_artifacts_use_the_worker_budget_and_survive_restart() {
    let root = tempfile::tempdir().unwrap();
    let arguments = (0..8).map(|n| format!("x{n}:Bool")).collect::<Vec<_>>().join(",");
    let request = verum_source_proof::SourceRequest {
        profile: verum_source_proof::SourceProfile::Finite.as_str().into(),
        source: format!("fn t({arguments})->Bool ensures result == x0 {{ x0 }}"),
        declaration: "t".into(),
    };
    let report = verum_source_proof::replay(&serde_json::to_vec(&request).unwrap());
    assert_eq!(report.validate_for(&request), Ok(verum_source_proof::SourceOutcome::Verified));
    let bytes = serde_json::to_vec(&report).unwrap();
    assert!(bytes.len() > 256 * 1024, "Exercise a proof larger than the text stream budget");
    std::fs::write(root.path().join("response.json"), &bytes).unwrap();
    let mut jobs = runner(root.path(), "cat > received.json\ncat response.json");
    jobs.start(&json!({"kind":"proof","path":"proof.vr","source":request.source,"declaration":request.declaration,"proof_profile":request.profile}), root.path().join("proof.vr")).unwrap();
    let receipt = done(&jobs).await;
    assert_eq!(receipt["status"], "succeeded", "{}", receipt["stderr"]);
    assert_eq!(receipt["stdout"].as_str().unwrap().as_bytes(), bytes);
    let received: Value = serde_json::from_slice(&std::fs::read(root.path().join("received.json")).unwrap()).unwrap();
    assert_eq!(received, serde_json::to_value(&request).unwrap());
    let mut restored = runner(root.path(), "exit 0");
    restored.restore().unwrap();
    assert_eq!(restored.list().await[0]["status"], "succeeded");
    assert_eq!(restored.list().await[0]["proof"], serde_json::to_value(report).unwrap());
}

#[tokio::test]
async fn crashed_checker_is_inconclusive_and_cpu_exhaustion_is_not_rejection() {
    for (body, expected) in [
        ("cat >/dev/null\nexit 7", "inconclusive"),
        ("cat >/dev/null\nkill -XCPU $$", "exhausted"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let mut jobs = runner(dir.path(), body);
        jobs.start(&json!({"kind":"proof","path":"proof.vr","source":"theorem identity(A:Type,x:A):A proof=x;","declaration":"identity"}),dir.path().join("proof.vr")).unwrap();
        assert_eq!(done(&jobs).await["status"], expected);
    }
}

#[tokio::test]
async fn retained_receipts_restore_and_unchanged_output_is_not_retransmitted() {
    let dir = tempfile::tempdir().unwrap();
    let mut jobs = runner(dir.path(), "cat");
    start(&mut jobs, "exact snapshot", 3000);
    let receipt = done(&jobs).await;
    let known = json!({receipt["id"].as_str().unwrap():receipt["version"]});
    assert_eq!(jobs.changes(&known, false).await, json!([]));
    assert_eq!(
        jobs.changes(&known, true).await,
        json!({"changes": [], "removed": []})
    );
    let mut restored = runner(dir.path(), "cat");
    restored.restore().unwrap();
    assert_eq!(restored.list().await, json!([receipt]));
    let path = Path::new(receipt["evidence_path"].as_str().unwrap()).join("source.vr");
    std::fs::write(path, "tampered input").unwrap();
    let mut restored = runner(dir.path(), "cat");
    restored.restore().unwrap();
    assert_eq!(
        restored.list().await,
        json!([]),
        "Unbound retained input must not become current evidence"
    );
    assert_eq!(
        restored.changes(&known, true).await,
        json!({"changes": [], "removed": [receipt["id"]]})
    );
}

#[tokio::test]
async fn subscribe_completion_notifies_immediately_without_polling() {
    let dir = tempfile::tempdir().unwrap();
    let mut jobs = runner(dir.path(), "cat >/dev/null\nprintf 'done'");
    let id = start(&mut jobs, "fast", 3000);
    let mut rx = jobs
        .subscribe_completion(&id["id"])
        .await
        .expect("completion channel for started job");
    tokio::time::timeout(Duration::from_secs(5), rx.wait_for(|&finished| finished))
        .await
        .expect("completion watch must settle promptly")
        .expect("watch sender must remain open until terminal state");
    let receipt = jobs.read(&id["id"]).await.expect("completed receipt");
    assert_eq!(receipt.status.as_str(), "succeeded");
    assert_eq!(receipt.stdout.as_str(), "done");
}

#[tokio::test]
async fn deep_finite_orbit_proof_report_decodes_in_jobs_and_survives_receipt_reload() {
    let root = tempfile::tempdir().unwrap();
    let raw = include_str!("../../verum_source_proof/tests/fixtures/finite_orbit.vr");
    let source = raw.strip_suffix('\n').unwrap_or(raw);
    assert_eq!(
        verum_source_proof::sha256(source.as_bytes()),
        "8be81c90a9b8725edd1e289c9181a8f5b0d6883a835e78cd49623ea7b0d76d59"
    );
    let request = verum_source_proof::SourceRequest {
        profile: verum_source_proof::SourceProfile::Finite.as_str().into(),
        source: source.into(),
        declaration: "dev_orbit".into(),
    };
    let report = verum_source_proof::replay(&serde_json::to_vec(&request).unwrap());
    let bytes = serde_json::to_vec(&report).unwrap();
    assert!(
        serde_json::from_slice::<verum_source_proof::SourceReport>(&bytes).is_err(),
        "default serde_json must reject T5669 finite_orbit depth > 128"
    );
    std::fs::write(root.path().join("response.json"), &bytes).unwrap();
    let mut jobs = runner(root.path(), "cat > received.json\ncat response.json");
    jobs.start(
        &json!({
            "kind": "proof",
            "path": "finite_orbit.vr",
            "source": request.source,
            "declaration": request.declaration,
            "proof_profile": request.profile
        }),
        root.path().join("finite_orbit.vr"),
    )
    .unwrap();
    let receipt = done(&jobs).await;
    assert_eq!(receipt["status"], "succeeded", "{}", receipt["stderr"]);
    assert_eq!(receipt["stdout"].as_str().unwrap().as_bytes(), bytes);

    // Reload persisted receipt.json (> 128 JSON containers deep) across restart.
    let mut restored = runner(root.path(), "exit 0");
    restored.restore().unwrap();
    let list = restored.list().await;
    assert_eq!(
        list.as_array().unwrap().len(),
        1,
        "deep proof receipt must survive reload"
    );
    assert_eq!(list[0]["status"], "succeeded");
    assert_eq!(list[0]["proof"], serde_json::to_value(report).unwrap());
}

#[tokio::test]
async fn saved_input_results_need_an_explicit_new_worker_invocation() {
    let root = tempfile::tempdir().unwrap();
    let source = "fn t(a:Bool)->Bool requires a ensures result { a }";
    let profile = verum_source_proof::finite::PROFILE;
    let request = json!({"profile":profile,"declaration":"t","source":source});
    let report = verum_source_proof::replay_with_requires(&serde_json::to_vec(&request).unwrap());
    assert_eq!(report.status, "verified");
    std::fs::write(root.path().join("answer"), serde_json::to_vec(&report).unwrap()).unwrap();
    // This fixture checks the actual command and process count. The
    // source-worker tests exercise the binary and OS limits directly.
    let fixture = r#"
        test "$1" = "--check-requires" || exit 9
        cat >/dev/null
        printf x >>invocations
        cat answer
    "#;
    let start_check = |jobs: &mut Jobs| {
        jobs.start(&json!({"kind":"proof","path":"entry.vr","source":source,
            "declaration":"t","proof_profile":profile,"check_requires":true}),
            root.path().join("entry.vr")).unwrap()
    };
    let mut jobs = runner(root.path(),fixture);
    let first = start_check(&mut jobs);
    assert_eq!(done(&jobs).await["status"],"succeeded");
    let calls = root.path().join("invocations");
    assert_eq!(std::fs::read_to_string(&calls).unwrap(),"x");
    let mut restored = runner(root.path(),fixture);
    restored.restore().unwrap();
    let receipt = restored.list().await;
    assert_eq!(receipt[0]["status"],"inconclusive");
    assert_eq!(receipt[0]["saved_requires"],true);
    assert_eq!(receipt[0]["input_diagnostic"]["next_action"],"recheck_inputs");
    assert_eq!(std::fs::read_to_string(&calls).unwrap(),"x");
    let next = start_check(&mut restored);
    assert_ne!(first["id"],next["id"]);
    let live = tokio::time::timeout(Duration::from_secs(5), async {
        loop {
            let history = restored.list().await;
            let latest = history.as_array().unwrap().iter().find(|item|item["id"] == next["id"]).unwrap();
            if latest["status"] != "running" { return latest.clone(); }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
    }).await.expect("the explicit recheck should finish");
    assert_eq!(live["status"],"succeeded");
    assert!(live.get("saved_requires").is_none());
    assert_eq!(std::fs::read_to_string(&calls).unwrap(),"xx");
}

#[tokio::test]
async fn finite_input_diagnostics_distinguish_empty_rejected_and_resource_limits() {
    let profile = verum_source_proof::finite::PROFILE;
    for (source, status, action) in [
        ("fn t(a:Bool)->Bool requires a && !a ensures result { false }", "empty", "review_preconditions"),
        ("fn t(a:Bool)->Bool requires a ensures result { false }", "counterexample", "reproduce_input"),
        ("fn t(a:Bool,b:Bool,c:Bool,d:Bool,e:Bool,f:Bool,g:Bool,h:Bool,i:Bool,j:Bool,k:Bool,l:Bool,m:Bool)->Bool requires a ensures result { a }", "limit", "decompose_contract"),
    ] {
        let root = tempfile::tempdir().unwrap();
        let request = json!({"profile":profile,"declaration":"t","source":source});
        let report = verum_source_proof::replay_with_requires(&serde_json::to_vec(&request).unwrap());
        std::fs::write(root.path().join("answer"), serde_json::to_vec(&report).unwrap()).unwrap();
        let mut jobs = runner(root.path(), r#"test "$1" = "--check-requires" || exit 9; cat >/dev/null; cat answer"#);
        jobs.start(&json!({"kind":"proof","path":"entry.vr","source":source,
            "declaration":"t","proof_profile":profile,"check_requires":true}),
            root.path().join("entry.vr")).unwrap();
        let receipt = done(&jobs).await;
        let hint = &receipt["input_diagnostic"];
        assert_eq!(hint["status"], status, "{receipt}");
        assert_eq!(hint["next_action"], action);
        assert!(hint["span"]["start"].is_number());
        assert_eq!(receipt["status"], if status == "limit" { "inconclusive" } else { "failed" });
    }
}
