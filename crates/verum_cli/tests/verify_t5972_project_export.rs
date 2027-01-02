//! T5972 — End-to-end CLI tests for aggregated multi-file project verification exports.
//!
//! Project-wide `verum verify --export <path>` must aggregate every discovered
//! source file into one atomic JSON document with attributable totals,
//! per-file verdicts, elapsed times, errors, and timeouts instead of letting
//! each file overwrite the previous file's report.
#![cfg(feature = "verification")]

use std::fs;
use std::process::Command;

#[test]
fn t6829_lsp_output_cannot_change_a_failed_project_into_a_success() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("src");
    fs::create_dir(&src).unwrap();
    fs::write(
        src.join("quota.vr"),
        "@no_implicit_prelude\nmodule test.quota;\nfn broken(x: Int) -> Int ensures result > x { x }\n",
    )
    .unwrap();
    for (lsp, compare) in [(false, false), (true, false), (true, true)] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_verum"));
        let file = if lsp { "lsp.json" } else { "plain.json" };
        cmd.current_dir(dir.path())
            .env_remove("VERUM_LSP_MODE")
            .args(["verify", "--mode", "proof", "--export", file]);
        if lsp {
            cmd.arg("--lsp-mode");
        }
        if compare {
            cmd.arg("--compare-modes");
        }
        let output = cmd.output().unwrap();
        assert_eq!(output.status.code(), Some(105), "{output:?}");
        let data: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.path().join(file)).unwrap()).unwrap();
        if compare {
            assert_eq!(data["mode"], "compare");
            assert_eq!(data["comparison_strategy"], "proof");
            assert_eq!(data["files"][0]["runtime_check"], "type_checked");
        }
        assert_eq!(data["files_verified"], 0);
        assert_eq!(data["files_failed"], 1);
        assert_eq!(data["failed"], 1);
        assert_eq!(data["files"][0]["status"], "failed");
        let verdict = &data["files"][0]["report"]["results"][0];
        assert_eq!(verdict["status"], "failed");
        assert!(verdict["counterexample"].is_string());
        if lsp {
            let diagnostic: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(diagnostic["function"], "broken");
            assert_eq!(diagnostic["severity"], "error");
        }
    }
}

#[test]
fn project_export_preserves_failing_first_and_passing_second_modules() {
    let dir = tempfile::tempdir().unwrap();
    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();

    // Put the FAILING file alphabetically first so any overwrite bug would
    // silently replace it with the second passing file's clean report.
    fs::write(
        src_dir.join("a_fail.vr"),
        "@no_implicit_prelude\nmodule test.a_fail;\nfn broken(x: Int) -> Int ensures result > x { x }\n",
    )
    .unwrap();
    fs::write(
        src_dir.join("b_pass.vr"),
        "@no_implicit_prelude\nmodule test.b_pass;\nfn unchanged(x: Int) -> Int ensures result == x { x }\n",
    )
    .unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .env_remove("VERUM_LSP_MODE")
        .args(["verify", "--export", "project_report.json"])
        .output()
        .unwrap();

    assert_ne!(
        output.status.code(),
        Some(0),
        "project verification must fail when any module fails: {output:?}"
    );

    let bytes = fs::read(dir.path().join("project_report.json")).unwrap();
    let report: serde_json::Value = serde_json::from_slice(&bytes).unwrap();

    assert_eq!(report["mode"], "proof");
    assert_eq!(report["total_files"], 2);
    assert_eq!(report["files_verified"], 1);
    assert_eq!(report["files_failed"], 1);
    assert_eq!(report["files_skipped"], 0);
    assert_eq!(report["total_functions"], 2);
    assert_eq!(report["proved"], 1);
    assert_eq!(report["failed"], 1);
    assert_eq!(report["timeout"], 0);
    assert!(report["total_time_secs"].as_f64().unwrap() >= 0.0);

    let files = report["files"].as_array().unwrap();
    assert_eq!(files.len(), 2);

    assert!(files[0]["path"].as_str().unwrap().ends_with("a_fail.vr"));
    assert_eq!(files[0]["status"], "failed");
    assert!(files[0]["elapsed_secs"].as_f64().unwrap() >= 0.0);
    assert_eq!(files[0]["report"]["failed"], 1);
    assert_eq!(files[0]["report"]["results"][0]["function"], "broken");
    assert_eq!(files[0]["report"]["results"][0]["status"], "failed");

    assert!(files[1]["path"].as_str().unwrap().ends_with("b_pass.vr"));
    assert_eq!(files[1]["status"], "verified");
    assert!(files[1]["elapsed_secs"].as_f64().unwrap() >= 0.0);
    assert_eq!(files[1]["report"]["proved"], 1);
    assert_eq!(files[1]["report"]["results"][0]["function"], "unchanged");
    assert_eq!(files[1]["report"]["results"][0]["status"], "proved");
}

#[test]
fn project_export_preserves_timeout_verdict_and_compare_mode_and_protects_sources() {
    let dir = tempfile::tempdir().unwrap();
    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();

    let clean_source =
        "@no_implicit_prelude\nmodule test.a_plain;\nfn plain(x: Int) -> Int { x }\n";
    fs::write(src_dir.join("a_plain.vr"), clean_source).unwrap();
    fs::write(
        src_dir.join("b_contract.vr"),
        "@no_implicit_prelude\nmodule test.b_contract;\nfn id(x: Int) -> Int ensures result == x { x }\n",
    )
    .unwrap();

    // 1. `--timeout 0` triggers a deterministic timeout on `b_contract.vr` while
    //    `a_plain.vr` completes with `no_obligations`. Both must appear in JSON.
    let timeout_out = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .env_remove("VERUM_LSP_MODE")
        .args(["verify", "--timeout", "0", "--export", "timeout_report.json"])
        .output()
        .unwrap();
    assert_ne!(timeout_out.status.code(), Some(0), "{timeout_out:?}");

    let timeout_json: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.path().join("timeout_report.json")).unwrap())
            .unwrap();
    assert_eq!(timeout_json["total_files"], 2);
    assert_eq!(timeout_json["files_verified"], 1);
    assert_eq!(timeout_json["files_failed"], 1);
    assert_eq!(timeout_json["timeout"], 1);
    assert_eq!(timeout_json["no_obligations"], 1);
    let t_files = timeout_json["files"].as_array().unwrap();
    assert_eq!(t_files[0]["status"], "verified");
    assert_eq!(t_files[1]["status"], "timeout");
    assert_eq!(t_files[1]["report"]["timeout"], 1);
    assert_eq!(t_files[1]["report"]["results"][0]["status"], "timeout");

    // 2. `--compare-modes --export` also preserves all files without overwriting.
    let cmp_out = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .env_remove("VERUM_LSP_MODE")
        .args(["verify", "--compare-modes", "--export", "compare_report.json"])
        .output()
        .unwrap();
    assert_eq!(cmp_out.status.code(), Some(0), "{cmp_out:?}");
    let cmp_json: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.path().join("compare_report.json")).unwrap())
            .unwrap();
    assert_eq!(cmp_json["mode"], "compare");
    assert_eq!(cmp_json["total_files"], 2);
    assert_eq!(cmp_json["files_verified"], 2);
    assert_eq!(cmp_json["files"].as_array().unwrap().len(), 2);

    // 3. `--export` pointing at a discovered source file must be rejected without truncation.
    let reject_out = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .env_remove("VERUM_LSP_MODE")
        .args(["verify", "--export", "./src/a_plain.vr"])
        .output()
        .unwrap();
    assert!(!reject_out.status.success(), "{reject_out:?}");
    assert_eq!(
        fs::read_to_string(src_dir.join("a_plain.vr")).unwrap(),
        clean_source
    );
}

#[test]
fn project_export_records_parse_errors_without_dropping_other_files() {
    let dir = tempfile::tempdir().unwrap();
    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();

    fs::write(
        src_dir.join("a_ok.vr"),
        "@no_implicit_prelude\nmodule test.a_ok;\nfn ok(x: Int) -> Int ensures result == x { x }\n",
    )
    .unwrap();
    fs::write(
        src_dir.join("b_syntax_error.vr"),
        "@no_implicit_prelude\nmodule test.b_syntax_error;\nfn broken( -> {\n",
    )
    .unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .env_remove("VERUM_LSP_MODE")
        .args(["verify", "--export", "err_report.json"])
        .output()
        .unwrap();
    assert_ne!(output.status.code(), Some(0), "{output:?}");

    let report: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.path().join("err_report.json")).unwrap()).unwrap();
    assert_eq!(report["total_files"], 2);
    assert_eq!(report["files_verified"], 1);
    assert_eq!(report["files_failed"], 1);
    assert_eq!(report["proved"], 1);

    let files = report["files"].as_array().unwrap();
    assert_eq!(files.len(), 2);
    assert_eq!(files[0]["status"], "verified");
    assert_eq!(files[1]["status"], "error");
    assert!(files[1]["error"].as_str().is_some());
    assert!(files[1]["elapsed_secs"].as_f64().unwrap() >= 0.0);
}

#[test]
fn t6829_proof_export_preserves_selected_strategy_with_or_without_files() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("src");
    fs::create_dir(&src).unwrap();
    for mode in ["proof", "thorough", "certified"] {
        let empty = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(dir.path())
            .env_remove("VERUM_LSP_MODE")
            .args(["verify", "--mode", mode, "--export", "empty.json"])
            .output()
            .unwrap();
        assert!(empty.status.success(), "{empty:?}");
        let report: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.path().join("empty.json")).unwrap()).unwrap();
        assert_eq!(
            report,
            serde_json::json!({
                "mode": mode, "total_files": 0, "files_verified": 0, "files_failed": 0,
                "files_skipped": 0, "total_functions": 0, "proved": 0, "no_obligations": 0,
                "tactic_checked": 0, "assumed": 0, "admitted": 0, "failed": 0, "timeout": 0,
                "skipped": 0, "total_time_secs": 0.0, "files": []
            })
        );
    }
    fs::write(
        src.join("quota.vr"),
        "@no_implicit_prelude module test.quota; fn identity(x: Int) -> Int ensures result == x { x }",
    )
    .unwrap();
    for mode in ["thorough", "certified"] {
        let output = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(dir.path())
            .env_remove("VERUM_LSP_MODE")
            .args(["verify", "--mode", mode, "--export", "checked.json"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let report: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.path().join("checked.json")).unwrap()).unwrap();
        assert_eq!(report["mode"], mode);
        assert_eq!(report["files_verified"], 1);
        assert_eq!(report["files"][0]["report"]["results"][0]["status"], "proved");
        assert!(report.get("budget_status").is_none());
    }

    for (requested, strategy) in [
        ("compare", "proof"),
        ("thorough", "thorough"),
        ("certified", "certified"),
    ] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_verum"));
        cmd.current_dir(dir.path()).args([
            "verify", "--mode", requested, "--budget", "0", "--lsp-mode",
            "--export", "comparison.json",
        ]);
        if requested != "compare" {
            cmd.arg("--compare-modes");
        }
        let out = cmd.output().unwrap();
        assert_eq!(out.status.code(), Some(105), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        let report: serde_json::Value = serde_json::from_slice(
            &fs::read(dir.path().join("comparison.json")).unwrap(),
        )
        .unwrap();
        assert_eq!(report["mode"], "compare");
        assert_eq!(report["comparison_strategy"], strategy);
        assert_eq!(report["budget_status"], "exhausted");
        assert_eq!(report["files_skipped"], 1);
        assert_eq!(report["files"][0]["status"], "skipped_budget");
        assert_eq!(report["files"][0]["runtime_check"], "skipped_budget");
        assert!(report["files"][0].get("report").is_none());
    }

    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .env_remove("VERUM_LSP_MODE")
        .args([
            "verify", "--mode", "certified", "--budget", "0", "--export", "stopped.json",
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(105), "{output:?}");
    let stopped: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.path().join("stopped.json")).unwrap()).unwrap();
    assert_eq!(stopped["mode"], "certified");
    assert_eq!(stopped["budget_status"], "exhausted");
    assert_eq!(stopped["total_files"], 1);
    assert_eq!(stopped["files_skipped"], 1);
    assert_eq!(stopped["files_verified"], 0);
    assert_eq!(stopped["files_failed"], 0);
    assert_eq!(stopped["total_functions"], 0);
    assert_eq!(stopped["skipped"], 0);
    assert_eq!(
        stopped["files"],
        serde_json::json!([{
            "path": std::path::Path::new("src").join("quota.vr"),
            "status": "skipped_budget", "elapsed_secs": 0.0,
            "error": "skipped: project verification budget exhausted"
        }])
    );
}
