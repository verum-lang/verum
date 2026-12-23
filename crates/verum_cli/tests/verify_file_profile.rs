//! Check the actual FILE path, including export on an unsuccessful verdict.
#![cfg(feature = "verification")]
use std::fs;
use std::process::Command;

#[test]
fn file_profile_distinguishes_analysis_and_contract_queries_on_both_verdicts() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("sample.vr"),
        "@no_implicit_prelude module test.sample;
         fn unchanged(x: Int) -> Int ensures result == x { x }
         fn broken(x: Int) -> Int ensures result > x { x }
         fn quotient(a: Int, b: Int) -> Int { a / b }",
    )
    .unwrap();

    for (function, code, expected_status, clause) in [
        ("unchanged", 0, "proved", "ensures[0]"),
        ("broken", 105, "failed", "ensures[0]"),
        ("quotient", 105, "failed", "body obligations"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(dir.path())
            .env_remove("VERUM_LSP_MODE")
            .args([
                "verify",
                "sample.vr",
                "--function",
                function,
                "--profile-obligation",
                "--export",
                &format!("{function}.json"),
            ])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(code), "{output:?}");
        let bytes = fs::read(dir.path().join(format!("{function}.json"))).unwrap();
        let report: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(report["total_functions"], 1);
        assert_eq!(report["results"][0]["function"], function);
        assert_eq!(report["results"][0]["status"], expected_status);
        let timings = &report["timings"];
        let analysis = timings["analysis_secs"].as_f64().unwrap();
        let preparation = timings["preparation_secs"].as_f64().unwrap();
        let verification = timings["verification_secs"].as_f64().unwrap();
        let wall = report["total_time_secs"].as_f64().unwrap();
        assert!((wall - analysis - preparation - verification).abs() < 1e-8);
        assert!(
            timings["analysis_phases"]
                .as_array()
                .unwrap()
                .iter()
                .any(|p| {
                    p["name"] == "Entry type checking" && p["secs"].as_f64().unwrap() <= analysis
                })
        );
        let body = function == "quotient";
        assert_eq!(timings["contract_queries"], if body { 0 } else { 1 });
        assert_eq!(timings["body_queries"], if body { 1 } else { 0 });
        let queries = timings["contract_solver_secs"].as_f64().unwrap()
            + timings["body_solver_secs"].as_f64().unwrap();
        assert!(queries <= verification);
        assert!(
            timings["obligations"]
                .as_array()
                .unwrap()
                .iter()
                .any(|row| {
                    let elapsed = row["secs"].as_f64().unwrap();
                    row["name"] == format!("{function}.{clause}")
                        && queries <= elapsed
                        && elapsed <= verification
                })
        );
    }
}

#[test]
fn profile_export_cannot_truncate_the_verification_input() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("sample.vr");
    let source = "@no_implicit_prelude module test.sample;
        fn unchanged(x: Int) -> Int ensures result == x { x }";
    fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .env_remove("VERUM_LSP_MODE")
        .args(["verify", "sample.vr", "--export", "./sample.vr"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert_eq!(fs::read_to_string(&path).unwrap(), source);
    let diagnostics = std::str::from_utf8(&output.stderr).unwrap();
    assert!(diagnostics.contains("--export"), "{output:?}");
}
