#[path = "../src/commands/test/event.rs"]
mod event;

use std::process::{Command, ExitStatus, Output};
use std::time::Duration;

use event::{TestResult, single_worker_result};
use serde_json::{Value, json};

fn exit_status(code: u8) -> ExitStatus {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        ExitStatus::from_raw(i32::from(code) << 8)
    }
    #[cfg(windows)]
    {
        use std::os::windows::process::ExitStatusExt;
        ExitStatus::from_raw(u32::from(code))
    }
}

fn reported(name: &str, outcome: &str) -> Value {
    json!({"event": "test", "name": name, "outcome": outcome, "duration_ms": 7})
}

fn worker(status: ExitStatus, records: &[Value]) -> Output {
    Output {
        status,
        stdout: records
            .iter()
            .map(Value::to_string)
            .collect::<Vec<_>>()
            .join("\n")
            .into_bytes(),
        stderr: b"worker diagnostic".to_vec(),
    }
}

#[test]
fn single_worker_requires_one_completed_named_test_and_successful_exit() {
    let name = "case::selected";
    let pass = reported(name, "ok");
    let other = reported("case::other", "ok");
    for records in [
        vec![],
        vec![reported(name, "ignored")],
        vec![other.clone()],
        vec![pass.clone(), other],
        vec![pass.clone(), pass.clone()],
        vec![
            pass.clone(),
            json!({"event": "test", "outcome": "ok", "duration_ms": 7}),
        ],
        vec![reported(name, "unknown")],
    ] {
        let result = single_worker_result(name, worker(exit_status(0), &records), Duration::ZERO);
        assert!(
            matches!(result, TestResult::Fail { exit_code: Some(0), stderr, .. } if stderr == "worker diagnostic")
        );
    }
    assert!(matches!(
        single_worker_result(name, worker(exit_status(0), std::slice::from_ref(&pass)), Duration::ZERO),
        TestResult::Pass { duration, .. } if duration == Duration::from_millis(7)
    ));
    assert!(matches!(
        single_worker_result(name, worker(exit_status(24), &[pass]), Duration::ZERO),
        TestResult::Fail {
            exit_code: Some(24),
            ..
        }
    ));
}

#[test]
fn native_failure_retains_the_test_status_and_both_diagnostic_streams() {
    let name = "case::native";
    let mut fail = reported(name, "failed");
    fail["exit_code"] = json!(73);
    fail["stdout"] = json!("test output");
    fail["stderr"] = json!("native diagnostic");
    fail["error"] = json!("process exited with code 73");
    let result = single_worker_result(name, worker(exit_status(102), &[fail]), Duration::ZERO);
    assert!(
        matches!(result, TestResult::Fail { exit_code: Some(73), stdout, stderr, error, .. }
        if stdout == "test output" && stderr.contains("native diagnostic") && stderr.contains("worker diagnostic") && error.contains("73"))
    );

    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        let result =
            single_worker_result(name, worker(ExitStatus::from_raw(15), &[]), Duration::ZERO);
        assert!(
            matches!(result, TestResult::Fail { signal: Some(15), exit_code: None, stderr, .. } if stderr == "worker diagnostic")
        );
    }
}

fn failed_native_pair(
    name: &str,
    source: &str,
    tier_args: &[&str],
    expected_tier: &str,
    passes: Option<&str>,
) -> [Value; 2] {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("Verum.toml"),
        "[cog]\nname=\"errors\"\nversion=\"0.1.0\"\n",
    )
    .unwrap();
    std::fs::create_dir(dir.path().join("tests")).unwrap();
    std::fs::write(dir.path().join("tests/report.vr"), source).unwrap();
    let run = |direct: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_verum"));
        command
            .current_dir(dir.path())
            .arg("test")
            .args(tier_args)
            .args([
                "--format",
                "json",
                "--test-threads",
                "1",
                "--exact",
                "--filter",
                name,
            ])
            .env_remove("VERUM_PASSES_OVERRIDE");
        if let Some(passes) = passes {
            command.env("VERUM_PASSES_OVERRIDE", passes);
        }
        if direct {
            // Match the path discovered from the subprocess's getcwd,
            // including macOS temporary directories reached through symlinks.
            #[cfg(unix)]
            let project = dir.path().canonicalize().unwrap();
            #[cfg(not(unix))]
            let project = dir.path();
            command
                .arg("--verum-test-native-file")
                .arg(project.join("tests").join("report.vr"));
        }
        let out = command.output().unwrap();
        assert!(
            out.status.code().is_some() && !out.status.success(),
            "{out:?}"
        );
        let mut events = std::str::from_utf8(&out.stdout)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap());
        let suite = events
            .next()
            .unwrap_or_else(|| panic!("No suite event: {out:?}"));
        assert_eq!(suite["event"], "suite", "{out:?}");
        assert_eq!(suite["tier"], expected_tier, "{suite}");
        assert_eq!(suite["selected"], 1, "{suite}");
        let mut events = events.filter(|entry| entry["event"] == "test");
        let event = events
            .next()
            .unwrap_or_else(|| panic!("No test event: {out:?}"));
        assert!(events.next().is_none(), "Duplicate test event: {out:?}");
        assert_eq!(event["name"], name);
        (out.status, event)
    };
    let (direct_status, direct) = run(true);
    let (_, isolated) = run(false);
    assert_eq!(isolated["error"], direct["error"]);
    assert_eq!(isolated["exit_code"], json!(direct_status.code()));
    [direct, isolated]
}

#[test]
#[serial_test::serial]
fn ordinary_aot_json_retains_the_compiler_refusal_from_its_worker() {
    for event in failed_native_pair(
        "report::test_bad_call",
        "@test\nfn test_bad_call() { let result: Int = missing_diagnostic_function(); }\n",
        &["--aot"],
        "aot",
        None,
    ) {
        assert_eq!(event["outcome"], "compile-error");
        assert!(
            event["error"]
                .as_str()
                .unwrap()
                .contains("compilation failed")
        );
        assert!(
            event["error"]
                .as_str()
                .unwrap()
                .contains("E100: unbound variable: missing_diagnostic_function"),
            "{event}"
        );
        let stderr = event["stderr"].as_str().unwrap();
        assert!(
            stderr.contains("E100") && stderr.contains("missing_diagnostic_function"),
            "{event}"
        );
    }
}

#[test]
#[serial_test::serial]
fn differential_interp_reports_the_native_pass_refusal_from_its_worker() {
    // An ill-typed test would stop at T0 and never exercise native dispatch.
    let passes = "globaldce,verum-missing-pass";
    for event in failed_native_pair(
        "report::test_passes",
        "@test\nfn test_passes() {}\n",
        &["--interp", "-Z", "test.differential=true"],
        "interpret",
        Some(passes),
    ) {
        assert_eq!(event["outcome"], "failed", "{event}");
        let error = event["error"].as_str().unwrap();
        for fragment in [
            "cross-tier disagreement: T0 PASS / T1 FAIL",
            "[T1 aot]",
            "COMPILE-ERROR",
            "LLVM optimization failed",
            passes,
        ] {
            assert!(error.contains(fragment), "missing {fragment}: {event}");
        }
    }
}
