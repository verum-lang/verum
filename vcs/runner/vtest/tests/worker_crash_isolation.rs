//! Regression tests for `vtest` crash-resilient worker subprocess isolation (T0829).
//!
//! Covers:
//! 1. A worker process dying with `SIGABRT` mid-suite reports the exact crashing
//!    spec with signal number/name and stderr, respawns a fresh worker, and
//!    completes all remaining specs cleanly.
//! 2. A hanging worker that spawns a background grandchild has its entire
//!    process group killed on timeout (no orphan grandchild), reports Timeout,
//!    and respawns cleanly for subsequent specs.
//! 3. Real `vtest` CLI binary under `--isolation worker` and `--isolation process`
//!    executes specs cleanly, isolates PIDs in `process` mode, and honestly
//!    refuses unimplemented isolation modes (`directory`).

#![cfg(unix)]

use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;
use tempfile::TempDir;
use verum_common::{List, Text};
use vtest::directive::TestDirectives;
use vtest::isolation::IsolationLevel;
use vtest::{RunnerConfig, VTestRunner};

fn write_executable(dir: &TempDir, name: &str, body: &str) -> PathBuf {
    let path = dir.path().join(name);
    std::fs::write(&path, body).expect("write script");
    let mut perms = std::fs::metadata(&path).expect("metadata").permissions();
    perms.set_mode(0o755);
    std::fs::set_permissions(&path, perms).expect("chmod +x");
    path
}

fn write_spec(dir: &TempDir, name: &str, body: &str) -> TestDirectives {
    let path = dir.path().join(name);
    std::fs::write(&path, body).expect("write spec");
    TestDirectives::from_file(&path).expect("parse directives")
}

#[tokio::test]
async fn worker_sigabrt_reports_failure_and_completes_remaining_specs() {
    let tmp = TempDir::new().expect("tempdir");
    let spec1 = write_spec(
        &tmp,
        "01_pass.vr",
        "// @test: parse-pass\n// @level: L0\nfn main() {}\n",
    );
    let spec2 = write_spec(
        &tmp,
        "02_abort.vr",
        "// @test: parse-pass\n// @level: L0\nfn main() {}\n",
    );
    let spec3 = write_spec(
        &tmp,
        "03_after_abort.vr",
        "// @test: parse-pass\n// @level: L0\nfn main() {}\n",
    );

    // Fake worker speaking the vtest JSONL worker protocol:
    // - passes 01_pass.vr and 03_after_abort.vr
    // - emits glibc-style stderr and aborts with real SIGABRT on 02_abort.vr
    let worker_script = write_executable(
        &tmp,
        "fake_abort_worker.py",
        r#"#!/usr/bin/env python3
import json, os, signal, sys

PREFIX = "__VTEST_WORKER_RESPONSE__:"
for raw in sys.stdin:
    raw = raw.strip()
    if not raw:
        continue
    req = json.loads(raw)
    directives = req["directives"]
    src = directives["source_path"]
    if src.endswith("02_abort.vr"):
        sys.stderr.write("malloc(): invalid size (unsorted)\n")
        sys.stderr.flush()
        os.kill(os.getpid(), signal.SIGABRT)
    resp = {
        "result": {
            "directives": directives,
            "outcomes": [{"Pass": {"tier": "Tier0", "duration": {"secs": 0, "nanos": 1000}}}],
            "total_duration": {"secs": 0, "nanos": 1000},
        },
        "rss_bytes": 1024 * 1024,
        "worker_pid": os.getpid(),
    }
    sys.stdout.write("\n" + PREFIX + json.dumps(resp) + "\n")
    sys.stdout.flush()
"#,
    );

    let inflight = tmp.path().join("inflight.log");
    // SAFETY: isolated temp path for this test run.
    unsafe { std::env::set_var("VTEST_INFLIGHT", &inflight) };

    let mut cfg = RunnerConfig::default();
    cfg.parallel = 1;
    cfg.show_progress = false;
    cfg.isolation = IsolationLevel::Worker;
    cfg.worker_program = Some(worker_script);
    cfg.worker_args = List::from(vec![Text::from("--worker-mode")]);

    let runner = VTestRunner::new(cfg);
    let (results, summary) = runner
        .run_tests(List::from(vec![spec1, spec2, spec3]))
        .await
        .expect("worker pool must complete suite even after SIGABRT");

    unsafe { std::env::remove_var("VTEST_INFLIGHT") };

    assert!(!inflight.exists(), "normal completion removes inflight log");
    assert_eq!(summary.total, 3);
    assert_eq!(summary.passed, 2);
    assert_eq!(summary.failed, 1);
    assert_eq!(results.len(), 3);

    let pass1 = results
        .iter()
        .find(|r| r.directives.source_path.ends_with("01_pass.vr"))
        .expect("spec 1 present");
    assert!(pass1.all_pass(), "spec 1 must pass");

    let aborted = results
        .iter()
        .find(|r| r.directives.source_path.ends_with("02_abort.vr"))
        .expect("spec 2 present");
    assert!(!aborted.all_pass(), "spec 2 must fail on SIGABRT");
    let reasons = aborted.failure_reasons();
    assert!(!reasons.is_empty());
    let reason = reasons[0].as_str();
    assert!(
        reason.contains("SIGABRT") && reason.contains("signal 6"),
        "crash failure must name signal 6 (SIGABRT): {reason}"
    );
    assert!(
        reason.contains("malloc(): invalid size (unsorted)"),
        "crash failure must preserve worker stderr: {reason}"
    );

    let pass3 = results
        .iter()
        .find(|r| r.directives.source_path.ends_with("03_after_abort.vr"))
        .expect("spec 3 present after respawn");
    assert!(
        pass3.all_pass(),
        "spec 3 must pass on freshly respawned worker"
    );
}

#[tokio::test]
async fn worker_timeout_kills_process_group_and_respawns() {
    let tmp = TempDir::new().expect("tempdir");
    let grandchild_pid_file = tmp.path().join("grandchild.pid");

    let spec_hang = write_spec(
        &tmp,
        "01_hang.vr",
        "// @test: parse-pass\n// @level: L0\n// @timeout: 350\nfn main() {}\n",
    );
    let spec_ok = write_spec(
        &tmp,
        "02_ok.vr",
        "// @test: parse-pass\n// @level: L0\nfn main() {}\n",
    );

    let script_body = format!(
        r#"#!/usr/bin/env python3
import json, os, subprocess, sys, time

PREFIX = "__VTEST_WORKER_RESPONSE__:"
PID_FILE = {pid_file:?}
for raw in sys.stdin:
    raw = raw.strip()
    if not raw:
        continue
    req = json.loads(raw)
    directives = req["directives"]
    src = directives["source_path"]
    if src.endswith("01_hang.vr"):
        child = subprocess.Popen(["sleep", "60"])
        with open(PID_FILE, "w") as f:
            f.write(str(child.pid))
        time.sleep(60)
    resp = {{
        "result": {{
            "directives": directives,
            "outcomes": [{{"Pass": {{"tier": "Tier0", "duration": {{"secs": 0, "nanos": 1000}}}}}}],
            "total_duration": {{"secs": 0, "nanos": 1000}},
        }},
        "rss_bytes": 1024 * 1024,
        "worker_pid": os.getpid(),
    }}
    sys.stdout.write("\n" + PREFIX + json.dumps(resp) + "\n")
    sys.stdout.flush()
"#,
        pid_file = grandchild_pid_file.to_string_lossy().to_string()
    );
    let worker_script = write_executable(&tmp, "fake_hang_worker.py", &script_body);

    let mut cfg = RunnerConfig::default();
    cfg.parallel = 1;
    cfg.show_progress = false;
    cfg.isolation = IsolationLevel::Worker;
    cfg.worker_program = Some(worker_script);
    cfg.worker_args = List::from(vec![Text::from("--worker-mode")]);
    cfg.worker_timeout_grace_ms = 250;

    let runner = VTestRunner::new(cfg);
    let (results, summary) = runner
        .run_tests(List::from(vec![spec_hang, spec_ok]))
        .await
        .expect("worker pool must recover after timeout");

    assert_eq!(summary.total, 2);
    assert_eq!(summary.passed, 1);
    assert_eq!(summary.failed, 1);

    let hang_res = results
        .iter()
        .find(|r| r.directives.source_path.ends_with("01_hang.vr"))
        .expect("hang spec present");
    assert!(!hang_res.all_pass());
    let reason = hang_res.failure_reasons()[0].as_str().to_string();
    assert!(
        reason.contains("timed out") && reason.contains("process group killed"),
        "expected timeout reason: {reason}"
    );

    let ok_res = results
        .iter()
        .find(|r| r.directives.source_path.ends_with("02_ok.vr"))
        .expect("ok spec present");
    assert!(ok_res.all_pass(), "spec after timeout must pass on respawned worker");

    // Verify grandchild `sleep 60` was killed with the worker process group.
    let pid_text = std::fs::read_to_string(&grandchild_pid_file)
        .expect("grandchild pid written before timeout");
    let grandchild_pid: i32 = pid_text.trim().parse().expect("numeric pid");
    tokio::time::sleep(Duration::from_millis(150)).await;
    // SAFETY: kill(pid, 0) checks liveness without sending a signal.
    let alive = unsafe { libc::kill(grandchild_pid, 0) == 0 };
    if alive {
        // Clean up before failing assertion so no orphan remains.
        unsafe { libc::kill(grandchild_pid, libc::SIGKILL) };
        panic!("grandchild pid {grandchild_pid} survived worker process-group timeout kill");
    }
}

#[tokio::test]
async fn isolation_process_mode_uses_fresh_worker_pid_per_spec_and_real_vtest_cli() {
    let tmp = TempDir::new().expect("tempdir");
    let pid_log = tmp.path().join("pids.log");

    let spec1 = write_spec(
        &tmp,
        "a_process.vr",
        "// @test: parse-pass\n// @level: L0\n// @isolation: process\nfn main() {}\n",
    );
    let spec2 = write_spec(
        &tmp,
        "b_process.vr",
        "// @test: parse-pass\n// @level: L0\n// @isolation: process\nfn main() {}\n",
    );

    let script_body = format!(
        r#"#!/usr/bin/env python3
import json, os, sys

PREFIX = "__VTEST_WORKER_RESPONSE__:"
PID_LOG = {pid_log:?}
for raw in sys.stdin:
    raw = raw.strip()
    if not raw:
        continue
    req = json.loads(raw)
    directives = req["directives"]
    with open(PID_LOG, "a") as f:
        f.write(f"{{os.getpid()}}\n")
    resp = {{
        "result": {{
            "directives": directives,
            "outcomes": [{{"Pass": {{"tier": "Tier0", "duration": {{"secs": 0, "nanos": 1000}}}}}}],
            "total_duration": {{"secs": 0, "nanos": 1000}},
        }},
        "rss_bytes": 1024 * 1024,
        "worker_pid": os.getpid(),
    }}
    sys.stdout.write("\n" + PREFIX + json.dumps(resp) + "\n")
    sys.stdout.flush()
"#,
        pid_log = pid_log.to_string_lossy().to_string()
    );
    let worker_script = write_executable(&tmp, "pid_worker.py", &script_body);

    let mut cfg = RunnerConfig::default();
    cfg.parallel = 1;
    cfg.show_progress = false;
    cfg.isolation = IsolationLevel::Process;
    cfg.worker_program = Some(worker_script);
    cfg.worker_args = List::from(vec![Text::from("--worker-mode")]);

    let runner = VTestRunner::new(cfg);
    let (_results, summary) = runner
        .run_tests(List::from(vec![spec1, spec2]))
        .await
        .expect("process mode runs cleanly");
    assert_eq!(summary.passed, 2);

    let pids: Vec<String> = std::fs::read_to_string(&pid_log)
        .expect("pid log written")
        .lines()
        .map(str::to_string)
        .collect();
    assert_eq!(pids.len(), 2);
    assert_ne!(
        pids[0], pids[1],
        "process isolation must spawn a distinct OS process per spec"
    );

    // End-to-end check against the real compiled `vtest` binary:
    // 1. `--isolation worker` and `--isolation process` both succeed on real specs.
    // 2. `--isolation directory` is honestly refused.
    let vtest_bin = env!("CARGO_BIN_EXE_vtest");
    for mode in ["worker", "process"] {
        let out = Command::new(vtest_bin)
            .args([
                "run",
                "--isolation",
                mode,
                "--parallel",
                "1",
                "--summary-only",
            ])
            .arg(tmp.path())
            .output()
            .expect("invoke vtest binary");
        assert!(
            out.status.success(),
            "vtest --isolation {mode} failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let refused = Command::new(vtest_bin)
        .args(["run", "--isolation", "directory"])
        .arg(tmp.path())
        .output()
        .expect("invoke vtest binary for negative control");
    assert!(
        !refused.status.success(),
        "--isolation directory must remain refused until implemented"
    );
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(
        stderr.contains("unsupported isolation level"),
        "refusal message must explain supported isolation levels: {stderr}"
    );
}
