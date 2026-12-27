//! Public module exchange. Only the test fixture may select a native executable.
#![cfg(unix)]

use serde_json::{Value, json};
use std::{
    env,
    ffi::OsStr,
    fs,
    io::Write,
    os::unix::{ffi::OsStrExt, fs::DirBuilderExt},
    path::{Path, PathBuf},
    process::{self, Command, Stdio},
};
use verum_common::{List, Maybe};
use verum_proof::admission::MAX_BYTES;
use verum_source_proof::{PROFILE, REPORT_BYTE_LIMIT, modules, sha256};

const SOURCE: &str = env!("CARGO_BIN_EXE_verum-source-replay");

struct Fixture(PathBuf);

impl Fixture {
    fn new(name: &str) -> Self {
        let path = env::temp_dir().join(format!("verum-module-cli-{}-{name}", process::id()));
        fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
        Self(path)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn request(which: &str) -> List<u8> {
    serde_json::to_vec(&json!({
        "schema": modules::REQUEST_SCHEMA,
        "profile": PROFILE,
        "root": "demo.root",
        "modules": [
            {"name":"demo.root","source":"mount demo.base.select_value as pick; public theorem choose(T:Type,x:T,y:T):T proof=pick(T,x,y);"},
            {"name":"demo.base","source":format!("public theorem select_value(T:Type,x:T,y:T):T proof={which};")}
        ]
    })).unwrap().into()
}

#[track_caller]
fn invoke(exe: &Path, pin: Maybe<&Path>, input: &[u8], expected: i32) -> Value {
    let mut cmd = Command::new(exe);
    if let Some(path) = pin {
        cmd.arg("--modules-replay").arg(path);
    } else {
        cmd.arg("--modules-review");
    }
    // A caller-provided path must not replace a missing sibling executable.
    let mut child = cmd
        .env("VERUM_NATIVE_WORKER", SOURCE)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    let result = child.wait_with_output().unwrap();
    assert_eq!(result.status.code(), Some(expected), "{result:?}");
    assert!(result.stdout.len() <= REPORT_BYTE_LIMIT);
    serde_json::from_slice(&result.stdout).unwrap()
}

#[test]
fn error_output_respects_a_zero_file_size_budget_even_on_a_pipe() {
    let result = Command::new("/bin/sh")
        .args([
            "-c",
            r#"ulimit -f 0 && exec "$0" --modules-replay /dev/null"#,
        ])
        .arg(SOURCE)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    assert!(result.stdout.is_empty());
}

#[test]
fn external_approval_binds_the_import_and_requires_the_sibling_worker() {
    let dir = Fixture::new("pair");
    let source = dir.0.join("verum-source-replay");
    fs::copy(SOURCE, &source).unwrap();
    let input = request("x");
    let proposal = invoke(&source, None, &input, 0);
    assert_eq!(proposal["schema"], "verum-module-review/1");
    assert_eq!(proposal["status"], "candidate");
    assert_eq!(proposal["request_sha256"], sha256(&input));
    assert!(proposal.get("accepted").is_none() && proposal.get("outcome").is_none());
    assert!(proposal["failure"].is_null());
    let review = &proposal["review"];
    assert_eq!(review["goal"]["schema"], "verum-module-goal/1");
    assert_eq!(review["evidence"].as_array().unwrap().len(), 2);
    let pin = dir.0.join("approved goal.json");
    fs::write(&pin, proposal.to_string()).unwrap();
    let invalid = invoke(&source, Some(&pin), &input, 1);
    assert_eq!(invalid["diagnostic"]["code"], "invalid_module_goal");

    // Simulate out-of-band approval of this fixture's exact goal.
    fs::write(&pin, review["goal"].to_string()).unwrap();
    let missing = invoke(&source, Some(&pin), &input, 1);
    assert_eq!(missing["outcome"], "inconclusive");
    assert_eq!(
        missing["failure"]["diagnostic"]["code"],
        "worker_unavailable"
    );
    let native = env::var_os("VERUM_NATIVE_WORKER").unwrap_or_else(|| {
        eprintln!("module_cli: isolated loopback via the source binary's native process worker");
        SOURCE.into()
    });
    fs::copy(native, dir.0.join("verum-proof")).unwrap();
    let receipt = invoke(&source, Some(&pin), &input, 0);
    assert_eq!(receipt["schema"], "verum-module-replay/1");
    assert_eq!(receipt["request_sha256"], sha256(&input));
    assert_eq!(receipt["outcome"], "accepted");
    assert_eq!(receipt["review"], *review);
    assert!(receipt["worker"]["installed"].is_object());
    let native = receipt["native"].as_array().unwrap();
    assert_eq!(native.len(), 2);
    for report in native {
        assert_eq!(report["outcome"], "accepted");
        assert_eq!(report["checker"], review["goal"]["checker"]);
        assert!(report["worker"]["installed"].is_object());
    }

    // Same root, signatures and closed types. The imported proof body differs.
    let changed = invoke(&source, Some(&pin), &request("y"), 1);
    assert_eq!(changed["outcome"], "inconclusive");
    assert_eq!(
        changed["failure"]["diagnostic"]["code"],
        "module_goal_mismatch"
    );
    assert_eq!(changed["failure"]["module"], "demo.base");
    assert_eq!(changed["native"], json!([]));
    let mut injected: Value = serde_json::from_slice(&input).unwrap();
    injected["goal"] = review["goal"].clone();
    let refused = invoke(&source, Some(&pin), injected.to_string().as_bytes(), 1);
    assert_eq!(refused["outcome"], "inconclusive");
    assert_eq!(refused["failure"]["outcome"], "rejected");
    assert_eq!(
        refused["failure"]["diagnostic"]["code"],
        "invalid_module_request"
    );
    assert_eq!(refused["native"], json!([]));
}

#[test]
fn strict_bounded_inputs_and_distinct_failure_envelopes() {
    let source = Path::new(SOURCE);
    let dir = Fixture::new("limits");
    let pin = dir.0.join("pin.json");
    let input = request("x");
    let mut oversized = input.clone();
    oversized.resize(MAX_BYTES + 1, b' ');
    let failed = invoke(source, None, &oversized, 1);
    assert_eq!(failed["status"], "failed");
    assert!(failed["request_sha256"].is_null() && failed["review"].is_null());
    assert_eq!(failed["failure"]["outcome"], "resource_exhausted");
    assert_eq!(failed["failure"]["diagnostic"]["code"], "byte_limit");
    let malformed = invoke(source, None, b"{}{}", 1);
    assert_eq!(malformed["request_sha256"], sha256(b"{}{}"));
    assert_eq!(
        malformed["failure"]["diagnostic"]["code"],
        "invalid_module_request"
    );
    let missing = dir.0.join(OsStr::from_bytes(b"missing-\xff"));
    let error = invoke(source, Some(&missing), &input, 1);
    assert_eq!(error["schema"], "verum-module-cli-error/1");
    assert_eq!(error["diagnostic"]["code"], "pin_unavailable");
    fs::write(&pin, oversized.as_slice()).unwrap();
    let limit = invoke(source, Some(&pin), &input, 1);
    assert_eq!(limit["outcome"], "resource_exhausted");
    assert_eq!(limit["diagnostic"]["code"], "byte_limit");
    let mut goal = invoke(source, None, &input, 0)["review"]["goal"].take();
    goal["schema"] = json!("verum-module-goal/99");
    fs::write(&pin, goal.to_string()).unwrap();
    let unsupported = invoke(source, Some(&pin), &input, 1);
    assert_eq!(unsupported["outcome"], "unsupported");
    assert_eq!(
        unsupported["diagnostic"]["code"],
        "unsupported_module_profile"
    );
}

#[test]
fn missing_pin_or_extra_arguments_are_usage_errors() {
    for args in [
        &["--modules-replay"][..],
        &["--modules-review", "pin.json"],
        &["--modules-replay", "pin.json", "extra"],
    ] {
        let result = Command::new(SOURCE).args(args).output().unwrap();
        assert_eq!(result.status.code(), Some(2));
        assert!(result.stdout.is_empty() && !result.stderr.is_empty());
    }
}
