//! T6049 — End-to-end CLI verification tests for callee postcondition soundness.
//!
//! A caller (filtered via `--function` or verified in whole-file mode) must
//! NEVER consume a sibling callee's `ensures` postcondition unless that callee
//! has an actual body whose contract was independently proved first.
#![cfg(feature = "verification")]

use std::fs;
use std::process::Command;

fn run_verify_file(dir: &std::path::Path, file: &str, args: &[&str]) -> (Option<i32>, serde_json::Value, String) {
    let export_name = format!(
        "report_{}.json",
        args.join("_")
            .replace(['-', '/', '.', ' '], "_")
    );
    let export_path = dir.join(&export_name);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_verum"));
    cmd.current_dir(dir)
        .env_remove("VERUM_LSP_MODE")
        .arg("verify")
        .arg(file)
        .args(args)
        .arg("--export")
        .arg(&export_name);
    let output = cmd.output().expect("failed to execute verum verify");
    let combined = format!(
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let bytes = fs::read(&export_path)
        .unwrap_or_else(|e| panic!("missing export {export_name}: {e}\n{combined}"));
    let report: serde_json::Value = serde_json::from_slice(&bytes)
        .unwrap_or_else(|e| panic!("invalid json in {export_name}: {e}\n{combined}"));
    (output.status.code(), report, combined)
}

fn status_of<'a>(report: &'a serde_json::Value, name: &str) -> &'a str {
    report["results"]
        .as_array()
        .expect("results array")
        .iter()
        .find(|row| row["function"] == name)
        .unwrap_or_else(|| panic!("missing result for {name} in {report}"))["status"]
        .as_str()
        .expect("status string")
}

#[test]
fn filtered_and_whole_file_caller_reject_invalid_callee_in_forward_and_reverse_order() {
    let dir = tempfile::tempdir().unwrap();

    let forward = r#"
@no_implicit_prelude
module test.t6049_forward;

fn spoof(x: Int) -> Int ensures result == 1 { 0 }
fn caller() -> Int {
    let v = spoof(0);
    1 / v
}
"#;
    let reverse = r#"
@no_implicit_prelude
module test.t6049_reverse;

fn caller() -> Int {
    let v = spoof(0);
    1 / v
}
fn spoof(x: Int) -> Int ensures result == 1 { 0 }
"#;

    for (filename, source) in [("forward.vr", forward), ("reverse.vr", reverse)] {
        fs::write(dir.path().join(filename), source).unwrap();

        // Filtered verification (`--function caller`) must reject `caller`.
        let (code, filtered, log) = run_verify_file(dir.path(), filename, &["--function", "caller"]);
        assert_eq!(code, Some(105), "{filename} --function caller:\n{log}");
        assert_eq!(filtered["total_functions"], 1, "{filename}:\n{filtered}");
        assert_eq!(status_of(&filtered, "caller"), "failed", "{filename}:\n{filtered}");

        // Whole-file verification must reject BOTH `spoof` and `caller`.
        let (code, whole, log) = run_verify_file(dir.path(), filename, &[]);
        assert_eq!(code, Some(105), "{filename} whole-file:\n{log}");
        assert_eq!(status_of(&whole, "spoof"), "failed", "{filename}:\n{whole}");
        assert_eq!(status_of(&whole, "caller"), "failed", "{filename}:\n{whole}");
    }
}

#[test]
fn filtered_and_whole_file_caller_reject_mutual_cycle_bodyless_and_attribute_ensures() {
    let dir = tempfile::tempdir().unwrap();

    // 1. Mutual cycle: neither `a` nor `b` can bootstrap the other's false postcondition.
    let cycle = r#"
@no_implicit_prelude
module test.t6049_cycle;

fn a(x: Int) -> Int ensures result == 1 {
    let v = b(x);
    1 / v
}
fn b(x: Int) -> Int ensures result == 1 {
    let v = a(x);
    1 / v
}
fn caller() -> Int {
    let v = a(0);
    1 / v
}
"#;
    fs::write(dir.path().join("cycle.vr"), cycle).unwrap();
    let (code, filtered, log) = run_verify_file(dir.path(), "cycle.vr", &["--function", "caller"]);
    assert_eq!(code, Some(105), "cycle --function caller:\n{log}");
    assert_ne!(status_of(&filtered, "caller"), "proved", "{filtered}");

    let (code, whole, log) = run_verify_file(dir.path(), "cycle.vr", &[]);
    assert_eq!(code, Some(105), "cycle whole-file:\n{log}");
    assert_ne!(status_of(&whole, "a"), "proved", "{whole}");
    assert_ne!(status_of(&whole, "b"), "proved", "{whole}");
    assert_ne!(status_of(&whole, "caller"), "proved", "{whole}");

    // 2. Bodyless / unavailable dependency cannot grant an unverified postcondition.
    let bodyless = r#"
@no_implicit_prelude
module test.t6049_bodyless;

fn external_one(x: Int) -> Int ensures result == 1;
fn caller() -> Int {
    let v = external_one(0);
    1 / v
}
"#;
    fs::write(dir.path().join("bodyless.vr"), bodyless).unwrap();
    let (code, filtered, log) = run_verify_file(dir.path(), "bodyless.vr", &["--function", "caller"]);
    assert_eq!(code, Some(105), "bodyless --function caller:\n{log}");
    assert_eq!(status_of(&filtered, "caller"), "failed", "{filtered}");

    // 3. Unchecked `@ensures(...)` attribute must never be promoted into a proved postcondition.
    let attr_bypass = r#"
@no_implicit_prelude
module test.t6049_attr;

@ensures(result == 1)
fn attr_spoof(x: Int) -> Int { 0 }
fn caller() -> Int {
    let v = attr_spoof(0);
    1 / v
}
"#;
    fs::write(dir.path().join("attr_bypass.vr"), attr_bypass).unwrap();
    let (code, filtered, log) = run_verify_file(dir.path(), "attr_bypass.vr", &["--function", "caller"]);
    assert_eq!(code, Some(105), "attr_bypass --function caller:\n{log}");
    assert_eq!(status_of(&filtered, "caller"), "failed", "{filtered}");

    let (code, whole, log) = run_verify_file(dir.path(), "attr_bypass.vr", &[]);
    assert_eq!(code, Some(105), "attr_bypass whole-file:\n{log}");
    assert_eq!(status_of(&whole, "caller"), "failed", "{whole}");
}

#[test]
fn valid_independently_proved_callee_enables_caller_in_both_orders_and_modes() {
    let dir = tempfile::tempdir().unwrap();

    let forward = r#"
@no_implicit_prelude
module test.t6049_ok_fwd;

fn one(x: Int) -> Int ensures result == 1 { 1 }
fn caller() -> Int {
    let v = one(0);
    1 / v
}
"#;
    let reverse = r#"
@no_implicit_prelude
module test.t6049_ok_rev;

fn caller() -> Int {
    let v = one(0);
    1 / v
}
fn one(x: Int) -> Int ensures result == 1 { 1 }
"#;

    for (filename, source) in [("ok_fwd.vr", forward), ("ok_rev.vr", reverse)] {
        fs::write(dir.path().join(filename), source).unwrap();

        // Filtered `--function caller` independently proves `one` first, then proves `caller`.
        let (code, filtered, log) = run_verify_file(dir.path(), filename, &["--function", "caller"]);
        assert_eq!(code, Some(0), "{filename} --function caller:\n{log}");
        assert_eq!(filtered["total_functions"], 1, "{filename}:\n{filtered}");
        assert_eq!(status_of(&filtered, "caller"), "proved", "{filename}:\n{filtered}");

        // Whole-file verification proves both `one` and `caller`.
        let (code, whole, log) = run_verify_file(dir.path(), filename, &[]);
        assert_eq!(code, Some(0), "{filename} whole-file:\n{log}");
        assert_eq!(whole["proved"], 2, "{filename}:\n{whole}");
        assert_eq!(status_of(&whole, "one"), "proved", "{filename}:\n{whole}");
        assert_eq!(status_of(&whole, "caller"), "proved", "{filename}:\n{whole}");
    }
}
