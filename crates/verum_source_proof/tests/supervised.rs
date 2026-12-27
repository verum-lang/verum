//! Exercise the external CLI and its real process limits, including recovery.
#![cfg(unix)]

use serde_json::{Value, json};
use std::{
    io::Write,
    process::{Command, Stdio},
};
use verum_common::List;
use verum_proof::{admission, process};
use verum_source_proof::{
    PROFILE, SourceRequest, WORKER_LIMITS, elaborator_identity, finite, sha256,
};

const CLI: &str = env!("CARGO_BIN_EXE_verum-source-replay");
const ID: &str = "theorem t(a:Type,x:a):a proof=x;";

fn input(profile: &str, source: &str) -> List<u8> {
    serde_json::to_vec(&SourceRequest {
        profile: profile.into(),
        source: source.into(),
        declaration: "t".into(),
    })
    .unwrap()
    .into()
}

fn invoke(command: &mut Command, input: &[u8]) -> Value {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{:?}", output.status);
    assert!(output.stdout.len() as u64 <= WORKER_LIMITS.process.output_bytes);
    serde_json::from_slice(&output.stdout).unwrap()
}

fn run(args: &[&str], raw: &[u8]) -> Value {
    invoke(Command::new(CLI).args(args), raw)
}

fn compare(raw: &[u8], requires: bool, outcome: &str) -> Value {
    let (direct, supervised) = if requires {
        (
            run(&["--check-requires"], raw),
            run(&["--supervised", "--check-requires"], raw),
        )
    } else {
        (run(&["--worker"], raw), run(&["--supervised"], raw))
    };
    assert_eq!(supervised["schema"], "verum-source-supervised/1");
    assert_eq!(supervised["check_requires"], requires);
    assert_eq!(supervised["request_sha256"], sha256(raw));
    assert_eq!(supervised["elaborator"], elaborator_identity());
    assert_eq!(supervised["checker"], admission::checker_identity());
    assert_eq!(
        supervised["outcome"], outcome,
        "{:?}",
        supervised["diagnostic"]
    );
    assert_eq!(supervised["worker"]["requested"], json!(WORKER_LIMITS));
    assert_eq!(
        supervised["worker"]["installed"],
        json!(process::effective_limits(WORKER_LIMITS.process).unwrap())
    );
    assert_eq!(supervised["report"], direct);
    assert!(direct.get("worker").is_none());
    assert!(direct["native"]["worker"].is_null());
    assert_eq!(supervised["diagnostic"], direct["diagnostic"]);
    supervised
}

#[test]
fn pi_identity_semantic_refusal_and_unsupported_are_distinct() {
    let raw = input(PROFILE, ID);
    let first = compare(&raw, false, "accepted");
    let mut spaced = raw.clone();
    spaced.push(b'\n');
    let second = compare(&spaced, false, "accepted");
    assert_ne!(first["request_sha256"], second["request_sha256"]);
    assert_eq!(first["report"], second["report"]);
    let rejected = compare(
        &input(PROFILE, &ID.replace("proof=x", "proof=a")),
        false,
        "rejected",
    );
    assert_eq!(rejected["diagnostic"]["code"], "ill_typed_source");
    let unsupported = input(
        PROFILE,
        "theorem t(a:Type,x:a):a proof { show a by assumption; }",
    );
    let unsupported = compare(&unsupported, false, "unsupported");
    assert_eq!(
        unsupported["diagnostic"]["code"],
        "unsupported_source_construct"
    );
    let other_mode = compare(&raw, true, "unsupported");
    assert_eq!(other_mode["diagnostic"]["code"], "requires_finite_profile");
}

#[test]
fn finite_check_requires_keeps_witness_empty_precondition_and_counterexample_distinct() {
    for (guard, result, outcome, evidence) in [
        ("x", "x", "accepted", "inhabited"),
        ("false", "x", "accepted", "empty"),
        ("x", "false", "rejected", "counterexample"),
    ] {
        let raw = input(
            finite::PROFILE,
            &format!("fn t(x:Bool)->Bool requires {guard} ensures result {{ {result} }}"),
        );
        let direct = compare(&raw, false, outcome);
        let checked = compare(&raw, true, outcome);
        assert_eq!(direct["report"]["judgment"], checked["report"]["judgment"]);
        let report = &checked["report"];
        let secondary = if outcome == "rejected" {
            assert_eq!(checked["diagnostic"]["code"], "type_mismatch");
            assert!(direct["report"].get("counterexample").is_none());
            &report["counterexample"]
        } else {
            let proof = &report["implementation"]["requires_evidence"];
            assert_eq!(proof["status"], evidence);
            proof
        };
        assert!(secondary["native"]["worker"].is_null());
        assert_eq!(secondary["native"]["accepted"], true);
        let judgment = serde_json::to_vec(&secondary["judgment"]).unwrap();
        assert!(admission::replay(&judgment).accepted);
    }
}

#[test]
fn strict_input_boundary_applies_before_launch_without_hashing_a_prefix() {
    let mut at_limit = input(PROFILE, ID);
    at_limit.extend(std::iter::repeat_n(
        b' ',
        WORKER_LIMITS.admission.max_bytes - at_limit.len(),
    ));
    let good = run(&["--supervised"], &at_limit);
    assert_eq!(good["outcome"], "accepted");
    at_limit.push(b' ');
    let oversized = run(&["--supervised"], &at_limit);
    assert_eq!(oversized["outcome"], "resource_exhausted");
    assert_eq!(oversized["diagnostic"]["code"], "byte_limit");
    assert!(oversized["request_sha256"].is_null());
    assert!(oversized["report"].is_null() && oversized["worker"]["installed"].is_null());
    let mut request: Value = serde_json::from_slice(&input(PROFILE, ID)).unwrap();
    request["limits"] = json!(WORKER_LIMITS);
    let malformed = run(&["--supervised"], &serde_json::to_vec(&request).unwrap());
    assert_eq!(malformed["outcome"], "rejected");
    assert_eq!(malformed["diagnostic"]["code"], "invalid_source_request");
    assert!(malformed["worker"]["installed"].is_null());
    let other = run(&["--supervised"], &input("verum-source-pi-id/2", ID));
    assert_eq!(other["outcome"], "unsupported");
    assert_eq!(other["diagnostic"]["code"], "unsupported_profile");
    assert!(other["worker"]["installed"].is_null());
}

#[test]
fn inherited_output_limit_and_next_launch_with_source_budget() {
    let raw = input(
        finite::PROFILE,
        "fn t(a:Bool,b:Bool,c:Bool,d:Bool,e:Bool,f:Bool)->Bool ensures result { a || !a }",
    );
    // Lower RLIMIT_FSIZE only for this invocation. The receipt goes to a pipe,
    // while the supervised worker writes to its bounded temporary file.
    let restricted = |input: &[u8], requires: bool| {
        let mut command = Command::new("/bin/sh");
        command.args(["-c", "ulimit -f 8 && exec \"$0\" --supervised \"$@\"", CLI]);
        if requires {
            command.arg("--check-requires");
        }
        invoke(&mut command, input)
    };
    let short = restricted(&input(PROFILE, ID), false);
    assert_eq!(short["outcome"], "accepted");
    let ceiling = short["worker"]["installed"]["output_bytes"]
        .as_u64()
        .unwrap();
    assert!(ceiling < 65536);
    let mut padded = raw.clone();
    padded.extend(std::iter::repeat_n(b' ', ceiling as usize));
    let mut oversized = raw.clone();
    oversized.extend(std::iter::repeat_n(
        b' ',
        WORKER_LIMITS.admission.max_bytes + 1 - raw.len(),
    ));
    for requires in [false, true] {
        let refused = restricted(&oversized, requires);
        assert_eq!(refused["diagnostic"]["code"], "byte_limit");
        assert!(refused["request_sha256"].is_null());
        let not_staged = restricted(&padded, requires);
        assert_eq!(not_staged["outcome"], "resource_exhausted");
        assert_eq!(not_staged["diagnostic"]["code"], "input_file_limit");
        assert_eq!(not_staged["request_sha256"], sha256(&padded));
        assert!(not_staged["worker"]["installed"].is_null());
        let cutoff = restricted(&raw, requires);
        assert_eq!(cutoff["outcome"], "resource_exhausted");
        assert_eq!(cutoff["diagnostic"]["code"], "output_limit");
        assert_eq!(cutoff["worker"]["installed"]["output_bytes"], ceiling);
        assert!(cutoff["report"].is_null());
    }
    let recovered = compare(&raw, false, "accepted");
    assert!(serde_json::to_vec(&recovered["report"]).unwrap().len() > 65536);
}

#[test]
fn parser_budget_is_not_a_mathematical_refutation() {
    let groups = 129;
    let source = format!(
        "theorem t(a:Type,x:a):a proof={}x{};",
        "(".repeat(groups),
        ")".repeat(groups)
    );
    let result = compare(&input(PROFILE, &source), false, "resource_exhausted");
    assert_eq!(result["report"]["status"], "inconclusive");
    assert_eq!(result["diagnostic"]["code"], "parser_limit");
    assert!(result["report"]["judgment"].is_null());
}
