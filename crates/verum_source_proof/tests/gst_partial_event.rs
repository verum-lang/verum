//! GST f149e5ee, tests/test_partial_event.py::test_wide_same_value_does_not_erase_owners.
//! Check Exact on the interned event, not a host decision about its validity.
//! One observed field [0], observation [v], no decision. The host encodes IDs
//! and tables. This is not the general list theorem quickIff in Exact.lean.
#![cfg(unix)]

#[allow(dead_code)]
mod gst_support;

use std::{
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};
use verum_common::{List, Text};
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{SourceOutcome, SourceRequest, finite, sha256};

// Row-major IDs 0..255 are candidates. The extra row includes fresh ID 256
// and fifteen unused slots. An unrecognized ID must not vanish in a filter.
const ROWS: usize = 17;
const WIDTH: usize = 16;
const SLOTS: usize = ROWS * WIDTH;

fn event(retained: &[usize]) -> Text {
    let mut kept = [false; SLOTS];
    for &id in retained {
        assert!(
            !std::mem::replace(&mut kept[id], true),
            "duplicate retained ID"
        );
    }
    let mut source = Text::from("type Entry is Missing | V | W;\n");
    for (ty, n) in [("Row", ROWS), ("Col", WIDTH)] {
        write!(source, "type {ty} is D0").unwrap();
        for i in 1..n {
            write!(source, " | D{i}").unwrap();
        }
        source.push_str(";\n");
    }
    for (function, ty) in [("entry", "Entry"), ("kept", "Bool")] {
        writeln!(source, "fn {function}(r:Row,c:Col)->{ty} {{ match r {{").unwrap();
        for (r, row) in kept.chunks_exact(WIDTH).enumerate() {
            writeln!(source, "Row.D{r} => match c {{").unwrap();
            for (c, &flag) in row.iter().enumerate() {
                let literal = match function {
                    "entry" if r < 16 => "Entry.V",
                    "entry" => "Entry.Missing",
                    _ if flag => "true",
                    _ => "false",
                };
                writeln!(source, "Col.D{c} => {literal},").unwrap();
            }
            source.push_str("},\n");
        }
        source.push_str("} }\n");
    }
    source.push_str(
        r#"
fn compatible(r:Row,c:Col)->Bool {
    match entry(r,c) { Entry.Missing => false, Entry.V => true, Entry.W => false }
}
fn exact(r:Row,c:Col)->Bool ensures result {
    kept(r,c) == compatible(r,c)
}
fn no_invention(r:Row,c:Col)->Bool ensures result {
    !kept(r,c) || match entry(r,c) { Entry.Missing => false, _ => true }
}
// Independently indexed implications multiply the domain needlessly.
fn product(a:Row,b:Col,c:Row,d:Col)->Bool ensures result {
    (!compatible(a,b) || kept(a,b)) && (!kept(c,d) || compatible(c,d))
}
"#,
    );
    source
}

fn owners() -> List<usize> {
    (0..256).rev().collect()
}

fn refuted(name: &str, source: &str, id: usize) {
    let report = gst_support::check(finite::PROFILE, name, source, SourceOutcome::Rejected);
    assert_eq!(report.diagnostic.unwrap().code, "type_mismatch");
    assert_eq!(report.native.unwrap().outcome, ReplayOutcome::Rejected);
    let witness = report.counterexample.unwrap();
    assert_eq!(witness.arguments.len(), 2);
    assert_eq!(
        witness.arguments[0].as_str(),
        format!("Row[{}]", id / WIDTH)
    );
    assert_eq!(
        witness.arguments[1].as_str(),
        format!("Col[{}]", id % WIDTH)
    );
    let native = admission::replay(&serde_json::to_vec(&witness.judgment).unwrap());
    assert_eq!(native.outcome, ReplayOutcome::Accepted);
    assert_eq!(native, witness.native);
}

#[test]
fn same_output_does_not_merge_owners_or_discard_unknown_ids() {
    let mut ids = owners();
    let source = event(&ids);
    let report = gst_support::check(finite::PROFILE, "exact", &source, SourceOutcome::Verified);
    let binding = report.implementation.unwrap();
    assert_eq!(binding.input_cases, SLOTS);
    assert_eq!((binding.requires_count, binding.ensures_count), (0, 1));
    assert_eq!(binding.obligations.len(), 1);
    assert_eq!(binding.obligations[0].owner, report.source);
    let mut ty = &binding.function_type;
    for n in [ROWS, WIDTH] {
        let Term::Pi(domain, body) = ty else {
            panic!("missing owner coordinate")
        };
        assert!(matches!(domain.as_ref(), Term::Data { constructors, .. }
            if constructors.len() == n && constructors.iter().all(|c| c.fields.is_empty())));
        ty = body;
    }
    assert_eq!(*ty, finite::boolean());
    refuted(
        "exact",
        &source.replacen("Col.D0 => Entry.V", "Col.D0 => Entry.W", 1),
        0,
    );
    ids.retain(|&id| id != 117);
    refuted("exact", &event(&ids), 117);
    ids.push(256);
    // Check the second violation even though the first one still exists.
    refuted("no_invention", &event(&ids), 256);
    ids.push(117);
    refuted("exact", &event(&ids), 256);
}

#[test]
fn exceeding_the_single_induction_budget_is_not_a_refutation() {
    let input = serde_json::to_vec(&SourceRequest {
        profile: finite::PROFILE.into(),
        source: event(&owners()).as_str().into(),
        declaration: "product".into(),
    })
    .unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_verum-source-replay"))
        .arg("--supervised")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&input).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["request_sha256"], sha256(&input));
    assert_eq!(receipt["outcome"], "resource_exhausted");
    assert_eq!(receipt["diagnostic"]["code"], "finite_case_limit");
    assert_eq!(receipt["report"]["status"], "inconclusive");
    assert!(receipt["report"]["judgment"].is_null());
    assert!(receipt["report"]["native"].is_null());
    assert!(receipt["report"]["counterexample"].is_null());
}
