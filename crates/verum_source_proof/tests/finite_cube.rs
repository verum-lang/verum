//! One finite contract over an 8 × 8 × 8 product, including its last constructor tuple.
use std::fmt::Write;
use std::path::Path;
use verum_common::Text;
use verum_proof::{admission::ReplayOutcome, process};
use verum_source_proof::{SourceReport, SourceRequest, WORKER_LIMITS, finite, sha256};

// Generate the complete table for addition modulo eight. The predicate is
// evaluated by the native checkers via the source worker, never by this test.
fn cyclic_composition() -> Text {
    let mut source = Text::from(
        "type Digit is D0 | D1 | D2 | D3 | D4 | D5 | D6 | D7;\n\
         fn add(a:Digit,b:Digit)->Digit { match a {\n",
    );
    for a in 0..8 {
        writeln!(source, "Digit.D{a} => match b {{").unwrap();
        for b in 0..8 {
            writeln!(source, "Digit.D{b} => Digit.D{},", (a + b) % 8).unwrap();
        }
        source.push_str("},\n");
    }
    source.push_str("} }\nfn same(a:Digit,b:Digit)->Bool { match a {\n");
    for a in 0..8 {
        writeln!(
            source,
            "Digit.D{a} => match b {{ Digit.D{a} => true, _ => false }},"
        )
        .unwrap();
    }
    source.push_str(
        "} }\nfn compose(a:Digit,b:Digit,x:Digit)->Bool ensures result {\n\
         let y = add(a,x); let z = add(b,y); let both = add(a,b);\n\
         same(z,add(both,x))\n}",
    );
    source
}

fn run(source: &str) -> SourceReport {
    let input = serde_json::to_vec(&SourceRequest {
        profile: finite::PROFILE.into(),
        source: source.into(),
        declaration: "compose".into(),
    })
    .unwrap();
    let bytes = process::run_worker_with_limits(
        Path::new(env!("CARGO_BIN_EXE_verum-source-replay")),
        "--worker",
        &input,
        WORKER_LIMITS,
    )
    .unwrap();
    let report: SourceReport = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(report.profile, finite::PROFILE);
    assert_eq!(report.source.sha256, sha256(source.as_bytes()));
    assert_eq!(report.source.declaration, "compose");
    report
}

#[test]
fn one_finite_contract_includes_the_last_of_512_inputs() {
    let source = cyclic_composition();
    let valid = run(&source);
    assert_eq!(valid.status, "verified", "{:?}", valid.diagnostic);
    assert!(valid.native.unwrap().accepted);
    let implementation = valid.implementation.unwrap();
    assert_eq!(implementation.input_cases, 512);
    assert_eq!(implementation.requires_count, 0);
    assert_eq!(implementation.ensures_count, 1);
    assert_eq!(implementation.obligations.len(), 1);
    let obligation = &implementation.obligations[0];
    assert_eq!(obligation.kind, finite::ObligationKind::FunctionContract);
    assert_eq!(obligation.owner, valid.source);
    let judgment = valid.judgment.unwrap();
    assert_eq!(judgment.statement, judgment.certificate.claimed_type);

    // The original equality still holds. Only (D7, D7, D7) falsifies the new predicate.
    let bad = source.replace(
        "same(z,add(both,x))",
        "same(z,add(both,x)) && !(same(a,Digit.D7) && same(b,Digit.D7) && same(x,Digit.D7))",
    );
    let invalid = run(&bad);
    assert_eq!(invalid.status, "rejected", "{:?}", invalid.diagnostic);
    assert!(invalid.judgment.is_none());
    assert_eq!(invalid.diagnostic.unwrap().code, "type_mismatch");
    let native = invalid.native.unwrap();
    assert_eq!(native.outcome, ReplayOutcome::Rejected);
    assert!(!native.accepted);
}
