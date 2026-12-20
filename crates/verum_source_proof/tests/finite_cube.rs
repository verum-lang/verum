//! Complete finite products checked under the ordinary source worker limits.
use std::fmt::Write;
use std::path::Path;
use verum_common::Text;
use verum_proof::{
    admission::{self, ReplayOutcome},
    process,
    proof_checker::Term,
};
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

fn run(source: &str, declaration: &str) -> SourceReport {
    let input = serde_json::to_vec(&SourceRequest {
        profile: finite::PROFILE.into(),
        source: source.into(),
        declaration: declaration.into(),
    })
    .unwrap();
    let bytes = process::run_worker_with_limits(
        Path::new(env!("CARGO_BIN_EXE_verum-source-replay")),
        "--worker",
        &input,
        WORKER_LIMITS,
    )
    .unwrap();
    // Compare the complete wire output, including implementation and proof.
    // Nested binders can exceed the default JSON decoder's wrapper depth.
    // The native checker below admits the judgment under its logical limits.
    let report = verum_source_proof::replay(&input);
    assert!(serde_json::to_vec(&report).unwrap() == bytes);
    assert_eq!(report.profile, finite::PROFILE);
    assert_eq!(report.source.sha256, sha256(source.as_bytes()));
    assert_eq!(report.source.declaration, declaration);
    report
}

#[test]
fn one_finite_contract_includes_the_last_of_512_inputs() {
    let source = cyclic_composition();
    let valid = run(&source, "compose");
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
    let invalid = run(&bad, "compose");
    assert_eq!(invalid.status, "rejected", "{:?}", invalid.diagnostic);
    assert!(invalid.judgment.is_none());
    assert_eq!(invalid.diagnostic.unwrap().code, "type_mismatch");
    let native = invalid.native.unwrap();
    assert_eq!(native.outcome, ReplayOutcome::Rejected);
    assert!(!native.accepted);
}

#[test]
fn four_rounds_check_the_complete_six_boolean_contract() {
    let source = include_str!("fixtures/finite_orbit.vr").trim_end_matches('\n');
    assert_eq!(
        sha256(source.as_bytes()),
        "8be81c90a9b8725edd1e289c9181a8f5b0d6883a835e78cd49623ea7b0d76d59"
    );
    let valid = run(source, "dev_orbit");
    assert_eq!(valid.status, "verified", "{:?}", valid.diagnostic);
    let implementation = valid.implementation.unwrap();
    assert_eq!(implementation.input_cases, 64);
    assert_eq!(implementation.requires_count, 0);
    assert_eq!(implementation.ensures_count, 1);
    assert_eq!(implementation.obligations.len(), 1);
    let mut judgment = valid.judgment.unwrap();
    assert_eq!(valid.conclusion.as_ref(), Some(&judgment.statement));
    assert_eq!(judgment.statement, judgment.certificate.claimed_type);
    let Term::Let { body, .. } = &judgment.statement else {
        panic!("expected shared predicate")
    };
    let mut goal = body.as_ref();
    for _ in 0..6 {
        let Term::Pi(domain, tail) = goal else {
            panic!("missing universal binder")
        };
        assert_eq!(**domain, finite::boolean());
        goal = tail;
    }
    assert!(matches!(goal, Term::Id { .. }));
    let replay = admission::replay(&serde_json::to_vec(&judgment).unwrap());
    assert!(replay.accepted);
    assert_eq!(valid.native.unwrap(), replay);

    // Removing the last constructor case must invalidate the same statement.
    let Term::Let { body, .. } = &mut judgment.certificate.term else {
        panic!()
    };
    let Term::Lam(_, proof) = body.as_mut() else {
        panic!()
    };
    let Term::Induct { cases, .. } = proof.as_mut() else {
        panic!()
    };
    cases.pop().unwrap();
    let missing = admission::replay(&serde_json::to_vec(&judgment).unwrap());
    assert_eq!(missing.outcome, ReplayOutcome::Rejected);
    assert_eq!(missing.diagnostic.unwrap().code, "invalid_inductive");

    let bad = source.replace("let b3 = c2!=w2", "let b3 = b2!=w2");
    let invalid = run(&bad, "dev_orbit");
    assert_eq!(invalid.status, "rejected", "{:?}", invalid.diagnostic);
    assert!(invalid.judgment.is_none());
    assert_eq!(invalid.native.unwrap().outcome, ReplayOutcome::Rejected);
    assert_eq!(invalid.diagnostic.unwrap().code, "type_mismatch");

    // A product with twice the allowed number of leaves has no verdict.
    let wide = source.replace(
        "q:Bool)->Bool",
        "q:Bool,p1:Bool,p2:Bool,p3:Bool,p4:Bool,p5:Bool,p6:Bool,p7:Bool)->Bool",
    );
    let exhausted = run(&wide, "dev_orbit");
    assert_eq!(exhausted.status, "inconclusive");
    assert!(exhausted.judgment.is_none() && exhausted.native.is_none());
    assert_eq!(exhausted.diagnostic.unwrap().code, "finite_case_limit");
}
