//! The two worker modes share a bounded transport and the conditional judgment.
use serde_json::Value;
use std::path::Path;
use verum_proof::{admission, process};
use verum_source_proof::{
    SourceOutcome, SourceReport, SourceRequest, WORKER_LIMITS, finite, replay_with_requires,
};

fn request(source: &str) -> SourceRequest {
    SourceRequest {
        profile: finite::PROFILE.into(),
        declaration: "t".into(),
        source: source.into(),
    }
}

fn run(request: &SourceRequest, arg: &str) -> verum_common::List<u8> {
    process::run_worker_with_limits(
        Path::new(env!("CARGO_BIN_EXE_verum-source-replay")),
        arg,
        &serde_json::to_vec(request).unwrap(),
        WORKER_LIMITS,
    )
    .unwrap()
    .into()
}

#[test]
fn explicit_mode_preserves_the_original_contract_and_proves_its_input_status() {
    for (source, expected) in [
        ("fn t()->Bool ensures result { true }", "unconditional"),
        (
            "fn t(a:Bool)->Bool requires a && !a ensures result { false }",
            "empty",
        ),
        (
            "fn gated(x:Bool)->Bool requires x { x } fn t(a:Bool)->Bool requires a && gated(a) ensures result { a }",
            "inhabited",
        ),
    ] {
        let request = request(source);
        let standard = run(&request, "--worker");
        let extended = run(&request, "--check-requires");
        let (mut report, status) =
            SourceReport::decode_for_mode(extended.as_slice(), &request, true).unwrap();
        assert_eq!(status, SourceOutcome::Verified);
        assert!(SourceReport::decode_for(extended.as_slice(), &request).is_err());
        assert!(SourceReport::decode_for_mode(standard.as_slice(), &request, true).is_err());
        if expected == "empty" {
            let guard = report.diagnostic_span.take().unwrap();
            assert_eq!(
                &request.source[guard.start as usize..guard.end as usize],
                "a && !a"
            );
        }
        let outcome = report
            .implementation
            .as_mut()
            .unwrap()
            .requires_evidence
            .take()
            .unwrap();
        let value = serde_json::to_value(outcome).unwrap();
        assert_eq!(value["status"], expected);
        if expected != "unconditional" {
            assert_eq!(value["native"]["accepted"], true);
            assert!(admission::replay(&serde_json::to_vec(&value["judgment"]).unwrap()).accepted);
        }
        assert_eq!(
            serde_json::to_vec(&report).unwrap().as_slice(),
            standard.as_slice()
        );
        assert!(
            SourceReport::decode_for_mode(
                &extended.as_slice()[..extended.len() - 1],
                &request,
                true
            )
            .is_err()
        );
    }
}

fn report(request: &SourceRequest) -> Value {
    serde_json::to_value(replay_with_requires(&serde_json::to_vec(request).unwrap())).unwrap()
}

#[test]
fn mismatched_arguments_status_guard_and_incomplete_certificates_never_bind() {
    let yes = request("fn t(a:Bool)->Bool requires a ensures result { a }");
    let other = request("fn t(a:Bool)->Bool requires !a ensures result { !a }");
    let empty = request("fn t(a:Bool)->Bool requires a && !a ensures result { false }");
    let original = report(&yes);
    let path = "/implementation/requires_evidence";
    let refuses = |value: &Value, request: &SourceRequest| {
        assert!(
            SourceReport::decode_for_mode(&serde_json::to_vec(value).unwrap(), request, true)
                .is_err()
        );
    };
    for (suffix, change) in [
        ("/status", Value::from("empty")),
        ("/arguments/0/Construct/constructor", Value::from(0)),
        ("/native/accepted", Value::from(false)),
        ("", report(&other).pointer(path).unwrap().clone()),
        ("", Value::Null),
    ] {
        let mut bad = original.clone();
        *bad.pointer_mut(&format!("{path}{suffix}")).unwrap() = change;
        refuses(&bad, &yes);
    }
    let mut bad = report(&empty);
    bad.pointer_mut(&format!(
        "{path}/judgment/certificate/term/Let/body/Lam/1/Induct/cases"
    ))
    .unwrap()
    .as_array_mut()
    .unwrap()
    .pop();
    refuses(&bad, &empty);
}

#[test]
fn refusal_and_exhaustion_never_supply_input_evidence() {
    for (source, status) in [
        (
            "fn t(a:Bool)->Bool requires a ensures result { false }",
            SourceOutcome::Rejected,
        ),
        (
            "fn t(a:Bool,b:Bool,c:Bool,d:Bool,e:Bool,f:Bool,g:Bool,h:Bool,i:Bool,j:Bool,k:Bool,l:Bool,m:Bool)->Bool requires a ensures result { a }",
            SourceOutcome::Inconclusive,
        ),
    ] {
        let req = request(source);
        let raw = run(&req, "--check-requires");
        let (proof, outcome) = SourceReport::decode_for_mode(raw.as_slice(), &req, true).unwrap();
        assert_eq!(outcome, status);
        assert!(proof.implementation.is_none());
    }
    let mut logical = request("public theorem t(A:Type,x:A):A proof = x;");
    logical.profile = verum_source_proof::PROFILE.into();
    let raw = run(&logical, "--check-requires");
    assert_eq!(
        SourceReport::decode_for_mode(raw.as_slice(), &logical, true)
            .unwrap()
            .1,
        SourceOutcome::Unsupported
    );
}

#[test]
fn insufficient_evidence_budget_preserves_the_checked_implication_only() {
    let req = request("fn t(a:Bool)->Bool requires a ensures result { a }");
    let mut proof = replay_with_requires(&serde_json::to_vec(&req).unwrap());
    proof.implementation.as_mut().unwrap().requires_evidence =
        Some(finite::reachability::Outcome::output_limit());
    let raw = serde_json::to_vec(&proof).unwrap();
    let (proof, outcome) = SourceReport::decode_for_mode(&raw, &req, true).unwrap();
    assert_eq!(outcome, SourceOutcome::Verified);
    let evidence =
        serde_json::to_value(proof.implementation.unwrap().requires_evidence.unwrap()).unwrap();
    assert_eq!(evidence["status"], "inconclusive");
    assert_eq!(evidence["diagnostic"]["code"], "output_limit");
    assert!(evidence.get("judgment").is_none());
}

#[test]
fn the_guard_the_complete_motive_and_the_checked_tuple_are_bound() {
    let req = request("fn t(a:Bool)->Bool requires a ensures result { a }");
    let mut wrong = report(&req);
    let evidence = &mut wrong["implementation"]["requires_evidence"];
    evidence["arguments"][0]["Construct"]["constructor"] = Value::from(0);
    evidence["judgment"]["certificate"]["term"]["Pair"][0]["Construct"]["constructor"] =
        Value::from(0);
    // A matching pair and summary are insufficient. Replay the exact changed
    // candidate as well as checking that transport detects the edit.
    let checked = admission::replay(&serde_json::to_vec(&evidence["judgment"]).unwrap());
    assert_eq!(checked.outcome, admission::ReplayOutcome::Rejected);
    assert!(
        SourceReport::decode_for_mode(&serde_json::to_vec(&wrong).unwrap(), &req, true).is_err()
    );

    let empty = request("fn t(a:Bool,b:Bool)->Bool requires a && !a ensures result { false }");
    let mut erased = report(&empty);
    erased["implementation"]["requires_count"] = Value::from(0);
    erased["implementation"]["requires_evidence"] = serde_json::json!({"status":"unconditional"});
    assert!(
        SourceReport::decode_for_mode(&serde_json::to_vec(&erased).unwrap(), &empty, true).is_err()
    );

    let mut altered = report(&empty);
    let evidence = &mut altered["implementation"]["requires_evidence"];
    let node = &mut evidence["judgment"]["certificate"]["term"]["Let"]["body"]["Lam"][1]["Induct"];
    let wrong_motive = node["motive"].clone();
    let second = &mut node["cases"][1]["Lam"][1]["Induct"]["motive"];
    assert_ne!(*second, wrong_motive);
    *second = wrong_motive;
    // Even recomputing the digest cannot make an incorrect motive canonical.
    let changed: admission::Judgment =
        serde_json::from_value(evidence["judgment"].clone()).unwrap();
    let bytes = serde_json::to_vec(&changed).unwrap();
    assert!(!admission::replay(&bytes).accepted);
    evidence["judgment_sha256"] = Value::from(verum_source_proof::sha256(&bytes));
    assert!(
        SourceReport::decode_for_mode(&serde_json::to_vec(&altered).unwrap(), &empty, true)
            .is_err()
    );
}

#[test]
fn counterexamples_are_closed_native_judgments_bound_to_exact_inputs() {
    for (source, site, input) in [
        (
            "fn t(a:Bool)->Bool requires a ensures result { false }",
            "result",
            "true",
        ),
        (
            "fn gated(x:Bool)->Bool requires x { x } fn t(a:Bool)->Bool requires gated(a) ensures result { a }",
            "gated(a)",
            "false",
        ),
    ] {
        let req = request(source);
        let normal = run(&req, "--worker");
        let (plain, _) = SourceReport::decode_for(normal.as_slice(), &req).unwrap();
        assert!(plain.counterexample.is_none());
        let bytes = run(&req, "--check-requires");
        assert!(SourceReport::decode_for(bytes.as_slice(), &req).is_err());
        let (report, outcome) =
            SourceReport::decode_for_mode(bytes.as_slice(), &req, true).unwrap();
        assert_eq!(outcome, SourceOutcome::Rejected);
        assert!(!report.native.as_ref().unwrap().accepted);
        assert!(report.judgment.is_none());
        let span = report.diagnostic_span.as_ref().unwrap();
        assert_eq!(&source[span.start as usize..span.end as usize], site);
        let proof = report.counterexample.as_ref().unwrap();
        assert_eq!(proof.arguments.len(), 1);
        assert_eq!(proof.arguments[0].as_str(), input);
        assert!(admission::replay(&serde_json::to_vec(&proof.judgment).unwrap()).accepted);
        let mut changed = serde_json::to_value(&report).unwrap();
        for bad in [serde_json::json!([]), serde_json::json!(["wrong"])] {
            changed["counterexample"]["arguments"] = bad;
            assert!(
                SourceReport::decode_for_mode(&serde_json::to_vec(&changed).unwrap(), &req, true)
                    .is_err()
            );
        }
    }
}
