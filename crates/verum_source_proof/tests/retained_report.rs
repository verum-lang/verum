//! T6302: an independently valid judgment need not be the requested judgment.
use std::path::Path;
use verum_common::List;
use verum_proof::{admission, process, proof_checker::Term};
use verum_source_proof::{
    PROFILE, SourceOutcome, SourceReport, SourceRequest, SourceSpan, WORKER_LIMITS, finite, sha256,
};

fn worker() -> &'static Path {
    Path::new(env!("CARGO_BIN_EXE_verum-source-replay"))
}

fn live(profile: &str, source: &str, name: &str, requires: bool) -> (List<u8>, SourceReport) {
    let request = SourceRequest {
        profile: profile.into(),
        source: source.into(),
        declaration: name.into(),
    };
    let input = serde_json::to_vec(&request).unwrap();
    let arg = if requires {
        "--check-requires"
    } else {
        "--worker"
    };
    let response = process::run_worker_with_limits(worker(), arg, &input, WORKER_LIMITS).unwrap();
    let (report, _) = SourceReport::decode_for_mode(&response, &request, requires).unwrap();
    (input.into(), report)
}

fn mismatch(input: &[u8], stored: &SourceReport, requires: bool) {
    let wire = serde_json::to_vec(stored).unwrap();
    let request = serde_json::from_slice(input).unwrap();
    // The attack passes both transport consistency and native type checking.
    let (decoded, status) = SourceReport::decode_for_mode(&wire, &request, requires).unwrap();
    assert_eq!(status, SourceOutcome::Verified);
    let judgment = serde_json::to_vec(decoded.judgment.as_ref().unwrap()).unwrap();
    assert!(admission::replay(&judgment).accepted);
    let error = SourceReport::recheck_retained(worker(), input, &wire, requires).unwrap_err();
    assert_eq!(error.code, "source_report_mismatch");
}

#[test]
fn valid_retagged_judgment_cannot_replace_the_selected_theorem() {
    let source =
        "theorem t(a:Type,x:a):a proof=x; theorem u(a:Type,x:a):x==x proof by reflexivity;";
    let (input, original) = live(PROFILE, source, "t", false);
    let (_, mut other) = live(PROFILE, source, "u", false);
    assert_ne!(original.conclusion, other.conclusion);
    other.source = original.source;
    other
        .judgment
        .as_mut()
        .unwrap()
        .certificate
        .metadata
        .insert("declaration".into(), "t".into());
    mismatch(&input, &other, false);
}

#[test]
fn an_authentic_certificate_cannot_rescue_rejected_source() {
    let source = "theorem t(a:Type,b:Type,x:a):b proof=x;";
    let (input, rejected) = live(PROFILE, source, "t", false);
    assert_eq!(rejected.status, "rejected");
    let (_, mut unrelated) = live(
        PROFILE,
        "theorem t(a:Type,b:Type,x:a):a proof=x;",
        "t",
        false,
    );
    unrelated.source = rejected.source;
    mismatch(&input, &unrelated, false);
}

#[test]
fn replay_binds_exact_ast_range_and_binder_names_but_not_json_layout() {
    let source = "// α\ntheorem t(a:Type,x:a):a proof=x;";
    let (input, mut stored) = live(PROFILE, source, "t", false);
    let value = serde_json::to_value(&stored).unwrap();
    let wire = serde_json::to_vec_pretty(&value).unwrap();
    assert_ne!(wire, serde_json::to_vec(&stored).unwrap());
    let (fresh, outcome) = SourceReport::recheck_retained(worker(), &input, &wire, false).unwrap();
    assert_eq!(outcome, SourceOutcome::Verified);
    assert_eq!(fresh.source, stored.source);
    assert!(stored.source.span.as_ref().unwrap().start > 0);
    stored.source.span = Some(SourceSpan {
        start: 0,
        end: source.len() as u32,
        sha256: sha256(source.as_bytes()),
    });
    mismatch(&input, &stored, false);
    stored.source = fresh.source;
    stored.telescope[1].name = Some("different".into());
    mismatch(&input, &stored, false);
}

#[test]
fn finite_replay_checks_dependencies_and_preserves_the_actual_refusal() {
    let source = "fn f(x:Bool)->Bool { x } fn t(x:Bool)->Bool requires x ensures result { f(x) }";
    for requires in [false, true] {
        let (input, mut report) = live(finite::PROFILE, source, "t", requires);
        let wire = serde_json::to_vec(&report).unwrap();
        let (_, actual) =
            SourceReport::recheck_retained(worker(), &input, &wire, requires).unwrap();
        assert_eq!(actual, SourceOutcome::Verified);
        assert!(SourceReport::recheck_retained(worker(), &input, &wire, !requires).is_err());
        // f is a real dependency even though it introduces no proof obligation.
        let dependencies = &mut report.implementation.as_mut().unwrap().dependencies;
        assert_eq!(dependencies.len(), 2);
        dependencies.retain(|d| d.declaration != "f");
        assert_eq!(dependencies.len(), 1);
        mismatch(&input, &report, requires);
    }
    let (input, rejection) = live(
        finite::PROFILE,
        "fn t(x:Bool)->Bool requires x ensures result { false }",
        "t",
        true,
    );
    let wire = serde_json::to_vec(&rejection).unwrap();
    let (fresh, status) = SourceReport::recheck_retained(worker(), &input, &wire, true).unwrap();
    assert_eq!(status, SourceOutcome::Rejected);
    assert_eq!(fresh.diagnostic.unwrap().code, "type_mismatch");
    assert!(fresh.counterexample.is_some());
}

#[test]
fn retained_finite_terms_must_be_closed_before_structural_comparison() {
    let (_, mut report) = live(
        finite::PROFILE,
        "fn t()->Bool ensures result { true }",
        "t",
        false,
    );
    let implementation = report.implementation.as_mut().unwrap();
    let result = implementation.function.clone();
    implementation.function = Term::Var(0);
    assert!(report.check_logical_limits().is_err());
    let implementation = report.implementation.as_mut().unwrap();
    implementation.function = result;
    implementation.function_type = Term::Var(0);
    assert!(report.check_logical_limits().is_err());
}

#[test]
fn a_stored_success_never_substitutes_for_a_live_worker() {
    let (input, stored) = live(PROFILE, "theorem t(a:Type,x:a):a proof=x;", "t", false);
    let wire = serde_json::to_vec(&stored).unwrap();
    let missing = worker().join("does-not-exist");
    let error = SourceReport::recheck_retained(&missing, &input, &wire, false).unwrap_err();
    assert_eq!(error.stage, "process");
    let excess = vec![b' '; WORKER_LIMITS.admission.max_bytes + 1];
    let error = SourceReport::recheck_retained(&missing, &excess, &wire, false).unwrap_err();
    assert_eq!(error.code, "byte_limit");
    let error = SourceReport::recheck_retained(&missing, &input, &wire[1..], false).unwrap_err();
    assert_eq!(error.code, "invalid_retained_report");
}
