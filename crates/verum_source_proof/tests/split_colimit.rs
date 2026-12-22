//! MSFS b4dde56f9eddaf73ac7afb992a9635f56de93bc7, proofs/SplitTest.lean.
//! These tests replay the indexed equations for the single leg and the
//! finite obstruction separately. No record translation or identification
//! of the abstract hom family with the finite carrier is assumed.
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
    proof_checker_nbe,
};
use verum_source_proof::{PROFILE, SourceOutcome, SourceReport, SourceRequest, finite, replay};

const LEGS: &str = include_str!("fixtures/split_colimit.vr");
const WALKING: &str = include_str!("fixtures/walking_missing.vr");

fn check(profile: &str, name: &str, source: &str, expected: SourceOutcome) -> SourceReport {
    let input = SourceRequest {
        source: source.into(),
        profile: profile.into(),
        declaration: name.into(),
    };
    let report = replay(&serde_json::to_vec(&input).unwrap());
    assert_eq!(
        report.validate_for(&input),
        Ok(expected),
        "{name}: {:?}",
        report.diagnostic
    );
    report
}

fn verify(profile: &str, name: &str, source: &str) -> SourceReport {
    let report = check(profile, name, source, SourceOutcome::Verified);
    let judgment = report.judgment.as_ref().unwrap();
    assert_eq!(judgment.statement, judgment.certificate.claimed_type);
    judgment.certificate.verify().unwrap();
    proof_checker_nbe::verify_certificate(&judgment.certificate).unwrap();
    assert!(admission::replay(&serde_json::to_vec(judgment).unwrap()).accepted);
    report
}

#[test]
fn a_colimit_leg_splits_and_a_split_leg_constructs_the_unique_mediator() {
    for name in ["colimit_splits", "split_colimit"] {
        let mut judgment = verify(PROFILE, name, LEGS).judgment.unwrap();
        // Preserve the statement, the telescope and the closed term's scope.
        // The consumer itself is not an element of the requested result type.
        let mut body = &mut judgment.certificate.term;
        while let Term::Lam(_, inner) = body {
            body = inner;
        }
        assert_ne!(*body, Term::var(0));
        *body = Term::var(0);
        let rejected = admission::replay(&serde_json::to_vec(&judgment).unwrap());
        assert_eq!(rejected.outcome, ReplayOutcome::Rejected);
        assert_eq!(rejected.diagnostic.unwrap().code, "type_mismatch");
    }

    for (name, old, new) in [
        ("colimit_splits", "retract(i,pi)", "right(x,y,p)"),
        (
            "colimit_splits",
            "equal(unit(y),right(x,y,p))",
            "equal(unit(y),retract(i,pi))",
        ),
        ("colimit_splits", "exact(fixed)", "reflexivity"),
        ("colimit_splits", "give(i,pi,", "give(i,idem,"),
        ("split_colimit", "take(comp(y,x,z,i,q)", "take(i"),
        (
            "split_colimit",
            "rewrite(ip), exact(right(x,y,p))",
            "exact(right(x,y,p))",
        ),
        ("split_colimit", "rewrite(pi), exact(h)", "exact(h)"),
        (
            "split_colimit",
            "rewrite(ip), rewrite(left(y,z,g))",
            "rewrite(left(y,z,g))",
        ),
    ] {
        assert_eq!(LEGS.matches(old).count(), 1);
        let bad = check(
            PROFILE,
            name,
            &LEGS.replace(old, new),
            SourceOutcome::Rejected,
        );
        assert!(bad.judgment.is_none());
        assert_eq!(bad.diagnostic.unwrap().code, "ill_typed_source");
    }
}

#[test]
fn walking_false_arrow_equalizes_pairs_but_has_no_splitting() {
    for name in ["equalizes", "missing"] {
        let report = verify(finite::PROFILE, name, WALKING);
        let implementation = report.implementation.unwrap();
        assert_eq!(implementation.input_cases, 4);
        assert_eq!(implementation.requires_count, 0);
        assert_eq!(implementation.ensures_count, 1);
    }
    for (name, old, new) in [
        ("equalizes", "(f && false)", "(f && true)"),
        ("equalizes", "(g && false)", "(g && true)"),
        ("missing", "== false", "== true"),
        ("missing", "== true", "== false"),
    ] {
        assert_eq!(WALKING.matches(old).count(), 1);
        let bad = check(
            finite::PROFILE,
            name,
            &WALKING.replace(old, new),
            SourceOutcome::Rejected,
        );
        assert!(bad.judgment.is_none());
        assert_eq!(bad.diagnostic.unwrap().code, "type_mismatch");
    }
}
