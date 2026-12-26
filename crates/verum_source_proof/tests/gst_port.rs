//! GSTPort fragments. Keep the abstract delay proof, concrete quantifier order
//! and finite checks independent until the incidence interpretation is proved.
use std::path::Path;
use verum_proof::{
    admission::{self, ReplayOutcome},
    process,
    proof_checker::Term,
};
use verum_source_proof::{
    PROFILE, REPORT_BYTE_LIMIT, REPORT_JSON_NESTING_LIMIT, SourceOutcome, SourceReport,
    SourceRequest, WORKER_LIMITS, decode_bounded_json, finite,
};

const PERIOD: &str = include_str!("gst_port/period.vr");
const WINDOWS: &str = include_str!("gst_port/witnesses.vr");
const INCIDENCE: &str = include_str!("gst_port/incidence.vr");
const RESIDUES: &str = include_str!("gst_port/residues.vr");

fn check(profile: &str, name: &str, source: &str, expected: SourceOutcome) -> SourceReport {
    let request = SourceRequest {
        profile: profile.into(),
        declaration: name.into(),
        source: source.into(),
    };
    let bytes = process::run_worker_with_limits(
        Path::new(env!("CARGO_BIN_EXE_verum-source-replay")),
        "--worker",
        &serde_json::to_vec(&request).unwrap(),
        WORKER_LIMITS,
    )
    .expect("bounded source replay");
    let report: SourceReport =
        decode_bounded_json(&bytes, REPORT_BYTE_LIMIT, REPORT_JSON_NESTING_LIMIT).unwrap();
    assert_eq!(
        report.validate_for(&request),
        Ok(expected),
        "{name}: {:?}",
        report.diagnostic
    );
    report
}

fn verify(profile: &str, name: &str, source: &str) -> SourceReport {
    let report = check(profile, name, source, SourceOutcome::Verified);
    let judgment = report.judgment.as_ref().unwrap();
    if profile == PROFILE {
        let goal = report.conclusion.clone().unwrap();
        let closed = report
            .telescope
            .iter()
            .rev()
            .fold(goal, |body, binder| Term::pi(binder.domain.clone(), body));
        assert_eq!(judgment.statement, closed, "{name}");
    }
    let native = admission::replay(&serde_json::to_vec(judgment).unwrap());
    assert_eq!(
        native.outcome,
        ReplayOutcome::Accepted,
        "{name}: {:?}",
        native.diagnostic
    );
    report
}

fn reject(profile: &str, name: &str, source: &str, old: &str, new: &str) {
    assert_eq!(source.matches(old).count(), 1, "{name}: {old}");
    let report = check(
        profile,
        name,
        &source.replace(old, new),
        SourceOutcome::Rejected,
    );
    assert!(report.judgment.is_none());
    let code = report.diagnostic.unwrap().code;
    if profile == PROFILE {
        assert_eq!(code, "ill_typed_source");
        assert!(report.native.is_none());
    } else {
        assert_eq!(code, "type_mismatch");
        assert_eq!(report.native.unwrap().outcome, ReplayOutcome::Rejected);
    }
}

#[test]
fn one_seed_and_four_consecutive_delays_use_the_declared_successor() {
    verify(PROFILE, "period", PERIOD);
    let report = verify(PROFILE, "pair_delays", PERIOD);
    // Reconstruct the claim independently of the proof. Depth counts the
    // binders starting with d, after fixing all data of the system.
    let symbol = |name: &str, depth: usize| {
        let index = report
            .telescope
            .iter()
            .rev()
            .position(|b| b.name.as_deref() == Some(name))
            .unwrap();
        Term::var(index + depth)
    };
    let at_delay = |name: &str, depth: usize| Term::app(symbol(name, depth), Term::var(depth - 1));
    let odd = |n| Term::app(symbol("odd", n), at_delay("par", n));
    let all = |n| {
        let pair = Term::app(symbol("pair", n + 2), at_delay("win", n + 2));
        let both = Term::app(Term::app(pair, Term::var(1)), Term::var(0));
        Term::pi(symbol("D", n), Term::pi(symbol("D", n + 1), both))
    };
    let forward = Term::pi(all(1), odd(2));
    let backward = Term::pi(odd(2), all(3));
    let joint = Term::app(symbol("joint", 3), at_delay("win", 3));
    let no_joint = Term::pi(joint, symbol("bottom", 4));
    let claim = Term::sigma(forward, Term::sigma(backward, no_joint));
    assert_eq!(report.conclusion, Some(Term::pi(symbol("N", 0), claim)));
    for (name, old, new) in [
        ("period", "tick(orbit(n))", "tick(seed)"),
        (
            "period",
            "tick(tick(tick(tick(seed))))",
            "tick(tick(tick(seed)))",
        ),
        ("pair_delays", "advance(k,h.0)", "advance(k,h.1.0)"),
        ("pair_delays", "a,c,even0,fail0", "a,b,even0,fail0"),
        ("pair_delays", "a,b,even2,fail2", "b,c,even2,fail2"),
        ("pair_delays", "odd3,pairs3,no3", "odd3,pairs1,no3"),
        (
            "pair_delays",
            "missing(restrict(w,i,j,q))",
            "missing(restrict(w,j,i,q))",
        ),
        ("pair_delays", "rewrite(twice(n)), exact(h)", "exact(h)"),
    ] {
        reject(PROFILE, name, PERIOD, old, new);
    }
}

#[test]
fn each_pair_gets_its_own_phase_and_a_joint_phase_entails_a_contradiction() {
    let report = verify(PROFILE, "three_windows", WINDOWS);
    // Under the 16 parameters, D is variable 14 and phase is variable 15.
    // The last two applications must share i, with one extra binder for hx.
    let member = |m, i, d| Term::app(Term::app(Term::var(m), Term::var(i)), Term::var(d));
    assert_eq!(report.telescope.len(), 16);
    assert_eq!(
        report.conclusion,
        Some(Term::pi(
            Term::var(14),
            Term::pi(
                Term::var(15),
                Term::sigma(
                    Term::var(17),
                    Term::sigma(member(13, 0, 2), member(14, 1, 2))
                ),
            )
        ))
    );
    verify(PROFILE, "no_joint", WINDOWS);
    for (name, old, new) in [
        (
            "three_windows",
            "forall x:D. forall y:D. exists i:phase.",
            "exists i:phase. forall x:D. forall y:D.",
        ),
        ("three_windows", "(k,(uk,ck))", "(j,(uk,ck))"),
        ("three_windows", "row(a,ll,ll,lr,", "row(a,ll,ll,ll,"),
        ("no_joint", "q.1(c)", "q.1(a)"),
        ("no_joint", "q.1(b)", "q.1(c)"),
    ] {
        reject(PROFILE, name, WINDOWS, old, new);
    }
}

#[test]
fn a_factor_uses_one_source_and_diagonal_for_the_entire_family() {
    for name in ["incidence_factor", "pair_witness"] {
        verify(PROFILE, name, INCIDENCE);
    }
    for (name, old, new) in [
        ("incidence_factor", "(base(face.0),(cap,", "(cap,(cap,"),
        (
            "incidence_factor",
            "terminal(base(face.0)),(",
            "terminal(cap),(",
        ),
        ("pair_witness", "at_base(i,y,g)", "at_base(i,x,f)"),
        (
            "pair_witness",
            "distinct(equal(v,f,g))",
            "distinct(equal(v,g,f))",
        ),
        ("pair_witness", "first,second", "second,first"),
    ] {
        reject(PROFILE, name, INCIDENCE, old, new);
    }
}

#[test]
fn residues_check_every_offset_and_zero_lag_checks_every_phase() {
    for name in ["residues", "zero_lag"] {
        let report = verify(finite::PROFILE, name, RESIDUES);
        let implementation = report.implementation.unwrap();
        assert_eq!(implementation.input_cases, 4);
        assert_eq!(implementation.requires_count, 0);
        assert_eq!(implementation.ensures_count, 1);
    }
    for (name, old, new) in [
        ("residues", "(pairs == dl)", "(common == dl)"),
        ("residues", "(lo && dl)", "(lo || dl)"),
        ("residues", "!common", "common"),
        ("residues", "(pairs == dl)", "(pairs == dh)"),
        (
            "zero_lag",
            "later(hi, lo, false, false)",
            "later(hi, lo, true, false)",
        ),
    ] {
        reject(finite::PROFILE, name, RESIDUES, old, new);
    }
}
