//! GSTStrata.joint_minimum and GSTStrata.arbitrary_delay, proof layer.
//! Neither dependency labels nor independently attained depths constitute
//! a joint hit. Nat order and Bool distinctness remain explicit parameters.
//! The finite test separately instantiates four delays and both witnesses.
mod gst_support;

use gst_support::{check, reject_pi};
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{PROFILE, SourceOutcome, finite};

const JOINT: &str = include_str!("gst_strata/joint.vr");
const DELAY: &str = include_str!("gst_strata/delay.vr");
const TABLE: &str = include_str!("gst_strata/finite.vr");

#[test]
fn exact_depth_requires_attainment_and_obstructions_at_every_earlier_depth() {
    let name = "joint_minimum";
    let report = check(PROFILE, name, JOINT, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 7);
    reject_pi(name, JOINT, "project(a,j,w)", "project(a,d,hit)");
    reject_pi(
        name,
        JOINT,
        "reach(a,i) implies out",
        "reach(a,d) implies out",
    );
    let converse = check(PROFILE, "joint_attained", JOINT, SourceOutcome::Verified);
    assert_eq!(converse.telescope.len(), 4);
    reject_pi("joint_attained", JOINT, "exact(h.0)", "exact(h.1)");
}

#[test]
fn both_marginal_minima_are_zero_while_the_joint_minimum_is_arbitrary() {
    let name = "arbitrary_delay";
    let report = check(PROFILE, name, DELAY, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 11);
    let Some(Term::Pi(domain, mut body)) = report.conclusion else {
        panic!("expected universal delay")
    };
    assert_eq!(*domain, Term::var(10)); // k : N
    // u, P(0,u), v, Q(0,v), exclusion below zero, x, P(k,x)
    for _ in 0..7 {
        let Term::Sigma(_, next) = *body else {
            panic!("missing witness")
        };
        body = next;
    }
    // Q(k,x) uses the very same x, followed by the universal lower bound.
    let Term::Sigma(qk, lower) = *body else {
        panic!("missing joint constraint")
    };
    assert_eq!(*qk, Term::id_ty(Term::var(14), Term::var(1), Term::var(12)));
    assert!(matches!(*lower, Term::Pi(_, _)));
    reject_pi(name, DELAY, "right(reflexive(k))", "right(reflexive(z))");
    reject_pi(
        name,
        DELAY,
        "exclude(i,k,out,early,h)",
        "exclude(k,i,out,early,h)",
    );
    reject_pi(name, DELAY, "qk:Path<B>(x,t)", "qk:Path<B>(u,t)");
    reject_pi(
        name,
        DELAY,
        "(w == t) implies out\nproof",
        "(exists y:B. y == t) implies out\nproof",
    );
}

#[test]
fn swapping_the_second_witness_fails_at_delay_one_and_time_zero() {
    let name = "delay_table";
    let report = check(finite::PROFILE, name, TABLE, SourceOutcome::Verified);
    let implementation = report.implementation.unwrap();
    assert_eq!(implementation.input_cases, 16);
    assert_eq!(
        (implementation.requires_count, implementation.ensures_count),
        (0, 1)
    );
    for (before, after, delay) in [
        (
            "(p0 && q0) || (p1 && q1)",
            "(p0 && q1) || (p1 && q0)",
            "Depth[1]",
        ),
        ("!low(k) || low(n)", "!low(k) && low(n)", "Depth[0]"),
    ] {
        let failed = check(
            finite::PROFILE,
            name,
            &TABLE.replace(before, after),
            SourceOutcome::Rejected,
        );
        assert_eq!(failed.diagnostic.unwrap().code, "type_mismatch");
        assert_eq!(failed.native.unwrap().outcome, ReplayOutcome::Rejected);
        let counter = failed.counterexample.unwrap();
        assert!(
            counter
                .arguments
                .iter()
                .map(|a| a.as_str())
                .eq([delay, "Depth[0]"])
        );
        let replay = admission::replay(&serde_json::to_vec(&counter.judgment).unwrap());
        assert_eq!(replay.outcome, ReplayOutcome::Accepted);
        assert_eq!(replay, counter.native);
    }
}
