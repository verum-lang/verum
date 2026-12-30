//! Native induction over the vacant and occupied projections of a lease trace.
#![cfg(unix)]

mod gst_support;
#[path = "gst_support/relabel.rs"]
mod relabel;

use gst_support::{check, reject_pi};
use verum_proof::proof_checker::Term;
use verum_source_proof::{PROFILE, SourceOutcome};

const SOURCE: &str = include_str!("gst_lease/vacant_deadline.vr");
const NAME: &str = "vacant_deadline";

// Build the entire independently approved statement. Do not derive any
// of the trace constructors from the submitted proof or its telescope.
fn target(reset: bool) -> Term {
    let v = Term::var;
    let pi = Term::pi;
    let app = Term::app;
    let ty = || Term::universe(0);
    // Levels D, zero, deadline, vacant, occupied followed by the six laws.
    let at = |depth: usize, level: usize| v(depth - 1 - level);
    let pred = |depth, predicate, argument| app(at(depth, predicate), at(depth, argument));
    let to_held = |depth, from| {
        pi(
            at(depth, 0),
            pi(
                at(depth + 1, 0),
                pi(pred(depth + 2, from, depth), pred(depth + 3, 4, depth + 1)),
            ),
        )
    };
    let unchanged = |depth, p| {
        pi(
            at(depth, 0),
            pi(pred(depth + 1, p, depth), pred(depth + 2, p, depth)),
        )
    };
    let release = pi(
        at(8, 0),
        pi(pred(9, 4, 8), pred(10, 3, if reset { 1 } else { 8 })),
    );
    let trace = [
        pi(at(3, 0), ty()),
        pi(at(4, 0), ty()),
        pred(5, 3, 1),
        to_held(6, 3),
        to_held(7, 4),
        release,
        unchanged(9, 3),
        unchanged(10, 4),
    ]
    .into_iter()
    .rev()
    .fold(pred(11, 3, 2), |body, domain| pi(domain, body));
    let conclusion = Term::id_ty(v(3), v(1), v(2));
    pi(ty(), pi(v(0), pi(v(1), pi(trace, conclusion))))
}

#[test]
fn vacant_deadline_checks_both_the_constructor_and_the_goal() {
    let report = check(PROFILE, NAME, SOURCE, SourceOutcome::Verified);
    let judgment = report.judgment.unwrap();
    assert_eq!(judgment.statement, target(true));
    relabel::check(NAME, &judgment, target(false));
    reject_pi(
        NAME,
        SOURCE,
        "fn<x: meta D>(occupied(x))->vacant(zero),",
        "fn<x: meta D>(occupied(x))->vacant(x),",
    );
}
