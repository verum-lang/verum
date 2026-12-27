//! GST f149e5ee, examples/partial-event/{PartialEvent,Exact}.lean.
//! The pointwise part of checkExact, parameterized by candidate membership,
//! compatibility at a fixed observation, and retained ID membership. Both
//! implications are proved. Uniqueness of candidate IDs is a hypothesis.
//! Membership cannot observe order or duplicates. See gst_ordered for the
//! separate induction that recovers equality under strict order assumptions.
#[path = "gst_support/exact.rs"]
mod exact;
mod gst_support;
#[path = "gst_support/relabel.rs"]
mod relabel;

use exact::{statement, theorem};
use gst_support::{check, reject_pi};
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "exact_membership";

#[test]
fn exact_iff_retained_ids_are_the_compatible_image() {
    let source = theorem();
    let report = check(PROFILE, NAME, &source, SourceOutcome::Verified);
    let judgment = report.judgment.unwrap();
    assert_eq!(judgment.statement, statement(false));

    // A well-formed permutation of two C -> Type predicates on just the
    // Exact side cannot reuse this proof, even if both type fields agree.
    relabel::check(NAME, &judgment, statement(true));
}

#[test]
fn equality_direction_membership_and_compatibility_are_not_interchangeable() {
    let source = theorem();
    for (old, new) in [
        (
            "unique(w.0,p,w.1.0,m,w.1.1.0)",
            "unique(p,w.0,m,w.1.0,w.1.1.0)",
        ),
        (
            "(m,(@builtin_refl(key(p)),c))",
            "(c,(@builtin_refl(key(p)),m))",
        ),
        ("(w.0,(w.1.0,w.1.1.0))", "(w.0,(w.1.0,@builtin_refl(i)))"),
        ("flip(key(w.0),i,w.1.1)", "w.1.1"),
        ("ex.0(w.0,w.1.0).1(w.1.1.1)", "ex.0(w.0,w.1.1.1).1(w.1.0)"),
    ] {
        reject_pi(NAME, &source, old, new);
    }
}
