//! T6158. GST f149e5ee, Exact.lean, loBound and the strict tail laws.
//! The source lemmas work for any key and admit abstract local operations.
//! The native instances discharge those operations for List C and Nat,
//! with exactly C and key : C → Nat left arbitrary in the list result.
//! This checks the proposition-valued order recursion. Correspondence to
//! Lean's Bool implementation and the complete quickIff are separate goals.
mod gst_support;
#[path = "gst_support/lists.rs"]
mod lists;
#[path = "gst_support/nat.rs"]
mod nat;
#[path = "gst_bounds/native.rs"]
mod native;
#[path = "gst_support/relabel.rs"]
mod relabel;
#[path = "gst_bounds/signature.rs"]
mod signature;
#[path = "gst_bounds/source.rs"]
mod source;

use gst_support::{check, reject_pi};
use source::{ASYM, STRICT_ORDER};
use verum_source_proof::{PROFILE, SourceOutcome};

#[test]
fn the_head_of_a_sorted_list_strictly_precedes_every_member_of_its_sorted_tail() {
    let report = check(
        PROFILE,
        "strict_order",
        STRICT_ORDER,
        SourceOutcome::Verified,
    );
    let proof = report.judgment.as_ref().unwrap();
    assert_eq!(report.telescope.len(), 19);
    assert_eq!(proof.statement, signature::order(false));
    relabel::check("strict_order", proof, signature::order(true));
    lists::specialize(&report, &[&["C", "L", "nil", "cons", "lists"]]);
    native::check_order(proof);
}

#[test]
fn successor_comparison_is_asymmetric_on_all_natural_numbers() {
    let report = check(PROFILE, "strict_asym", ASYM, SourceOutcome::Verified);
    let proof = report.judgment.as_ref().unwrap();
    assert_eq!(report.telescope.len(), 7);
    assert_eq!(proof.statement, signature::asym(false));
    relabel::check("strict_asym", proof, signature::asym(true));
    native::check_asym(proof);
}

#[test]
fn induction_needs_the_tail_membership_and_the_actual_successor_threshold() {
    for (old, new) in [
        ("empty(p,m)", "empty(p,h)"),
        ("rewrite(e), exact(b)", "exact(b)"),
        ("suffix(lo,a,xs,h),p,t", "suffix(lo,a,xs,h),p,m"),
        ("ih(next(key(a))", "ih(key(a)"),
        ("(next(key(a)),suffix(h.0", "(key(a),suffix(h.0"),
        (
            "le(next(key(a)),key(p))))\nproof",
            "le(next(key(p)),key(a))))\nproof",
        ),
    ] {
        reject_pi("strict_order", STRICT_ORDER, old, new);
    }
    for (old, new) in [
        ("le(next(j),i) implies void", "le(next(i),j) implies void"),
        (
            "rise:fn<i:meta I>()->le(i,next(i))",
            "rise:fn<i:meta I>()->le(next(i),i)",
        ),
        ("(le(next(i),i))->void", "(le(i,next(i)))->void"),
    ] {
        reject_pi("strict_asym", ASYM, old, new);
    }
}
