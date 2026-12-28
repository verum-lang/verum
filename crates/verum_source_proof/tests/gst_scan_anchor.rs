//! Event::plan keeps the original position of the first marked slot.
//! Identify that scan with the witness of first_retained. We use only
//! pick, the empty fallback and the forward half of minimality. The
//! emitted positions must include all retained slots in key order.
//! Correctness of the merge, the mark test and the Rust implementation
//! of the three scan equations remain separate obligations.
mod gst_support;
#[path = "gst_support/lists.rs"]
mod lists;
#[path = "gst_support/relabel.rs"]
mod relabel;
#[path = "gst_scan_anchor/statement.rs"]
mod statement;

use gst_support::{check, reject_pi};
use statement::{Variant, expected};
use verum_proof::admission::ReplayOutcome;
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "scan_anchor";
const SOURCE: &str = include_str!("gst_scan_anchor/scan_anchor.vr");

#[test]
fn first_marked_position_is_the_retained_anchor() {
    let report = check(PROFILE, NAME, SOURCE, SourceOutcome::Verified);
    let judgment = report.judgment.as_ref().unwrap();
    let original = expected(Variant::Original);
    assert_eq!(judgment.statement, original);
    assert_eq!(judgment.certificate.claimed_type, original);
    lists::specialize(&report, &[&["O", "L", "nil", "cons", "lists"]]);

    // Change only the contract. Check source elaboration and then the
    // original term at the changed type, with both annotations in sync.
    for (variant, before, after) in [
        (
            Variant::IgnoreHit,
            "scan(cons(x,xs)),x),",
            "scan(cons(x,xs)),scan(xs)),",
        ),
        (
            Variant::StopOnMiss,
            "scan(cons(x,xs)),scan(xs)),",
            "scan(cons(x,xs)),x),",
        ),
        (
            Variant::ReverseOrder,
            "slot(o,j))->lt(i,j)",
            "slot(o,j))->lt(j,i)",
        ),
        (
            Variant::Maximum,
            "lt(j,i) implies void",
            "lt(i,j) implies void",
        ),
        (
            Variant::Coverage,
            "kept(i) implies mem(ys,o)) implies\n    scan(ys)",
            "kept(i) implies mem(ys,a)) implies\n    scan(ys)",
        ),
        (
            Variant::Empty,
            "void) implies a == fallback",
            "void) implies a == a",
        ),
        (
            Variant::Fallback,
            "scan(ys) == a\nproof {",
            "scan(ys) == fallback\nproof {",
        ),
    ] {
        reject_pi(NAME, SOURCE, before, after);
        let changed = expected(variant);
        if variant == Variant::Fallback {
            relabel::check(NAME, judgment, changed);
        } else {
            assert_ne!(changed, original, "{variant:?}");
            let mut altered = judgment.clone();
            altered.statement = changed.clone();
            altered.certificate.claimed_type = changed;
            relabel::assert_native(&altered, ReplayOutcome::Rejected, Some("type_mismatch"));
        }
    }
}
