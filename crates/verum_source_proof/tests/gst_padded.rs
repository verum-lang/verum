//! GST.PartialEvent.Permitted requires agreement of whole outputs.
//! Check the use of a common padded width in Event::plan independently of
//! the projected coordinates used for compatibility. Instantiating the
//! lookup equations on the concrete encoder remains a separate obligation.
mod gst_support;
#[path = "gst_support/lists.rs"]
mod lists;
#[path = "gst_support/relabel.rs"]
mod relabel;
#[path = "gst_padded/statement.rs"]
mod statement;

use gst_support::{check, reject_pi};
use statement::{Variant, expected};
use verum_proof::admission::ReplayOutcome;
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "padded_iff";
const SOURCE: &str = include_str!("gst_padded/padded_iff.vr");

#[test]
fn padding_preserves_the_entire_output_in_both_directions() {
    let report = check(PROFILE, NAME, SOURCE, SourceOutcome::Verified);
    let judgment = report.judgment.as_ref().unwrap();
    let original = expected(Variant::Original);
    assert_eq!(judgment.statement, original);
    assert_eq!(judgment.certificate.claimed_type, original);
    lists::specialize(&report, &[&["A", "L", "nil", "cons", "lists"]]);

    // Neither length can be ignored. Even when both lengths fit, skipping
    // just the final cell could erase the only disagreement.
    for (variant, before, after) in [
        (
            Variant::EmptyOffset,
            "Path<O>(at(i,nil),gap)",
            "Path<O>(at(succ(i),nil),gap)",
        ),
        (
            Variant::LostHead,
            "at(zero,cons(x,xs)),present(x)",
            "at(zero,cons(x,xs)),gap",
        ),
        (
            Variant::LostTail,
            "at(succ(i),cons(x,xs)),at(i,xs)",
            "at(succ(i),cons(x,xs)),at(succ(i),xs)",
        ),
        (
            Variant::NoLeftBound,
            "le(size(xs),width) implies le(size(ys),width)",
            "le(size(ys),width) implies le(size(ys),width)",
        ),
        (
            Variant::NoRightBound,
            "le(size(xs),width) implies le(size(ys),width)",
            "le(size(xs),width) implies le(size(xs),width)",
        ),
        (
            Variant::WrongIndex,
            "at(i,ys)),(xs == ys))",
            "at(succ(i),ys)),(xs == ys))",
        ),
        (
            Variant::SkipLast,
            "le(succ(i),width) implies at(i,xs) == at(i,ys)),(xs == ys))",
            "le(succ(succ(i)),width) implies at(i,xs) == at(i,ys)),(xs == ys))",
        ),
    ] {
        reject_pi(NAME, SOURCE, before, after);
        let changed = expected(variant);
        assert_ne!(changed, original, "{variant:?}");
        if variant == Variant::SkipLast {
            relabel::check(NAME, judgment, changed);
        } else {
            let mut altered = judgment.clone();
            altered.statement = changed.clone();
            altered.certificate.claimed_type = changed;
            relabel::assert_native(&altered, ReplayOutcome::Rejected, Some("type_mismatch"));
        }
    }
}
