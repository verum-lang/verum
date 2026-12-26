//! Migrate real dependent proofs without changing the checked statement.
mod gst_support;

use gst_support::{check, reject_pi};
use verum_source_proof::{PROFILE, SourceOutcome};

fn compare(name: &str, original: &str, explicit: &str, named: &str) {
    let replay = |source| {
        check(PROFILE, name, source, SourceOutcome::Verified)
            .judgment
            .unwrap()
    };
    let baseline = replay(original);
    let projected = if original == explicit {
        baseline
    } else {
        let projected = replay(explicit);
        assert_eq!(projected.statement, baseline.statement);
        projected
    };
    let migrated = replay(named);
    assert_eq!(migrated.statement, projected.statement);
    assert_eq!(migrated.certificate.term, projected.certificate.term);
}

#[test]
fn a_blocking_family_keeps_both_obligations_at_the_same_index() {
    let source = include_str!("gst_grounding/grounding.vr");
    let named = source.replace(
        "exact(exclude(q.0,q.1.1,v,h,q.1.0));",
        "obtain (family,(at_v,each)) from q; exact(exclude(family,each,v,h,at_v));",
    );
    compare("no_bootstrap", source, source, &named);
    compare(
        "no_bootstrap",
        source,
        source,
        &named.replace(
            "(family,(at_v,each)) from q",
            "(family,both) from q; obtain (at_v,each) from both",
        ),
    );
    reject_pi(
        "no_bootstrap",
        &named,
        "family,each,v,h,at_v",
        "family,at_v,v,h,each",
    );
}

#[test]
fn computed_analysis_witnesses_are_bound_before_elimination() {
    for (name, source, pattern, explicit, wrong) in [
        (
            "overlap_excess",
            include_str!("gst_analysis/excess.vr"),
            "(excess,(proof_pos,matches_gap))",
            "(res.0,(res.1.0,res.1.1))",
            "(coh,(proof_pos,matches_gap))",
        ),
        (
            "stationary_feedback",
            include_str!("gst_analysis/feedback.vr"),
            "(pos,not_fixed)",
            "(res.0,res.1)",
            "(pos,pos)",
        ),
    ] {
        let (_, result) = source.split_once("): ").unwrap();
        let (goal, _) = result.split_once("\nproof {").unwrap();
        let (before, value) = source
            .trim_end()
            .strip_suffix('}')
            .unwrap()
            .rsplit_once("    exact((")
            .unwrap();
        let bind = format!("{before}    have res: {goal} by exact(({value}");
        let projected = format!("{bind}exact({explicit});\n}}");
        let named = format!("{bind}obtain {pattern} from res; exact({pattern});\n}}");
        compare(name, source, &projected, &named);
        reject_pi(
            name,
            &named,
            &format!("exact({pattern})"),
            &format!("exact({wrong})"),
        );
    }
}
