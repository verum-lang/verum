//! GST f149e5ee, examples/partial-event/{Exact,PartialEvent}.lean.
//!
//! Compose the actual imported list theorems through check_exact, then prove
//! quick_iff under Boolean canonicality. For any lawful projection and lower
//! bound the two decisions exist and *every* such pair reflects Valid.
//! A tagged option carries an arbitrary ignored payload when absent.
//!
//! Still conditional on the constructors and induction, membership and
//! order laws, wanted equations, Boolean and Decidable eliminators, and
//! equality decisions for outputs, projections and ID lists. This does not
//! prove a particular implementation of coordinate, interning or execution.
#[path = "gst_bounds/source.rs"]
mod bounds;
#[path = "gst_support/exact.rs"]
mod exact;
#[path = "gst_support/filter_member.rs"]
mod filter_member;
#[path = "gst_support/relabel.rs"]
mod relabel;
#[path = "gst_quick/statement.rs"]
mod statement;

#[path = "gst_support/quick_graph.rs"]
mod graph;

use graph::{fixtures, request};
use std::path::Path;
use verum_proof::admission::ReplayOutcome;
use verum_source_proof::modules;

#[test]
fn quick_acceptance_iff_validity_for_canonical_events() {
    let review = graph::checked();
    for (symbol, quick) in [("check_exact", false), ("quick_iff", true)] {
        let node = review
            .evidence
            .iter()
            .find(|n| n.source.declaration.as_str() == symbol)
            .unwrap();
        relabel::check(symbol, &node.judgment, statement::statement(quick, true));
    }
}

#[test]
fn changing_the_scope_witness_policy_or_second_decision_is_rejected() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let fixtures = fixtures();
    // Change just one occurrence in the obligation. Repeated copies in
    // local proof annotations and the other modules must stay unchanged.
    for (module, old, new) in [
        // Swap a separate retained witness per candidate for a common one.
        (
            "gst.check",
            r#"(forall p:C. mem(ps,p) implies (|a:Type| |b:Type| exists f:fn(a)->b. b implies a)(
            (exists j:I. exists k:imem(ids,j). j == key(p)),compatible(p)))"#,
            r#"(exists j:I. exists k:imem(ids,j). forall p:C. mem(ps,p) implies
            (|a:Type| |b:Type| exists f:fn(a)->b. b implies a)((j == key(p)),compatible(p)))"#,
        ),
        // Sorting the computed list twice does not give order on the submitted one.
        (
            "gst.check",
            "wanted(ps),ids,(lo,inc),(lo,r)",
            "wanted(ps),ids,(lo,inc),(lo,inc)",
        ),
        (
            "gst.quick",
            "join(ordered(lo,ps),sorted(lo,ids)),yes",
            "join(ordered(lo,ps),ordered(lo,ps)),yes",
        ),
        // In the absence of an observation everyone fits and no one may be confirmed.
        (
            "gst.quick",
            "j == key(p)),((seen == yes) implies",
            "j == key(p)),((seen == no) implies",
        ),
        (
            "gst.quick",
            "(seen == yes),\n        (|a:Type|",
            "(seen == no),\n        (|a:Type|",
        ),
        // Unanimity over an empty set alone must never confirm a decision.
        (
            "gst.quick",
            r#"(exists p:C. exists m:mem(ps,p). ((seen == yes) implies
                (project(positions,out(p)) == project(positions,observation))))"#,
            "(seen == yes)",
        ),
        // One matching output does not imply unanimity.
        (
            "gst.quick",
            r#"(forall p:C. mem(ps,p) implies ((seen == yes) implies
                (project(positions,out(p)) == project(positions,observation)))
                implies out(p) == decision)"#,
            r#"(exists p:C. exists m:mem(ps,p).
                (|a:Type| |b:Type| exists x:a. b)(
                    ((seen == yes) implies (project(positions,out(p)) == project(positions,observation))),
                    (out(p) == decision)))"#,
        ),
        (
            "gst.quick",
            "join(read(a,d),read(s,g))",
            "join(read(a,d),read(a,d))",
        ),
    ] {
        let mut request = request(&fixtures);
        let file = request
            .modules
            .iter_mut()
            .find(|x| x.name.as_str() == module)
            .unwrap();
        let changed = file.source.as_str().replacen(old, new, 1);
        assert_ne!(changed, file.source.as_str(), "{module}: {old}");
        file.source = changed.into();
        let bytes = serde_json::to_vec(&request).unwrap();
        let failure = modules::review(source, &bytes).expect_err(old);
        assert_eq!(
            failure.module.as_deref(),
            Some(module),
            "{old}: {failure:?}"
        );
        assert_eq!(
            failure.outcome,
            ReplayOutcome::Rejected,
            "{old}: {failure:?}"
        );
        assert_eq!(
            failure.diagnostic.code, "ill_typed_source",
            "{old}: {failure:?}"
        );
    }
}
