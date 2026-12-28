//! Connect the single required slot in the finite producer to nonemptiness.
//! The carrier is the complete merged domain, including a sentinel slot when
//! both inputs are empty. It is not the local index type of any one block.
//! Selecting the first retained owner establishes pick for this domain.
//! The proof still needs the host to preserve the domain and encode the
//! predicates and the selected index on every segment correctly.
#[path = "gst_support/owner.rs"]
mod owner;
#[path = "gst_support/relabel.rs"]
mod relabel;

use serde_json::json;
use std::{
    env,
    path::{Path, PathBuf},
};
use verum_common::List;
use verum_proof::admission::ReplayOutcome;
use verum_source_proof::{PROFILE, modules, sha256};

const ANCHOR: &str = include_str!("gst_anchor/anchor_iff.vr");
const SEGMENTED: &str = include_str!("gst_anchor/segmented_iff.vr");

fn request(anchor: &str, segmented: &str) -> List<u8> {
    serde_json::to_vec(&json!({
        "schema":modules::REQUEST_SCHEMA,"profile":PROFILE,"root":"gst.segmented",
        "modules":[
            {"name":"gst.anchor","source":anchor},
            {"name":"gst.segmented","source":segmented}
        ]
    }))
    .unwrap()
    .into()
}

#[test]
fn pointwise_checks_are_equivalent_to_the_global_owner_policy() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let native = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| source.to_owned());
    let bytes = request(ANCHOR, SEGMENTED);
    let review = modules::review(source, &bytes).unwrap();
    let [anchor, segmented] = review.evidence.as_slice() else {
        panic!("expected two declarations")
    };
    for (node, module, symbol, text, expected) in [
        (
            anchor,
            "gst.anchor",
            "anchor_iff",
            ANCHOR,
            owner::expected("anchor_iff", false),
        ),
        (
            segmented,
            "gst.segmented",
            "segmented_iff",
            SEGMENTED,
            owner::expected("segmented_iff", false),
        ),
    ] {
        assert_eq!(node.name.as_str(), module);
        assert_eq!(node.source.declaration.as_str(), symbol);
        assert_eq!(node.source.sha256, sha256(text.as_bytes()));
        assert_eq!(node.judgment.statement, expected, "{symbol}");
        assert_eq!(node.judgment.certificate.claimed_type, expected, "{symbol}");
    }
    assert!(anchor.imports.is_empty());
    let [edge] = segmented.imports.as_slice() else {
        panic!("expected anchor_iff import")
    };
    assert_eq!(edge.module, anchor.name);
    assert_eq!(edge.declaration, anchor.source.declaration.as_str());
    assert_eq!(edge.alias, edge.declaration);
    let receipt = modules::replay(source, &native, &bytes, &review.goal);
    assert!(
        receipt.accepted_for(&bytes, &review.goal),
        "{:?}",
        receipt.failure()
    );
    assert_eq!(receipt.native().len(), 2);
    relabel::check(
        "anchor_iff",
        &anchor.judgment,
        owner::expected("anchor_iff", true),
    );
    relabel::check(
        "segmented_iff",
        &segmented.judgment,
        owner::expected("segmented_iff", true),
    );
}

#[test]
fn an_arbitrary_owner_or_an_unconditional_anchor_does_not_work() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let reject = |a: &str, s: &str, module: &str| {
        let error = modules::review(source, &request(a, s)).unwrap_err();
        assert_eq!(error.module.as_deref(), Some(module), "{error:?}");
        assert_eq!(error.outcome, ReplayOutcome::Rejected, "{error:?}");
        assert_eq!(error.diagnostic.code, "ill_typed_source", "{error:?}");
    };
    let wrong = ANCHOR.replace("correspondence(w.0).1", "correspondence(anchor).1");
    reject(&wrong, SEGMENTED, "gst.anchor");
    // Drop the selection premise and attempt to use an arbitrary retained witness.
    let unselected = ANCHOR
        .replace(
            "    ((exists i:Owner. kept(i)) implies kept(anchor)) implies\n",
            "",
        )
        .replace("intro(correspondence,pick)", "intro(correspondence)")
        .replace("pick(carry(w))", "carry(w).1");
    assert!(!unselected.contains("pick") && !unselected.contains("kept(anchor)"));
    reject(&unselected, SEGMENTED, "gst.anchor");
    for (from, to) in [
        ("((i == anchor) implies survives(i))", "survives(i)"),
        (
            "(exists i:Owner. survives(i))",
            "(forall i:Owner. survives(i))",
        ),
        (
            "(field_only == yes) implies active == no",
            "(field_only == yes) implies active == yes",
        ),
        ("g.1.0(d).1.1(i)", "g.1.0(d).1.1(anchor)"),
    ] {
        let changed = SEGMENTED.replacen(from, to, 1);
        assert_ne!(changed, SEGMENTED);
        reject(ANCHOR, &changed, "gst.segmented");
    }
}
