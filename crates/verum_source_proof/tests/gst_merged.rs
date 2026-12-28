//! Reconcile an arbitrary covered family of local rows with the candidate
//! and retained-ID clauses of GST.PartialEvent.Valid. A slot carries at
//! most one ID. A slot may represent a candidate, an ID present only in the
//! retained list, or neither.
//! The caller still owes coverage of both inputs, unique candidate keys,
//! selection of the global anchor, and coverage by the actual blocks.
//! Compatibility and complete-output agreement are independent predicates.
#[path = "gst_support/exact.rs"]
mod exact;
#[path = "gst_support/owner.rs"]
mod owner;
#[path = "gst_support/relabel.rs"]
mod relabel;
#[path = "gst_merged/source.rs"]
mod source;
#[path = "gst_merged/statement.rs"]
mod statement;

use std::{
    env,
    path::{Path, PathBuf},
};
use verum_common::Text;
use verum_proof::{admission::ReplayOutcome, proof_checker::Term};
use verum_source_proof::{
    PROFILE,
    modules::{self, ModuleInput, ModuleRequest},
    sha256,
};

struct Node {
    name: &'static str,
    symbol: &'static str,
    source: Text,
    imports: &'static [&'static str],
}

fn nodes() -> [Node; 6] {
    [
        Node {
            name: "gst.anchor",
            symbol: "anchor_iff",
            source: include_str!("gst_anchor/anchor_iff.vr").into(),
            imports: &[],
        },
        Node {
            name: "gst.exact",
            symbol: "exact_membership",
            source: exact::theorem(),
            imports: &[],
        },
        Node {
            name: "gst.merged",
            symbol: "merged_iff",
            source: source::merged(),
            imports: &["gst.exact"],
        },
        Node {
            name: "gst.partition",
            symbol: "partition_iff",
            source: include_str!("gst_partition/partition_iff.vr").into(),
            imports: &[],
        },
        Node {
            name: "gst.segmented",
            symbol: "segmented_iff",
            source: include_str!("gst_anchor/segmented_iff.vr").into(),
            imports: &["gst.anchor"],
        },
        Node {
            name: "gst.covered",
            symbol: "covered_iff",
            source: source::covered(),
            imports: &["gst.merged", "gst.partition", "gst.segmented"],
        },
    ]
}

fn request(nodes: &[Node]) -> ModuleRequest {
    ModuleRequest {
        schema: modules::REQUEST_SCHEMA.into(),
        profile: PROFILE.into(),
        root: "gst.covered".into(),
        modules: nodes
            .iter()
            .map(|n| ModuleInput {
                name: n.name.into(),
                source: n.source.clone(),
            })
            .collect(),
    }
}

fn expected(symbol: &str) -> Term {
    match symbol {
        "merged_iff" => statement::merged_iff(false),
        "covered_iff" => statement::covered_iff(false),
        "exact_membership" => exact::statement(false),
        _ => owner::expected(symbol, false),
    }
}

#[test]
fn coverage_transports_both_directions_and_a_local_refutation() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let native = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| source.into());
    let nodes = nodes();
    let bytes = serde_json::to_vec(&request(&nodes)).unwrap();
    let review = modules::review(source, &bytes).unwrap();
    assert_eq!(review.goal.root, "gst.covered");
    assert_eq!(review.evidence.len(), nodes.len());
    for spec in &nodes {
        let node = review
            .evidence
            .iter()
            .find(|e| e.name == spec.name)
            .unwrap();
        assert_eq!(node.source.declaration.as_str(), spec.symbol);
        assert_eq!(node.source.sha256, sha256(spec.source.as_bytes()));
        assert_eq!(node.imports.len(), spec.imports.len());
        for (edge, &target) in node.imports.iter().zip(spec.imports) {
            let dependency = nodes.iter().find(|s| s.name == target).unwrap();
            assert_eq!(edge.module.as_str(), target);
            assert_eq!(edge.declaration.as_str(), dependency.symbol);
            assert_eq!(edge.alias, edge.declaration);
        }
        let goal = expected(spec.symbol);
        assert_eq!(node.judgment.statement, goal, "{}", spec.symbol);
        assert_eq!(
            node.judgment.certificate.claimed_type, goal,
            "{}",
            spec.symbol
        );
    }
    let receipt = modules::replay(source, &native, &bytes, &review.goal);
    assert!(
        receipt.accepted_for(&bytes, &review.goal),
        "{:?}",
        receipt.failure()
    );
    assert_eq!(receipt.native().len(), nodes.len());
    for (symbol, substitution) in [
        ("merged_iff", statement::merged_iff(true)),
        ("covered_iff", statement::covered_iff(true)),
    ] {
        let node = review
            .evidence
            .iter()
            .find(|n| n.source.declaration.as_str() == symbol)
            .unwrap();
        relabel::check(symbol, &node.judgment, substitution);
    }
}

fn reject(module: &str, changes: &[(&str, &str)]) {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let mut request = request(&nodes());
    let file = request
        .modules
        .iter_mut()
        .find(|f| f.name.as_str() == module)
        .unwrap();
    for &(before, after) in changes {
        let changed = file.source.as_str().replacen(before, after, 1);
        assert_ne!(changed, file.source.as_str(), "{module}: {before}");
        file.source = changed.into();
    }
    let bytes = serde_json::to_vec(&request).unwrap();
    let error = modules::review(source, &bytes).expect_err(module);
    assert_eq!(
        error.module.as_deref(),
        Some(module),
        "{changes:?}: {error:?}"
    );
    assert_eq!(
        error.outcome,
        ReplayOutcome::Rejected,
        "{changes:?}: {error:?}"
    );
    assert_eq!(
        error.diagnostic.code, "ill_typed_source",
        "{changes:?}: {error:?}"
    );
}

#[test]
fn no_invented_key_or_unrelated_full_output() {
    for change in [
        ("align(o,w.0,i,w.1.1.0,s)", "s"),
        ("single(o,key(w.0),i,w.1.1.0,s)", "@builtin_refl(i)"),
        ("exists o:O. slot(o,key(p))", "exists o:O. candidate(p)"),
        ("exists o:O. slot(o,i)", "exists o:O. retained(i)"),
        (
            "single(o,key(w.0),key(p),w.1.1.0,h)",
            "@builtin_refl(key(p))",
        ),
        ("d(w.0,w.1.0,w.1.1.1)", "w.1.1.1"),
    ] {
        reject("gst.merged", &[change]);
    }
}

#[test]
fn the_refuted_index_and_global_policy_cannot_change() {
    for change in [
        ("owner(j,k) == o", "owner(j,k) == anchor"),
        (
            "compatible,retained,agrees,slot,",
            "agrees,retained,compatible,slot,",
        ),
        ("merge.1.1.0(h.1.0(d).1.1)", "h.1.0(d).1.1"),
        ("seen,active,field_only,pick", "seen,active,active,pick"),
    ] {
        reject("gst.covered", &[change]);
    }
    // The shifted local index still lives in K(j), but it is no longer
    // the slot for which negative evidence was supplied.
    reject(
        "gst.covered",
        &[
            (
                "owner:fn<j:meta J>(K(j))->O",
                "owner:fn<j:meta J>(K(j))->O, shift:fn<j:meta J>(K(j))->K(j)",
            ),
            (
                "deny(backward(event,j,k))",
                "deny(backward(event,j,shift(j,k)))",
            ),
        ],
    );
}
