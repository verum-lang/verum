//! Relate full-output columns to GST's equality of outputs under a local
//! dictionary law. No comparison between tags in different columns is
//! meaningful. The encoder must provide both atoms and the exact reads.
#[path = "gst_padded/statement.rs"]
mod padded;
#[path = "gst_support/relabel.rs"]
mod relabel;
#[path = "gst_columns/statement.rs"]
mod statement;

use statement::{Variant, expected};
use std::{
    env,
    path::{Path, PathBuf},
};
use verum_proof::admission::ReplayOutcome;
use verum_source_proof::{
    PROFILE,
    modules::{self, ModuleInput, ModuleRequest},
    sha256,
};

const BASE: &str = "gst.padded";
const ROOT: &str = "gst.columns";
const NAME: &str = "columns_iff";
const PADDED: &str = include_str!("gst_padded/padded_iff.vr");
const SOURCE: &str = include_str!("gst_columns/columns_iff.vr");

fn request(root: &str) -> ModuleRequest {
    ModuleRequest {
        schema: modules::REQUEST_SCHEMA.into(),
        profile: PROFILE.into(),
        root: ROOT.into(),
        modules: [(BASE, PADDED), (ROOT, root)]
            .into_iter()
            .map(|(name, source)| ModuleInput {
                name: name.into(),
                source: source.into(),
            })
            .collect(),
    }
}

#[test]
fn column_local_decoding_reflects_full_equality_for_present_rows() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let native = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| source.into());
    let input = serde_json::to_vec(&request(SOURCE)).unwrap();
    let review = modules::review(source, &input).unwrap();
    assert_eq!(review.goal.root, ROOT);
    let [dependency, result] = review.evidence.as_slice() else {
        panic!("expected the padded lookup theorem and the column theorem")
    };
    assert!(dependency.imports.is_empty());
    assert_eq!(result.imports.len(), 1);
    let edge = &result.imports[0];
    assert_eq!(edge.module, BASE);
    assert_eq!(edge.declaration, "padded_iff");
    assert_eq!(edge.alias, edge.declaration);
    for (node, name, declaration, text, full) in [
        (
            dependency,
            BASE,
            "padded_iff",
            PADDED,
            padded::expected(padded::Variant::Original),
        ),
        (result, ROOT, NAME, SOURCE, expected(Variant::Original)),
    ] {
        assert_eq!(node.name, name);
        assert_eq!(node.source.declaration, declaration);
        assert_eq!(node.source.sha256, sha256(text.as_bytes()));
        assert_eq!(node.judgment.statement, full, "{declaration}");
        assert_eq!(node.judgment.certificate.claimed_type, full);
    }
    let receipt = modules::replay(source, &native, &input, &review.goal);
    assert!(
        receipt.accepted_for(&input, &review.goal),
        "{:?}",
        receipt.failure()
    );
    assert_eq!(receipt.native().len(), 2);

    for (variant, old, new) in [
        (
            Variant::OtherDictionary,
            "(known(i,a))->Path<O>",
            "(known(succ(i),a))->Path<O>",
        ),
        (
            Variant::MissingRowAtom,
            "->known(i,at(i,xs))",
            "->known(i,at(i,ys))",
        ),
        (
            Variant::MissingTargetAtom,
            "->known(i,at(i,ys))",
            "->known(i,at(i,xs))",
        ),
        (
            Variant::SwapRow,
            "row(i),encode(i,at(i,xs))",
            "row(i),encode(i,at(i,ys))",
        ),
        (
            Variant::SwapTarget,
            "target(i),encode(i,at(i,ys))",
            "target(i),encode(i,at(i,xs))",
        ),
        (
            Variant::NoCandidate,
            "active implies candidate implies",
            "active implies active implies",
        ),
        (
            Variant::NoDecision,
            "active implies candidate implies",
            "candidate implies candidate implies",
        ),
        (
            Variant::SkipLast,
            "le(succ(i),width) implies row(i) == target(i)),",
            "le(succ(succ(i)),width) implies row(i) == target(i)),",
        ),
    ] {
        assert_eq!(SOURCE.matches(old).count(), 1, "{variant:?}");
        let bytes = serde_json::to_vec(&request(&SOURCE.replace(old, new))).unwrap();
        let failure = modules::review(source, &bytes).expect_err("changed column law");
        assert_eq!(failure.module.as_deref(), Some(ROOT), "{variant:?}");
        assert_eq!(failure.outcome, ReplayOutcome::Rejected, "{variant:?}");
        assert_eq!(failure.diagnostic.code, "ill_typed_source", "{variant:?}");
        let proof = &result.judgment;
        let changed = expected(variant);
        assert_ne!(proof.statement, changed, "{variant:?}");
        if variant == Variant::OtherDictionary {
            relabel::check(NAME, proof, changed);
        } else {
            let mut altered = proof.clone();
            altered.statement = changed.clone();
            altered.certificate.claimed_type = changed;
            relabel::assert_native(&altered, ReplayOutcome::Rejected, Some("type_mismatch"));
        }
    }
}
