//! Construct the anchor required by anchor_iff from an ordered retained list
//! and slot coverage for its members. The same slot works for all survival
//! predicates. Relating that slot to a concrete encoder remains separate.
#[path = "gst_bounds/source.rs"]
mod bounds;
#[path = "gst_support/owner.rs"]
mod owner;
#[path = "gst_support/relabel.rs"]
mod relabel;
#[path = "gst_bounds/signature.rs"]
mod signature;
#[path = "gst_first_retained/statement.rs"]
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

const ROOT: &str = "gst.first";
const NAME: &str = "first_retained";
const SOURCE: &str = include_str!("gst_first_retained/first_retained.vr");
const IMPORTS: [(&str, &str, &str); 3] = [
    (
        "gst.anchor",
        "anchor_iff",
        include_str!("gst_anchor/anchor_iff.vr"),
    ),
    ("gst.asym", "strict_asym", bounds::ASYM),
    ("gst.strict", "strict_order", bounds::STRICT_ORDER),
];

fn request(root: &str) -> ModuleRequest {
    ModuleRequest {
        schema: modules::REQUEST_SCHEMA.into(),
        profile: PROFILE.into(),
        root: ROOT.into(),
        modules: IMPORTS
            .into_iter()
            .chain([(ROOT, NAME, root)])
            .map(|(name, _, source)| ModuleInput {
                name: name.into(),
                source: source.into(),
            })
            .collect(),
    }
}

#[test]
fn one_slot_precedes_the_choice_of_survival_predicate() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let native = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| source.into());
    let bytes = serde_json::to_vec(&request(SOURCE)).unwrap();
    let review = modules::review(source, &bytes).unwrap();
    assert_eq!(review.goal.root, ROOT);
    assert_eq!(review.evidence.len(), IMPORTS.len() + 1);
    let root = review.evidence.iter().find(|n| n.name == ROOT).unwrap();
    assert_eq!(root.imports.len(), IMPORTS.len());
    for (edge, (name, symbol, text)) in root.imports.iter().zip(IMPORTS) {
        assert_eq!(edge.module.as_str(), name);
        assert_eq!(edge.declaration.as_str(), symbol);
        assert_eq!(edge.alias, edge.declaration);
        let node = review.evidence.iter().find(|n| n.name == name).unwrap();
        assert!(node.imports.is_empty());
        assert_eq!(node.source.declaration.as_str(), symbol);
        assert_eq!(node.source.sha256, sha256(text.as_bytes()));
        let goal = match symbol {
            "strict_order" => signature::order(false),
            "strict_asym" => signature::asym(false),
            _ => owner::expected(symbol, false),
        };
        assert_eq!(node.judgment.statement, goal, "{symbol}");
        assert_eq!(node.judgment.certificate.claimed_type, goal, "{symbol}");
    }
    assert_eq!(root.source.declaration.as_str(), NAME);
    assert_eq!(root.source.sha256, sha256(SOURCE.as_bytes()));
    let statement = expected(Variant::Original);
    assert_eq!(
        sha256(&serde_json::to_vec(&statement).unwrap()),
        "d1b7d8a1be7341fd39475c284a954db90f7c8b099cd1baad25813ee5dd6225cf"
    );
    assert_eq!(root.judgment.statement, statement);
    assert_eq!(root.judgment.certificate.claimed_type, statement);
    let receipt = modules::replay(source, &native, &bytes, &review.goal);
    assert!(
        receipt.accepted_for(&bytes, &review.goal),
        "{:?}",
        receipt.failure()
    );
    assert_eq!(receipt.native().len(), IMPORTS.len() + 1);

    // Each substitution targets the same proof, with both type annotations
    // changed together. A different proof may inhabit some of these types.
    let (header, proof) = SOURCE.split_once("\nproof {").unwrap();
    for (variant, before, after) in [
        (
            Variant::Maximum,
            "le(next(j),i) implies void",
            "le(next(i),j) implies void",
        ),
        (
            Variant::PickFallback,
            "exists t:slot(a,i). mem(ids,i)",
            "exists t:slot(fallback,i). mem(ids,i)",
        ),
        (Variant::TestFallback, "survives(a)", "survives(fallback)"),
        (Variant::OrderNil, "ordered(lo,ids)", "ordered(lo,nil)"),
        (
            Variant::CoverNil,
            "mem(ids,i) implies (exists o:O. slot(o,i))",
            "mem(nil,i) implies (exists o:O. slot(o,i))",
        ),
        (
            Variant::Swap,
            "exists a:O. forall survives:fn(O)->Type.",
            "forall survives:fn(O)->Type. exists a:O.",
        ),
    ] {
        assert_eq!(header.matches(before).count(), 1, "{variant:?}");
        let changed = format!("{}\nproof {{{proof}", header.replace(before, after));
        let bytes = serde_json::to_vec(&request(&changed)).unwrap();
        let error = modules::review(source, &bytes).expect_err("changed claim");
        assert_eq!(
            error.module.as_deref(),
            Some(ROOT),
            "{variant:?}: {error:?}"
        );
        assert_eq!(
            error.outcome,
            ReplayOutcome::Rejected,
            "{variant:?}: {error:?}"
        );
        assert_eq!(
            error.diagnostic.code, "ill_typed_source",
            "{variant:?}: {error:?}"
        );
        let replacement = expected(variant);
        if variant == Variant::TestFallback {
            relabel::check(NAME, &root.judgment, replacement);
        } else {
            assert_ne!(replacement, statement, "{variant:?}");
            let mut altered = root.judgment.clone();
            altered.statement = replacement.clone();
            altered.certificate.claimed_type = replacement;
            relabel::assert_native(&altered, ReplayOutcome::Rejected, Some("type_mismatch"));
        }
    }
}
