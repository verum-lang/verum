//! The position computed on merged slots supplies the pick premise of
//! covered_iff. Under row correspondence it tests existence of a survivor,
//! as required by PartialEvent.Permitted for an active decision. Checking
//! every surviving output, the decision flags and the encoder remains separate.
#[path = "gst_bounds/source.rs"]
mod bounds;
#[path = "gst_first_retained/statement.rs"]
mod first;
#[path = "gst_scan_survival/fold.rs"]
mod fold;
#[path = "gst_scan_survival/fold_statement.rs"]
mod fold_statement;
#[path = "gst_support/owner.rs"]
mod owner;
#[path = "gst_support/relabel.rs"]
mod relabel;
#[path = "gst_scan_anchor/statement.rs"]
mod scanner;
#[path = "gst_bounds/signature.rs"]
mod signature;
#[path = "gst_scan_survival/statement.rs"]
mod statement;

use statement::{Variant, expected};
use std::{
    env,
    path::{Path, PathBuf},
};
use verum_proof::{admission::ReplayOutcome, proof_checker::Term};
use verum_source_proof::{
    PROFILE,
    modules::{self, ModuleInput, ModuleRequest},
    sha256,
};

const ROOT: &str = "gst.survival";
const NAME: &str = "scan_survival";
const SOURCE: &str = include_str!("gst_scan_survival/scan_survival.vr");

struct Node {
    name: &'static str,
    symbol: &'static str,
    source: &'static str,
    imports: &'static [&'static str],
    statement: fn() -> Term,
}

const GRAPH: [Node; 6] = [
    Node {
        name: "gst.anchor",
        symbol: "anchor_iff",
        source: include_str!("gst_anchor/anchor_iff.vr"),
        imports: &[],
        statement: || owner::expected("anchor_iff", false),
    },
    Node {
        name: "gst.asym",
        symbol: "strict_asym",
        source: bounds::ASYM,
        imports: &[],
        statement: || signature::asym(false),
    },
    Node {
        name: "gst.scan",
        symbol: "scan_anchor",
        source: include_str!("gst_scan_anchor/scan_anchor.vr"),
        imports: &[],
        statement: || scanner::expected(scanner::Variant::Original),
    },
    Node {
        name: "gst.strict",
        symbol: "strict_order",
        source: bounds::STRICT_ORDER,
        imports: &[],
        statement: || signature::order(false),
    },
    Node {
        name: "gst.first",
        symbol: "first_retained",
        source: include_str!("gst_first_retained/first_retained.vr"),
        imports: &["gst.anchor", "gst.asym", "gst.strict"],
        statement: || first::expected(first::Variant::Original),
    },
    Node {
        name: ROOT,
        symbol: NAME,
        source: SOURCE,
        imports: &["gst.first", "gst.scan"],
        statement: || expected(Variant::Original),
    },
];

fn request(root: &str) -> ModuleRequest {
    ModuleRequest {
        schema: modules::REQUEST_SCHEMA.into(),
        profile: PROFILE.into(),
        root: ROOT.into(),
        modules: GRAPH
            .iter()
            .map(|node| ModuleInput {
                name: node.name.into(),
                source: if node.name == ROOT { root } else { node.source }.into(),
            })
            .collect(),
    }
}

#[test]
fn scan_discharges_the_common_pick_and_survival_test() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let native = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| source.into());
    let bytes = serde_json::to_vec(&request(SOURCE)).unwrap();
    let review = modules::review(source, &bytes).unwrap();
    assert_eq!(review.goal.root, ROOT);
    assert_eq!(review.evidence.len(), GRAPH.len());
    for (node, fixture) in review.evidence.iter().zip(&GRAPH) {
        assert_eq!(node.name, fixture.name);
        assert_eq!(node.source.declaration, fixture.symbol);
        assert_eq!(node.source.sha256, sha256(fixture.source.as_bytes()));
        assert_eq!(node.imports.len(), fixture.imports.len());
        for (edge, &name) in node.imports.iter().zip(fixture.imports) {
            let dependency = GRAPH.iter().find(|n| n.name == name).unwrap();
            assert_eq!(edge.module, name);
            assert_eq!(edge.declaration, dependency.symbol);
            assert_eq!(edge.alias, edge.declaration);
        }
        let full = (fixture.statement)();
        assert_eq!(node.judgment.statement, full, "{}", fixture.name);
        assert_eq!(node.judgment.certificate.claimed_type, full);
    }
    let receipt = modules::replay(source, &native, &bytes, &review.goal);
    assert!(
        receipt.accepted_for(&bytes, &review.goal),
        "{:?}",
        receipt.failure()
    );
    assert_eq!(receipt.native().len(), GRAPH.len());

    // Reordering independent imports preserves the goal. A receipt still
    // belongs to the bytes actually submitted.
    let reordered = SOURCE.replace(
        "mount gst.first.first_retained;\nmount gst.scan.scan_anchor;",
        "mount gst.scan.scan_anchor;\nmount gst.first.first_retained;",
    );
    assert_ne!(reordered, SOURCE);
    let mut reverse = request(&reordered);
    reverse.modules.reverse();
    let reversed = serde_json::to_vec(&reverse).unwrap();
    assert_eq!(
        modules::review(source, &reversed).unwrap().goal,
        review.goal
    );
    assert!(!receipt.accepted_for(&reversed, &review.goal));
    for (missing, importer) in [("gst.scan", ROOT), ("gst.strict", "gst.first")] {
        let mut partial = request(SOURCE);
        partial.modules.retain(|node| node.name != missing);
        let bytes = serde_json::to_vec(&partial).unwrap();
        let error = modules::review(source, &bytes).expect_err("missing premise");
        assert_eq!(error.module.as_deref(), Some(importer));
        assert_eq!(error.outcome, ReplayOutcome::Rejected);
        assert_eq!(error.diagnostic.code, "missing_module");
    }

    let root = &review.evidence.last().unwrap().judgment;
    for (variant, before, after) in [
        (
            Variant::Reverse,
            "slot(o,j))->le(next(i),j).",
            "slot(o,j))->le(next(j),i).",
        ),
        (
            Variant::IgnoreHead,
            "scan(push(x,xs)) == x)",
            "scan(push(x,xs)) == fallback)",
        ),
        (
            Variant::OrderEmpty,
            "sorted(ys) implies",
            "sorted(end) implies",
        ),
        (
            Variant::CoverEmpty,
            "implies at(ys,o))",
            "implies at(end,o))",
        ),
        (
            Variant::PickFallback,
            "slot(scan(ys),i)",
            "slot(fallback,i)",
        ),
        (
            Variant::TestFallback,
            "survives(scan(ys))",
            "survives(fallback)",
        ),
    ] {
        assert_eq!(SOURCE.matches(before).count(), 1, "{variant:?}");
        let changed = request(&SOURCE.replace(before, after));
        let bytes = serde_json::to_vec(&changed).unwrap();
        let error = modules::review(source, &bytes).expect_err("changed claim");
        assert_eq!(error.module.as_deref(), Some(ROOT), "{variant:?}");
        assert_eq!(error.outcome, ReplayOutcome::Rejected, "{variant:?}");
        assert_eq!(error.diagnostic.code, "ill_typed_source", "{variant:?}");
        let ty = expected(variant);
        if variant == Variant::TestFallback {
            relabel::check(NAME, root, ty);
        } else {
            assert_ne!(ty, root.statement, "{variant:?}");
            let mut altered = root.clone();
            altered.statement = ty.clone();
            altered.certificate.claimed_type = ty;
            relabel::assert_native(&altered, ReplayOutcome::Rejected, Some("type_mismatch"));
        }
    }
}
