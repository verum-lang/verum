//! A shared review of the imported proof graph. Both the parametric and
//! concrete replays check every full type, edge and source binding.
use super::{bounds, exact, filter_member, statement};
use std::{
    env,
    path::{Path, PathBuf},
};
use verum_common::Text;
use verum_proof::proof_checker::Term;
use verum_source_proof::{
    PROFILE,
    modules::{self, ModuleInput, ModuleRequest},
    sha256,
};

pub(super) struct Fixture {
    module: &'static str,
    symbol: &'static str,
    source: Text,
    imports: &'static [&'static str],
}

pub(super) fn fixtures() -> [Fixture; 16] {
    macro_rules! node {
        ($module:literal, $symbol:literal, $source:expr $(,$import:literal)*) => {
            Fixture {
                module: concat!("gst.",$module),
                symbol: $symbol,
                source: Text::from($source),
                imports: &[$(concat!("gst.",$import)),*],
            }
        };
    }
    [
        node!("asym", "strict_asym", bounds::ASYM),
        node!(
            "both",
            "both_true",
            include_str!("../gst_quick/both_true.vr")
        ),
        node!(
            "combine",
            "combine",
            include_str!("../gst_quick/combine.vr")
        ),
        node!("exact", "exact_membership", exact::theorem()),
        node!(
            "increasing",
            "wanted_increasing",
            include_str!("../gst_support/wanted_increasing.vr")
        ),
        node!("member", "filter_member", filter_member::theorem()),
        node!(
            "ordered",
            "ordered_extensional",
            include_str!("../gst_support/ordered_extensional.vr")
        ),
        node!(
            "reflect",
            "reflect_decision",
            include_str!("../gst_quick/reflect_decision.vr")
        ),
        node!(
            "rows",
            "decide_rows",
            include_str!("../gst_quick/decide_rows.vr")
        ),
        node!(
            "guard",
            "guard_decision",
            include_str!("../gst_quick/guard_decision.vr"),
            "combine",
            "rows"
        ),
        node!(
            "rule",
            "decision_rule",
            include_str!("../gst_quick/decision_rule.vr"),
            "both",
            "reflect"
        ),
        node!("strict", "strict_order", bounds::STRICT_ORDER),
        node!(
            "unique",
            "unique_ids",
            include_str!("../gst_support/unique_ids.vr")
        ),
        node!(
            "sorted",
            "exact_for_sorted",
            include_str!("../gst_unique_ids/exact_for_sorted.vr"),
            "exact",
            "unique"
        ),
        node!(
            "check",
            "check_exact",
            include_str!("../gst_quick/check_exact.vr"),
            "sorted",
            "member",
            "ordered",
            "asym",
            "strict",
            "increasing"
        ),
        node!(
            "quick",
            "quick_iff",
            include_str!("../gst_quick/quick_iff.vr"),
            "both",
            "check",
            "combine",
            "rule",
            "guard"
        ),
    ]
}

pub(super) fn request(fixtures: &[Fixture]) -> ModuleRequest {
    ModuleRequest {
        schema: modules::REQUEST_SCHEMA.into(),
        profile: PROFILE.into(),
        root: "gst.quick".into(),
        modules: fixtures
            .iter()
            .map(|f| ModuleInput {
                name: f.module.into(),
                source: f.source.clone(),
            })
            .collect(),
    }
}

// Show the first changed parameter instead of dumping a proof with all its imports.
fn compare(symbol: &str, mut expected: &Term, mut actual: &Term) {
    let mut index = 0;
    while let (Term::Pi(a, b), Term::Pi(x, y)) = (expected, actual) {
        assert_eq!(a, x, "{symbol}: domain {index}");
        (expected, actual) = (b, y);
        index += 1;
    }
    assert_eq!(
        expected, actual,
        "{symbol}: conclusion after {index} parameters"
    );
}

pub(super) fn checked() -> modules::ModuleReview {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let native = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| source.to_owned());
    let fixtures = fixtures();
    let bytes = serde_json::to_vec(&request(&fixtures)).unwrap();
    let review = modules::review(source, &bytes).unwrap();

    assert_eq!(review.goal.root.as_str(), "gst.quick");
    assert_eq!(review.evidence.len(), fixtures.len());
    for (node, f) in review.evidence.iter().zip(&fixtures) {
        assert_eq!(node.name.as_str(), f.module);
        assert_eq!(node.source.declaration.as_str(), f.symbol);
        assert_eq!(node.source.sha256, sha256(f.source.as_bytes()));
        assert_eq!(node.imports.len(), f.imports.len());
        for (edge, &target) in node.imports.iter().zip(f.imports) {
            let dependency = fixtures.iter().find(|d| d.module == target).unwrap();
            assert_eq!(edge.module.as_str(), target);
            assert_eq!(edge.declaration.as_str(), dependency.symbol);
            assert_eq!(edge.alias, edge.declaration);
        }
        let j = &node.judgment;
        compare(f.symbol, &j.statement, &j.certificate.claimed_type);
        compare(f.symbol, &statement::expected(f.symbol), &j.statement);
    }
    let receipt = modules::replay(source, &native, &bytes, &review.goal);
    assert!(
        receipt.accepted_for(&bytes, &review.goal),
        "{:?}",
        receipt.failure()
    );
    assert_eq!(receipt.native().len(), fixtures.len());
    review
}
