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

struct Fixture {
    module: &'static str,
    symbol: &'static str,
    source: Text,
    imports: &'static [&'static str],
}

fn fixtures() -> [Fixture; 16] {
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
        node!("both", "both_true", include_str!("gst_quick/both_true.vr")),
        node!("combine", "combine", include_str!("gst_quick/combine.vr")),
        node!("exact", "exact_membership", exact::theorem()),
        node!(
            "increasing",
            "wanted_increasing",
            include_str!("gst_support/wanted_increasing.vr")
        ),
        node!("member", "filter_member", filter_member::theorem()),
        node!(
            "ordered",
            "ordered_extensional",
            include_str!("gst_support/ordered_extensional.vr")
        ),
        node!(
            "reflect",
            "reflect_decision",
            include_str!("gst_quick/reflect_decision.vr")
        ),
        node!(
            "rows",
            "decide_rows",
            include_str!("gst_quick/decide_rows.vr")
        ),
        node!(
            "guard",
            "guard_decision",
            include_str!("gst_quick/guard_decision.vr"),
            "combine",
            "rows"
        ),
        node!(
            "rule",
            "decision_rule",
            include_str!("gst_quick/decision_rule.vr"),
            "both",
            "reflect"
        ),
        node!("strict", "strict_order", bounds::STRICT_ORDER),
        node!(
            "unique",
            "unique_ids",
            include_str!("gst_support/unique_ids.vr")
        ),
        node!(
            "sorted",
            "exact_for_sorted",
            include_str!("gst_unique_ids/exact_for_sorted.vr"),
            "exact",
            "unique"
        ),
        node!(
            "check",
            "check_exact",
            include_str!("gst_quick/check_exact.vr"),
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
            include_str!("gst_quick/quick_iff.vr"),
            "both",
            "check",
            "combine",
            "rule",
            "guard"
        ),
    ]
}

fn request(fixtures: &[Fixture]) -> ModuleRequest {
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

#[test]
fn quick_acceptance_iff_validity_for_canonical_events() {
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
