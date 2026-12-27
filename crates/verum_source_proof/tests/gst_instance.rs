//! Closed applications of GST's check_exact at one concrete projected event.
//! Each candidate is its Nat key, with a fixed singleton output. Projection
//! [0] is represented by its atom. The observed atom is 1. The candidates
//! [0,1,2] emit [0],[1],[1] respectively. A submitted [1,3] is increasing,
//! omits 2 and invents 3. Both proofs below have no remaining hypotheses.
//! This covers the Exact component for this representation. Option encoding,
//! arbitrary coordinate lists and the decision policy remain separate.
#[path = "gst_bounds/source.rs"]
mod bounds;
#[path = "gst_support/exact.rs"]
mod exact;
#[path = "gst_instance/filter.rs"]
mod filter;
#[path = "gst_support/filter_member.rs"]
mod filter_member;
#[path = "gst_support/list_terms.rs"]
mod lists;
#[path = "gst_support/nat.rs"]
mod nat;
#[path = "gst_support/relabel.rs"]
mod relabel;
#[path = "gst_quick/statement.rs"]
mod statement;

use filter::{fits, items, literal, member, numeral};
use nat::*;
use std::{
    env,
    path::{Path, PathBuf},
};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{
    PROFILE,
    modules::{self, ModuleInput, ModuleRequest},
    sha256,
};

fn check_exact() -> Judgment {
    let modules = [
        ("asym", "strict_asym", bounds::ASYM.into()),
        ("exact", "exact_membership", exact::theorem()),
        (
            "increasing",
            "wanted_increasing",
            include_str!("gst_support/wanted_increasing.vr").into(),
        ),
        ("member", "filter_member", filter_member::theorem()),
        (
            "ordered",
            "ordered_extensional",
            include_str!("gst_support/ordered_extensional.vr").into(),
        ),
        ("strict", "strict_order", bounds::STRICT_ORDER.into()),
        (
            "unique",
            "unique_ids",
            include_str!("gst_support/unique_ids.vr").into(),
        ),
        (
            "sorted",
            "exact_for_sorted",
            include_str!("gst_unique_ids/exact_for_sorted.vr").into(),
        ),
        (
            "check",
            "check_exact",
            include_str!("gst_quick/check_exact.vr").into(),
        ),
    ];
    let request = ModuleRequest {
        schema: modules::REQUEST_SCHEMA.into(),
        profile: PROFILE.into(),
        root: "gst.check".into(),
        modules: modules
            .iter()
            .map(|(name, _, text)| ModuleInput {
                name: format!("gst.{name}").into(),
                source: text.clone(),
            })
            .collect(),
    };
    let bytes = serde_json::to_vec(&request).unwrap();
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let native = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| source.into());
    let review = modules::review(source, &bytes).unwrap();
    assert_eq!(review.evidence.len(), modules.len());
    for node in &review.evidence {
        let (_, symbol, text) = modules
            .iter()
            .find(|(name, _, _)| node.name.as_str() == format!("gst.{name}"))
            .unwrap();
        assert_eq!(node.source.declaration.as_str(), *symbol);
        assert_eq!(node.source.sha256, sha256(text.as_bytes()));
        assert_eq!(node.judgment.statement, statement::expected(symbol));
    }
    let receipt = modules::replay(source, &native, &bytes, &review.goal);
    assert!(
        receipt.accepted_for(&bytes, &review.goal),
        "{:?}",
        receipt.failure()
    );
    review
        .evidence
        .into_iter()
        .find(|n| n.name.as_str() == "gst.check")
        .unwrap()
        .judgment
}

// Independently reconstruct both clauses of Exact. Under the binders
// p, membership, j, membership the first equality is j = p. For origin
// the telescope is i, membership, q, membership and the equality is q = i.
fn exact_at(ids: &[usize]) -> Term {
    let ps = literal(&[0, 1, 2]);
    let ids = literal(ids);
    let witness = |xs| {
        Term::sigma(
            nat(),
            Term::sigma(member(xs, v(0)), Term::id_ty(nat(), v(1), v(3))),
        )
    };
    let iff = lam(
        [universe(), universe()],
        Term::sigma(Term::pi(v(1), v(1)), Term::pi(v(1), v(3))),
    );
    let rows = pi(
        [nat(), member(ps.clone(), v(0))],
        apply(iff, [witness(ids.clone()), fits(v(1))]),
    );
    let origin = pi([nat(), member(ids, v(0))], witness(ps));
    Term::sigma(rows, origin)
}

// All entries in [1,2] are ≤ 2. Transport along the assumed equality to
// [1,3] and project the second bound, which reduces to Void.
fn all_bounded() -> Term {
    let step = lam(
        [nat(), items(), universe()],
        Term::sigma(le(v(2), numeral(2)), v(1)),
    );
    Term::lam(
        items(),
        induct(v(0), Term::lam(items(), universe()), [unit(), step]),
    )
}

fn instance(proof: &Judgment, ids: &[usize], refute: bool) -> Judgment {
    let exact = exact_at(ids);
    let args = filter::arguments(ids);
    let applied = args.into_iter().fold(v(usize::from(refute)), Term::app);
    let (body, goal, label) = if refute {
        let equality = Term::app(Term::snd(applied), v(0));
        let bounded = Term::pair(star(), Term::pair(star(), star()));
        let alleged = Term::j(all_bounded(), bounded, equality);
        (
            Term::lam(exact.clone(), Term::fst(Term::snd(alleged))),
            Term::pi(exact, void()),
            "check_exact_missing_extra",
        )
    } else {
        (
            Term::app(Term::fst(applied), Term::refl(literal(ids))),
            exact,
            "check_exact_kept",
        )
    };
    let mut result = judgment(
        Term::app(
            Term::lam(proof.statement.clone(), body),
            proof.certificate.term.clone(),
        ),
        goal,
    );
    result.certificate.metadata = [
        ("profile".into(), admission::PROFILE.into()),
        ("declaration".into(), label.into()),
    ]
    .into();
    result
}

#[test]
fn membership_of_the_actual_filter_and_refutation_of_an_ordered_substitution() {
    let proof = check_exact();
    let right = [1, 2];
    let wrong = [1, 3];
    relabel::check(
        "check_exact_kept",
        &instance(&proof, &right, false),
        exact_at(&wrong),
    );
    relabel::check(
        "check_exact_missing_extra",
        &instance(&proof, &wrong, true),
        Term::pi(exact_at(&right), void()),
    );
    // Reflexivity cannot supply the claimed filter equality for [1,3].
    // A repeated key must also fail the order premise.
    for ids in [wrong, [1, 1]] {
        relabel::assert_native(
            &instance(&proof, &ids, false),
            ReplayOutcome::Rejected,
            Some("domain_mismatch"),
        );
    }
}
