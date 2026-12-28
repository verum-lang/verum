//! Closed applications of check_exact and quick_iff to GST events.
//! Each candidate is its Nat key. At the singleton event, projection [0]
//! is represented by its atom. The observed atom is 1. The candidates
//! [0,1,2] emit [0],[1],[1] respectively. A submitted [1,3] is increasing,
//! omits 2 and invents 3. The same valid filter result [1,2] supports a
//! decision with field_only off and forbids it with field_only on. Another
//! event observes only the first of two coordinates. These native applications
//! leave the external event parser and correspondence with GST open.
#[path = "gst_bounds/source.rs"]
mod bounds;
#[path = "gst_instance/cases.rs"]
mod cases;
#[path = "gst_instance/decision.rs"]
mod decision;
#[path = "gst_instance/equality.rs"]
mod equality;
#[path = "gst_instance/event.rs"]
mod event;
#[path = "gst_support/exact.rs"]
mod exact;
#[path = "gst_instance/filter.rs"]
mod filter;
#[path = "gst_support/filter_member.rs"]
mod filter_member;
#[path = "gst_instance/fold.rs"]
mod fold;
#[path = "gst_support/list_terms.rs"]
mod lists;
#[path = "gst_support/nat.rs"]
mod nat;
#[path = "gst_instance/order.rs"]
mod order;
#[path = "gst_instance/projection.rs"]
mod projection;
#[path = "gst_instance/records.rs"]
mod records;
#[path = "gst_support/relabel.rs"]
mod relabel;
#[path = "gst_quick/statement.rs"]
mod statement;

#[path = "gst_support/quick_graph.rs"]
mod graph;
#[path = "gst_instance/quick.rs"]
mod quick;

use filter::{fits, items, literal, member, numeral};
use nat::*;
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    proof_checker::Term,
};

fn theorem(symbol: &str) -> Judgment {
    graph::checked()
        .evidence
        .into_iter()
        .find(|n| n.source.declaration.as_str() == symbol)
        .unwrap()
        .judgment
}

// Independently reconstruct both clauses of Exact. Under the binders
// p, membership, j, membership the first equality is j = p. For origin
// the telescope is i, membership, q, membership and the equality is q = i.
fn exact_at(ids: &[usize]) -> Term {
    exact_with(literal(&[0, 1, 2]), ids, fits(v(1)))
}

fn exact_with(ps: Term, ids: &[usize], compatibility_under_member: Term) -> Term {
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
        apply(iff, [witness(ids.clone()), compatibility_under_member]),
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
    labelled(
        label,
        Term::app(
            Term::lam(proof.statement.clone(), body),
            proof.certificate.term.clone(),
        ),
        goal,
    )
}

fn labelled(label: &str, term: Term, goal: Term) -> Judgment {
    let mut result = judgment(term, goal);
    result.certificate.metadata = [
        ("profile".into(), admission::PROFILE.into()),
        ("declaration".into(), label.into()),
    ]
    .into();
    result
}

#[test]
fn membership_of_the_actual_filter_and_refutation_of_an_ordered_substitution() {
    let proof = theorem("check_exact");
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
