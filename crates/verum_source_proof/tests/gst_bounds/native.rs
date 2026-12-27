//! Instantiate the two source proofs using only checked inductive types.
//! All offsets count from the innermost binder, including induction hypotheses.
use super::{
    lists::{cons, induction, list, nil},
    nat::*,
    relabel::{self, assert_native},
};
use verum_proof::{
    admission::{
        self, Judgment,
        ReplayOutcome::{Accepted, Rejected},
    },
    proof_checker::Term,
};

fn specialize(name: &str, proof: &Judgment, body: Term, goal: Term) -> Judgment {
    let mut instance = judgment(
        Term::app(
            Term::lam(proof.statement.clone(), body),
            proof.certificate.term.clone(),
        ),
        goal,
    );
    // Native specializations have no independent source declarations.
    // The transfer runner checks the embedded source proof and type.
    instance.certificate.metadata = [
        ("profile".into(), admission::PROFILE.into()),
        ("declaration".into(), name.into()),
    ]
    .into();
    instance
}

pub(super) fn check_asym(proof: &Judgment) {
    const NAME: &str = "strict_asym_nat";
    let goal = |repeat| {
        let (i, j) = if repeat { (2, 1) } else { (1, 2) };
        pi(
            [nat(), nat(), le(succ(v(1)), v(0)), le(succ(v(i)), v(j))],
            void(),
        )
    };
    let instance = |next, cmp| {
        let body = apply(
            v(0),
            [nat(), next, cmp, rise(), transitivity(), void(), no_back()],
        );
        specialize(NAME, proof, body, goal(false))
    };
    let next = Term::lam(nat(), succ(v(0)));
    relabel::check(NAME, &instance(next.clone(), comparison()), goal(true));
    let reversed = lam([nat(), nat()], le(v(0), v(1)));
    for bad in [
        instance(next, reversed),
        instance(Term::lam(nat(), v(0)), comparison()),
    ] {
        assert_native(&bad, Rejected, Some("domain_mismatch"));
    }
}

fn list_goal(reverse: bool) -> Term {
    // Under C, key, d extra binders and the existential lower bound.
    let sorted = |xs, d: usize| Term::sigma(nat(), apply(ordered(d + 2, succ), [v(0), xs]));
    let rest = pi(
        [v(1), list(2), sorted(cons(4, v(2), v(1)), 2)],
        sorted(v(2), 3),
    );
    let (a, p) = if reverse { (2, 4) } else { (4, 2) };
    let strict = pi(
        [
            v(1),
            list(2),
            v(3),
            sorted(cons(5, v(3), v(2)), 3),
            apply(membership(5), [v(2), v(1)]),
        ],
        le(succ(Term::app(v(5), v(a))), Term::app(v(5), v(p))),
    );
    let both = lam([universe(), universe()], Term::sigma(v(1), v(1)));
    pi(
        [universe(), Term::pi(v(0), nat())],
        apply(both, [rest, strict]),
    )
}

pub(super) fn check_order(proof: &Judgment) {
    const NAME: &str = "strict_order_nat";
    let instance = |advance: fn(Term) -> Term| {
        let insert = lam([v(1), list(2)], cons(3, v(1), v(0)));
        let absurd = lam(
            [universe(), void()],
            induct(v(0), Term::lam(void(), v(2)), []),
        );
        let args = [
            v(1),
            list(1),
            nil(1),
            insert,
            induction(1),
            nat(),
            v(0),
            Term::lam(nat(), succ(v(0))),
            comparison(),
            rise(),
            transitivity(),
            ordered(1, advance),
            projection(1, Term::fst),
            projection(1, Term::snd),
            membership(1),
            void(),
            absurd,
            lam([v(1), void()], v(0)),
            split(1),
        ];
        let body = lam([universe(), Term::pi(v(0), nat())], apply(v(2), args));
        specialize(NAME, proof, body, list_goal(false))
    };
    relabel::check(NAME, &instance(succ), list_goal(true));
    // Replacing S (key a) with key a would admit equal neighbours.
    // Keep the strict projections, original proof and full goal fixed.
    assert_native(&instance(|x| x), Rejected, Some("domain_mismatch"));
}

fn order_at(lo: usize, items: &[usize]) -> Term {
    let numeral = |n| (0..n).fold(construct(nat(), 0, []), |x, _| succ(x));
    let xs = items
        .iter()
        .rev()
        .fold(nil(0), |xs, &n| cons(0, numeral(n), xs));
    let literal = Term::Let {
        value: Box::new(nat()),
        body: Box::new(xs),
    };
    let family = lam([universe(), Term::pi(v(0), nat())], ordered(1, succ));
    let identity_key = apply(family, [nat(), Term::lam(nat(), v(0))]);
    apply(identity_key, [numeral(lo), literal])
}

#[test]
fn order_reduces_at_the_empty_list_and_at_strict_and_failed_bounds() {
    let witness = |items: &[usize]| {
        items
            .iter()
            .fold(star(), |tail, _| Term::pair(star(), tail))
    };
    let valid: &[(usize, &[usize])] = &[(2, &[]), (0, &[0, 1]), (1, &[1, 2])];
    for &(lo, items) in valid {
        assert_native(
            &judgment(witness(items), order_at(lo, items)),
            Accepted,
            None,
        );
    }
    let invalid: &[(usize, &[usize])] = &[(1, &[1, 1]), (0, &[2, 1]), (2, &[1])];
    for &(lo, items) in invalid {
        let ordered = order_at(lo, items);
        assert_native(
            &judgment(witness(items), ordered.clone()),
            Rejected,
            Some("type_mismatch"),
        );
        // Also establish an actual refutation, projecting the failed
        // bound from the first or second node into the empty type.
        let node = if items.len() == 2 {
            Term::snd(v(0))
        } else {
            v(0)
        };
        let no_order = Term::lam(ordered.clone(), Term::fst(node));
        assert_native(
            &judgment(no_order, Term::pi(ordered, void())),
            Accepted,
            None,
        );
    }
}
