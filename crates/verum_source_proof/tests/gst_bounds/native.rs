//! Instantiate the two source proofs using only checked inductive types.
//! All offsets count from the innermost binder, including induction hypotheses.
use super::{
    lists::{cons, induction, list, nil},
    relabel::{self, assert_native},
};
use verum_proof::{
    admission::{
        self, Judgment,
        ReplayOutcome::{Accepted, Rejected},
    },
    proof_checker::{Certificate, DataConstructor, DataField, Level, Term},
};

fn judgment(term: Term, statement: Term) -> Judgment {
    Judgment {
        profile: admission::PROFILE.into(),
        statement: statement.clone(),
        certificate: Certificate {
            term,
            claimed_type: statement,
            metadata: Default::default(),
        },
    }
}

fn v(index: usize) -> Term {
    Term::var(index)
}

fn universe() -> Term {
    Term::universe(0)
}

fn pi<const N: usize>(domains: [Term; N], body: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(body, |body, domain| Term::pi(domain, body))
}

fn lam<const N: usize>(domains: [Term; N], body: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(body, |body, domain| Term::lam(domain, body))
}

fn apply<const N: usize>(function: Term, arguments: [Term; N]) -> Term {
    arguments.into_iter().fold(function, Term::app)
}

fn data<const N: usize>(name: &str, constructors: [DataConstructor; N]) -> Term {
    Term::Data {
        name: name.into(),
        level: Level::Concrete(0),
        indices: vec![],
        constructors: constructors.into(),
    }
}

fn construct<const N: usize>(owner: Term, constructor: usize, args: [Term; N]) -> Term {
    Term::Construct {
        data: Box::new(owner),
        constructor,
        args: args.into(),
    }
}

fn induct<const N: usize>(x: Term, motive: Term, cases: [Term; N]) -> Term {
    Term::Induct {
        scrutinee: Box::new(x),
        motive: Box::new(motive),
        cases: cases.into(),
    }
}

fn void() -> Term {
    data("Void", [])
}

fn unit() -> Term {
    data("Unit", [vec![].into()])
}

fn star() -> Term {
    construct(unit(), 0, [])
}

fn nat() -> Term {
    data("Nat", [vec![].into(), vec![DataField::Recursive].into()])
}

fn succ(n: Term) -> Term {
    construct(nat(), 1, [n])
}

fn predicate() -> Term {
    Term::pi(nat(), universe())
}

// 0 ≤ j = Unit, S i ≤ 0 = Void, S i ≤ S j = i ≤ j by reduction.
fn comparison() -> Term {
    let on_successor = lam([nat(), universe()], Term::app(v(3), v(1)));
    let step = lam(
        [nat(), predicate(), nat()],
        induct(v(0), Term::lam(nat(), universe()), [void(), on_successor]),
    );
    Term::lam(
        nat(),
        induct(
            v(0),
            Term::lam(nat(), predicate()),
            [Term::lam(nat(), unit()), step],
        ),
    )
}

fn le(i: Term, j: Term) -> Term {
    apply(comparison(), [i, j])
}

// Both S i ≤ S (S i) and S (S i) ≤ S i → Void follow by reducing
// the comparison and returning the respective induction hypothesis.
fn by_reduction(motive: Term, base: Term) -> Term {
    let step = lam([nat(), motive.clone()], v(0));
    Term::lam(nat(), induct(v(0), Term::lam(nat(), motive), [base, step]))
}

fn rise() -> Term {
    by_reduction(le(v(0), succ(v(0))), star())
}

fn no_back() -> Term {
    by_reduction(
        Term::pi(le(succ(v(0)), v(0)), void()),
        Term::lam(void(), v(0)),
    )
}

// Induct on i in ∀ j k. i ≤ j → j ≤ k → i ≤ k. With i = S i'
// split on j and then k. The all-successor branch applies ih_i to
// j', k' and the two reduced premises. Other branches use Unit or Void.
fn transitivity() -> Term {
    let at_i = pi(
        [nat(), nat(), le(v(2), v(1)), le(v(2), v(1))],
        le(v(4), v(2)),
    );
    // Context ends in i', ih_i, target j, j.
    let at_j = pi(
        [nat(), le(succ(v(4)), v(1)), le(v(2), v(1))],
        le(succ(v(6)), v(2)),
    );
    // Context ends in i', ih_i, target j, j', ih_j, target k, k.
    let at_k = pi(
        [le(succ(v(6)), succ(v(3))), le(succ(v(4)), v(1))],
        le(succ(v(8)), v(2)),
    );
    let zero_i = lam([nat(), nat(), unit(), le(v(2), v(1))], star());
    let zero_j = lam(
        [nat(), void(), unit()],
        induct(v(1), Term::lam(void(), le(succ(v(6)), v(3))), []),
    );
    let zero_k = lam([le(v(5), v(2)), void()], v(0));
    let step_k = lam(
        [nat(), at_k.clone(), le(v(7), v(4)), le(v(5), v(2))],
        apply(v(8), [v(6), v(3), v(1), v(0)]),
    );
    let step_j = lam(
        [nat(), at_j.clone(), nat()],
        induct(v(0), Term::lam(nat(), at_k), [zero_k, step_k]),
    );
    let step_i = lam(
        [nat(), at_i.clone(), nat()],
        induct(v(0), Term::lam(nat(), at_j), [zero_j, step_j]),
    );
    Term::lam(
        nat(),
        induct(v(0), Term::lam(nat(), at_i), [zero_i, step_i]),
    )
}

// The source term is checked at its own type before application. The new
// conclusion is built from the intended definitions, independently of it.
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

// The ambient context contains C : Type and key : C → Nat at offsets
// c and c-1. List induction returns a predicate on the lower bound.
// ordered lo [] = Unit
// ordered lo (a :: xs) = (lo ≤ key a) × ordered (S (key a)) xs
fn ordered(c: usize, next: fn(Term) -> Term) -> Term {
    let product = Term::sigma(
        le(v(0), Term::app(v(c + 5), v(3))),
        Term::app(v(2), next(Term::app(v(c + 6), v(4)))),
    );
    let step = lam([v(c + 2), list(c + 3), predicate(), nat()], product);
    let family = induct(
        v(0),
        Term::lam(list(c + 2), predicate()),
        [Term::lam(nat(), unit()), step],
    );
    lam([nat(), list(c + 1)], Term::app(family, v(1)))
}

// mem [] p = Void. At a cons, the two constructors carry either
// p = head or a membership proof for the tail.
fn membership(c: usize) -> Term {
    let head = Term::id_ty(v(c + 5), v(3), v(2));
    let either = data(
        "Either",
        [
            vec![DataField::Value(Box::new(head))].into(),
            vec![DataField::Value(Box::new(v(0)))].into(),
        ],
    );
    let step = lam([v(c + 2), list(c + 3), universe()], either);
    lam(
        [list(c), v(c + 1)],
        induct(v(1), Term::lam(list(c + 2), universe()), [void(), step]),
    )
}

fn split(c: usize) -> Term {
    let member = |depth: usize| {
        apply(
            membership(c + depth),
            [cons(c + depth, v(depth - 1), v(depth - 2)), v(depth - 3)],
        )
    };
    lam(
        [
            v(c),
            list(c + 1),
            v(c + 2),
            universe(),
            member(4),
            Term::pi(Term::id_ty(v(c + 5), v(2), v(4)), v(2)),
            Term::pi(apply(membership(c + 6), [v(4), v(3)]), v(3)),
        ],
        induct(v(2), Term::lam(member(7), v(4)), [v(1), v(0)]),
    )
}

fn projection(c: usize, which: fn(Term) -> Term) -> Term {
    let domain = apply(ordered(c + 3, succ), [v(2), cons(c + 3, v(1), v(0))]);
    lam([nat(), v(c + 1), list(c + 2), domain], which(v(0)))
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
