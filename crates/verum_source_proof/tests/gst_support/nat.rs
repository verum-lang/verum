//! Native Peano arithmetic, order, and membership laws shared by the
//! abstract bound tests and the closed Exact instances.
use super::lists::{cons, list};
use verum_proof::{
    admission::{self, Judgment},
    proof_checker::{Certificate, DataConstructor, DataField, Level, Term},
};

pub(crate) fn judgment(term: Term, statement: Term) -> Judgment {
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

pub(crate) fn v(index: usize) -> Term {
    Term::var(index)
}

pub(crate) fn universe() -> Term {
    Term::universe(0)
}

pub(crate) fn pi<const N: usize>(domains: [Term; N], body: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(body, |body, domain| Term::pi(domain, body))
}

pub(crate) fn lam<const N: usize>(domains: [Term; N], body: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(body, |body, domain| Term::lam(domain, body))
}

pub(crate) fn apply<const N: usize>(function: Term, arguments: [Term; N]) -> Term {
    arguments.into_iter().fold(function, Term::app)
}

pub(crate) fn data<const N: usize>(name: &str, constructors: [DataConstructor; N]) -> Term {
    Term::Data {
        name: name.into(),
        level: Level::Concrete(0),
        indices: vec![],
        constructors: constructors.into(),
    }
}

pub(crate) fn construct<const N: usize>(owner: Term, constructor: usize, args: [Term; N]) -> Term {
    Term::Construct {
        data: Box::new(owner),
        constructor,
        args: args.into(),
    }
}

pub(crate) fn induct<const N: usize>(x: Term, motive: Term, cases: [Term; N]) -> Term {
    Term::Induct {
        scrutinee: Box::new(x),
        motive: Box::new(motive),
        cases: cases.into(),
    }
}

pub(crate) fn void() -> Term {
    data("Void", [])
}

pub(crate) fn unit() -> Term {
    data("Unit", [vec![].into()])
}

pub(crate) fn star() -> Term {
    construct(unit(), 0, [])
}

pub(crate) fn nat() -> Term {
    data("Nat", [vec![].into(), vec![DataField::Recursive].into()])
}

pub(crate) fn succ(n: Term) -> Term {
    construct(nat(), 1, [n])
}

pub(crate) fn predicate() -> Term {
    Term::pi(nat(), universe())
}

// 0 ≤ j = Unit, S i ≤ 0 = Void, S i ≤ S j = i ≤ j by reduction.
pub(crate) fn comparison() -> Term {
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

pub(crate) fn le(i: Term, j: Term) -> Term {
    apply(comparison(), [i, j])
}

// Both S i ≤ S (S i) and S (S i) ≤ S i → Void follow by reducing
// the comparison and returning the respective induction hypothesis.
pub(crate) fn by_reduction(motive: Term, base: Term) -> Term {
    let step = lam([nat(), motive.clone()], v(0));
    Term::lam(nat(), induct(v(0), Term::lam(nat(), motive), [base, step]))
}

pub(crate) fn rise() -> Term {
    by_reduction(le(v(0), succ(v(0))), star())
}

pub(crate) fn no_back() -> Term {
    by_reduction(
        Term::pi(le(succ(v(0)), v(0)), void()),
        Term::lam(void(), v(0)),
    )
}

// Induct on i in ∀ j k. i ≤ j → j ≤ k → i ≤ k. With i = S i'
// split on j and then k. The all-successor branch applies ih_i to
// j', k' and the two reduced premises. Other branches use Unit or Void.
pub(crate) fn transitivity() -> Term {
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
// The ambient context contains C : Type and key : C → Nat at offsets
// c and c-1. List induction returns a predicate on the lower bound.
// ordered lo [] = Unit
// ordered lo (a :: xs) = (lo ≤ key a) × ordered (S (key a)) xs
pub(crate) fn ordered(c: usize, next: fn(Term) -> Term) -> Term {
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
pub(crate) fn membership(c: usize) -> Term {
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

pub(crate) fn split(c: usize) -> Term {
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

pub(crate) fn projection(c: usize, which: fn(Term) -> Term) -> Term {
    let domain = apply(ordered(c + 3, succ), [v(2), cons(c + 3, v(1), v(0))]);
    lam([nat(), v(c + 1), list(c + 2), domain], which(v(0)))
}
