//! Evidence for the 47 inputs of check_exact, including actual filtering,
//! order checks, membership constructors and all three recursion equations.
use super::{lists, nat::*};
use verum_common::List;
use verum_proof::proof_checker::Term;

pub(super) fn numeral(n: usize) -> Term {
    (0..n).fold(construct(nat(), 0, []), |x, _| succ(x))
}

pub(super) fn at_nat(family: Term) -> Term {
    Term::app(Term::lam(universe(), family), nat())
}

pub(super) fn identity() -> Term {
    Term::lam(nat(), v(0))
}

pub(super) fn at_key(family: Term) -> Term {
    apply(
        lam([universe(), Term::pi(v(0), nat())], family),
        [nat(), identity()],
    )
}

pub(super) fn items() -> Term {
    at_nat(lists::list(0))
}

pub(super) fn empty() -> Term {
    construct(items(), 0, [])
}

pub(super) fn push(x: Term, xs: Term) -> Term {
    construct(items(), 1, [x, xs])
}

pub(super) fn literal(xs: &[usize]) -> Term {
    xs.iter()
        .rev()
        .fold(empty(), |tail, &n| push(numeral(n), tail))
}

pub(super) fn member(xs: Term, p: Term) -> Term {
    apply(at_nat(membership(0)), [xs, p])
}

pub(super) fn order(lo: Term, xs: Term) -> Term {
    apply(at_key(ordered(1, succ)), [lo, xs])
}

pub(super) fn member_laws() -> [Term; 4] {
    let head = lam(
        [nat(), items()],
        construct(member(push(v(1), v(0)), v(1)), 0, [Term::refl(v(1))]),
    );
    let tail = lam(
        [nat(), items(), nat(), member(v(1), v(0))],
        construct(member(push(v(3), v(2)), v(1)), 1, [v(0)]),
    );
    [lam([nat(), void()], v(0)), head, tail, at_nat(split(0))]
}

// For a singleton view, the candidate at zero projects to 0, and every
// successor projects to 1. Compare the actual atom with the observed 1.
pub(super) fn output(p: Term) -> Term {
    induct(
        p,
        Term::lam(nat(), nat()),
        [numeral(0), lam([nat(), nat()], numeral(1))],
    )
}

pub(super) fn fits(p: Term) -> Term {
    Term::id_ty(nat(), output(p), numeral(1))
}

pub(super) fn absurd() -> Term {
    lam(
        [universe(), void()],
        induct(v(0), Term::lam(void(), v(2)), []),
    )
}

// A refutation consumes a proposed fit to derive any requested small type.
// The argument p is in scope under the additional type binder.
fn rejected(p: Term) -> Term {
    pi([universe(), fits(p)], v(1))
}

fn zero_fails() -> Term {
    let impossible = Term::j(Term::lam(nat(), le(v(0), numeral(0))), star(), v(0));
    lam(
        [universe(), fits(numeral(0))],
        apply(absurd(), [v(1), impossible]),
    )
}

pub(super) fn by_nat(goal: Term, zero: Term, successor: Term) -> Term {
    let step = lam([nat(), goal.clone()], successor);
    Term::lam(nat(), induct(v(0), Term::lam(nat(), goal), [zero, step]))
}

fn decide() -> Term {
    // Under p, t, yes, no return evidence of t in either branch.
    let inputs = |p, q| {
        [
            universe(),
            Term::pi(fits(p), v(1)),
            Term::pi(rejected(q), v(2)),
        ]
    };
    by_nat(
        pi(inputs(v(1), v(3)), v(2)),
        lam(
            inputs(numeral(0), numeral(0)),
            Term::app(v(0), zero_fails()),
        ),
        lam(
            inputs(numeral(1), numeral(1)),
            Term::app(v(1), Term::refl(numeral(1))),
        ),
    )
}

// Filter by structural induction over arbitrary lists. For a cons the IH
// is the filtered tail. A successor keeps the original head, not its output.
pub(super) fn filter() -> Term {
    let step = lam(
        [nat(), items(), items()],
        induct(
            v(2),
            Term::lam(nat(), items()),
            [v(0), lam([nat(), items()], push(v(4), v(2)))],
        ),
    );
    Term::lam(
        items(),
        induct(v(0), Term::lam(items(), items()), [empty(), step]),
    )
}

pub(super) fn wanted(xs: Term) -> Term {
    Term::app(filter(), xs)
}

pub(super) fn equation(p: Term, xs: Term, keep: bool) -> Term {
    let lhs = wanted(push(p.clone(), xs.clone()));
    let tail = wanted(xs);
    Term::id_ty(items(), lhs, if keep { push(p, tail) } else { tail })
}

pub(super) fn keep() -> Term {
    by_nat(
        pi([items(), fits(v(1))], equation(v(2), v(1), true)),
        lam(
            [items(), fits(numeral(0))],
            apply(zero_fails(), [equation(numeral(0), v(1), true), v(0)]),
        ),
        lam(
            [items(), fits(numeral(1))],
            Term::refl(push(succ(v(3)), wanted(v(1)))),
        ),
    )
}

pub(super) fn drop_head() -> Term {
    by_nat(
        pi([items(), rejected(v(2))], equation(v(2), v(1), false)),
        lam([items(), rejected(numeral(0))], Term::refl(wanted(v(1)))),
        lam(
            [items(), rejected(numeral(1))],
            apply(
                v(0),
                [equation(succ(v(3)), v(1), false), Term::refl(numeral(1))],
            ),
        ),
    )
}

// Supply one Unit per lower bound, plus the empty-list case. Ill-ordered
// lists make the corresponding domain Void during native replay.
fn order_evidence(n: usize) -> Term {
    (0..n).fold(star(), |tail, _| Term::pair(star(), tail))
}

pub(super) fn spines() -> List<Term> {
    let mut args = List::new();
    for _ in 0..2 {
        args.extend([
            nat(),
            items(),
            empty(),
            lam([nat(), items()], push(v(1), v(0))),
            at_nat(lists::induction(0)),
        ]);
    }
    args
}

// All 36 structural arguments up to and including the strict Nat bound.
pub(super) fn check_prefix() -> List<Term> {
    let mut args = spines();
    let build = lam(
        [
            nat(),
            nat(),
            items(),
            le(v(2), v(1)),
            order(succ(v(2)), v(1)),
        ],
        Term::pair(v(1), v(0)),
    );
    args.extend([
        identity(),
        Term::lam(nat(), succ(v(0))),
        comparison(),
        rise(),
        transitivity(),
        at_key(ordered(1, succ)),
        at_key(ordered(1, succ)),
        at_key(projection(1, Term::fst)),
        at_key(projection(1, Term::snd)),
        Term::lam(nat(), star()),
        at_key(projection(1, Term::fst)),
        at_key(projection(1, Term::snd)),
        build,
        at_nat(membership(0)),
        at_nat(membership(0)),
        void(),
        absurd(),
    ]);
    args.extend(member_laws());
    args.extend(member_laws());
    args.push(no_back());
    assert_eq!(args.len(), 36);
    args
}

pub(super) fn arguments(ids: &[usize]) -> List<Term> {
    let mut args = check_prefix();
    let ps = [0, 1, 2];
    args.extend([
        Term::lam(nat(), fits(v(0))),
        filter(),
        Term::refl(empty()),
        decide(),
        keep(),
        drop_head(),
        numeral(0),
        literal(&ps),
        literal(ids),
        order_evidence(ps.len()),
        order_evidence(ids.len()),
    ]);
    assert_eq!(args.len(), 47);
    args
}
