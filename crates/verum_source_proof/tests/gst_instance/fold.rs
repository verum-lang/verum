//! A native right fold for *any* decidable predicate on Nat keys.
//! Apply check_exact to the fold rather than postulating its equations.
//! Candidate payloads remain abstracted into the predicate on keys.
use super::{
    decision::{decision, denial},
    filter::{absurd, check_prefix, empty, items, literal, member, numeral, order, push},
    labelled,
    nat::*,
    order::decide_le,
    relabel, theorem,
};
use verum_proof::{admission::ReplayOutcome, proof_checker::Term};

// Under P the decider returns evidence of P(p) or a function P(p) → Void.
fn decider() -> Term {
    Term::pi(nat(), decision(Term::app(v(1), v(0))))
}

// A, retained list, skipped list, decision. Only the decision selects a
// branch. Both payloads are evidence, never host-provided truth bits.
pub(super) fn select() -> Term {
    lam(
        [universe(), items(), items(), decision(v(2))],
        induct(
            v(0),
            Term::lam(decision(v(3)), items()),
            [Term::lam(v(3), v(3)), Term::lam(denial(v(3)), v(2))],
        ),
    )
}

// check_exact expects a polymorphic refutation ∀Z. A → Z. The argument
// is A under the extra binder for Z.
fn refutation(under_z: Term) -> Term {
    pi([universe(), under_z], v(1))
}

// Eliminate d : Decision(A) into the continuation interface of filter_member.
fn eliminate() -> Term {
    let negative = lam(
        [universe(), v(6)],
        apply(absurd(), [v(1), Term::app(v(2), v(0))]),
    );
    lam(
        [
            universe(),
            decision(v(0)),
            universe(),
            Term::pi(v(2), v(1)),
            Term::pi(refutation(v(4)), v(2)),
        ],
        induct(
            v(3),
            Term::lam(decision(v(4)), v(3)),
            [
                Term::lam(v(4), Term::app(v(2), v(0))),
                Term::lam(denial(v(4)), Term::app(v(1), negative)),
            ],
        ),
    )
}

// Prove both equations by eliminating the same decision used by select.
// The opposite branch contradicts the given proof or refutation.
pub(super) fn selection_law(keep: bool) -> Term {
    let premise = if keep { v(4) } else { refutation(v(5)) };
    // Under A, yes, no, d, tag, premise.
    let selected = apply(select(), [v(5), v(4), v(3), v(1)]);
    let expected = if keep { v(4) } else { v(3) };
    let result = Term::pi(premise.clone(), Term::id_ty(items(), selected, expected));
    // Under A, yes, no, d, payload, premise.
    let (positive, negative) = if keep {
        (
            Term::refl(v(4)),
            apply(
                absurd(),
                [Term::id_ty(items(), v(3), v(4)), Term::app(v(1), v(0))],
            ),
        )
    } else {
        (
            apply(v(0), [Term::id_ty(items(), v(4), v(3)), v(1)]),
            Term::refl(v(3)),
        )
    };
    lam(
        [universe(), items(), items(), decision(v(2))],
        induct(
            v(0),
            Term::lam(decision(v(3)), result),
            [
                lam([v(3), premise.clone()], positive),
                lam([denial(v(3)), premise], negative),
            ],
        ),
    )
}

pub(super) fn wanted() -> Term {
    // Under P, decide, input, p, tail, IH. Preserve the original key
    // and the entire filtered tail. The empty case computes directly.
    let step = lam(
        [nat(), items(), items()],
        apply(
            select(),
            [
                Term::app(v(5), v(2)),
                push(v(2), v(0)),
                v(0),
                Term::app(v(4), v(2)),
            ],
        ),
    );
    lam(
        [predicate(), decider(), items()],
        induct(v(0), Term::lam(items(), items()), [empty(), step]),
    )
}

// In a context ending in P and its decider.
pub(super) fn equation(keep: bool) -> Term {
    let tail = apply(wanted(), [v(3), v(2), v(0)]);
    lam(
        [nat(), items()],
        apply(
            selection_law(keep),
            [
                Term::app(v(3), v(1)),
                push(v(1), tail.clone()),
                tail,
                Term::app(v(2), v(1)),
            ],
        ),
    )
}

// Under P and decide, discharge the remaining check_exact prefix up to
// lower bound zero. The checker reduces the filter on cons when matching
// the selection law against the expected recursive equation.
fn application() -> Term {
    let mut args = check_prefix();
    args.extend([
        v(1),
        apply(wanted(), [v(1), v(0)]),
        Term::refl(empty()),
        Term::lam(
            nat(),
            apply(eliminate(), [Term::app(v(2), v(0)), Term::app(v(1), v(0))]),
        ),
        equation(true),
        equation(false),
        numeral(0),
    ]);
    assert_eq!(args.len(), 43);
    lam(
        [predicate(), decider()],
        args.into_iter().fold(v(2), Term::app),
    )
}

fn statement(shift: bool) -> Term {
    // Under P, decide, candidates, ids, ordered candidates, ordered ids.
    // In the first clause the witness belongs to ids, in the second to
    // candidates. Both must equal the key whose membership was given.
    let iff = |left, right| {
        apply(
            lam(
                [universe(), universe()],
                Term::sigma(Term::pi(v(1), v(1)), Term::pi(v(1), v(3))),
            ),
            [left, right],
        )
    };
    let witness = |list| {
        Term::sigma(
            nat(),
            Term::sigma(member(list, v(0)), Term::id_ty(nat(), v(1), v(3))),
        )
    };
    let rows = pi(
        [nat(), member(v(4), v(0))],
        iff(
            witness(v(5)),
            Term::app(v(7), if shift { succ(v(1)) } else { v(1) }),
        ),
    );
    let origin = pi([nat(), member(v(3), v(0))], witness(v(6)));
    let equality = Term::id_ty(items(), apply(wanted(), [v(5), v(4), v(3)]), v(2));
    pi(
        [
            predicate(),
            decider(),
            items(),
            items(),
            order(numeral(0), v(1)),
            order(numeral(0), v(1)),
        ],
        iff(
            equality,
            apply(
                lam([universe(), universe()], Term::sigma(v(1), v(1))),
                [rows, origin],
            ),
        ),
    )
}

#[test]
fn native_filter_decides_exact_on_arbitrary_canonical_lists() {
    let source = theorem("check_exact");
    let term = Term::app(
        Term::lam(source.statement, application()),
        source.certificate.term,
    );
    let instance = labelled("check_exact_fold", term, statement(false));
    relabel::check("check_exact_fold", &instance, statement(true));
}

#[test]
fn fold_visits_each_input_without_sorting_or_deduplicating() {
    let fits = Term::lam(nat(), le(v(0), numeral(1)));
    let test = Term::lam(nat(), apply(decide_le(), [v(0), numeral(1)]));
    let filter = apply(wanted(), [fits, test]);
    let check = |input: &[usize], expected: &[usize], wrong: &[&[usize]]| {
        let actual = Term::app(filter.clone(), literal(input));
        let claim = |ids: &[usize]| {
            let ty = Term::id_ty(items(), actual.clone(), literal(ids));
            judgment(Term::refl(literal(expected)), ty)
        };
        relabel::assert_native(&claim(expected), ReplayOutcome::Accepted, None);
        for ids in wrong {
            relabel::assert_native(&claim(ids), ReplayOutcome::Rejected, Some("type_mismatch"));
        }
    };
    check(&[], &[], &[&[0]]);
    check(&[2, 3], &[], &[&[2]]);
    check(&[0, 1], &[0, 1], &[&[1]]);
    check(
        &[2, 1, 0, 1, 3, 2],
        &[1, 0, 1],
        &[&[0, 1], &[0, 1, 1], &[1, 0, 1, 2]],
    );
}
