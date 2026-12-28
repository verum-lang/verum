//! Boolean order reflects the same native Peano relation as check_exact.
use super::{
    decision::*,
    filter::{absurd, items},
    nat::*,
};
use verum_proof::proof_checker::Term;

// S i ≤ S j reduces to i ≤ j. Keep the evidence in both outcomes.
pub(super) fn decide_le() -> Term {
    let at_i = Term::pi(nat(), decision(le(v(1), v(0))));
    let at_j = decision(le(succ(v(3)), v(0)));
    let base = Term::lam(nat(), pos(unit(), star()));
    let impossible = neg(void(), Term::lam(void(), v(0)));
    let advance = lam([nat(), at_j.clone()], Term::app(v(3), v(1)));
    let step = lam(
        [nat(), at_i.clone(), nat()],
        induct(v(0), Term::lam(nat(), at_j), [impossible, advance]),
    );
    Term::lam(nat(), induct(v(0), Term::lam(nat(), at_i), [base, step]))
}

pub(super) fn ordered_bit() -> Term {
    let over_lo = Term::pi(nat(), boolean());
    let test = apply(read(), [le(v(0), v(3)), apply(decide_le(), [v(0), v(3)])]);
    let suffix = Term::app(v(1), succ(v(3)));
    let step = lam(
        [nat(), items(), over_lo.clone(), nat()],
        apply(join(), [test, suffix]),
    );
    let rec = induct(
        v(0),
        Term::lam(items(), over_lo),
        [Term::lam(nat(), yes()), step],
    );
    lam([nat(), items()], Term::app(rec, v(1)))
}

#[derive(Clone, Copy)]
pub(super) enum Law {
    Bound,
    Suffix,
    Build,
}

// For any decision d : D(A) and tail bit b, split or introduce
// (read d && b) = true. Elimination of d reduces read to its tag.
fn rule(law: Law) -> Term {
    let combined = |a, d, b| holds(apply(join(), [apply(read(), [a, d]), b]));
    // A,d,b,x : D(A) in the motive. Only the final binder is eliminated.
    let result = match law {
        Law::Bound => Term::pi(combined(v(3), v(0), v(1)), v(4)),
        Law::Suffix => Term::pi(combined(v(3), v(0), v(1)), holds(v(2))),
        Law::Build => pi([v(3), holds(v(2))], combined(v(5), v(2), v(3))),
    };
    let motive = Term::lam(decision(v(2)), result);
    let ok = match law {
        Law::Bound => lam([v(2), holds(v(1))], v(1)),
        Law::Suffix => lam([v(2), holds(v(1))], v(0)),
        Law::Build => lam([v(2), v(3), holds(v(2))], v(0)),
    };
    let bad = match law {
        Law::Bound | Law::Suffix => {
            let goal = if matches!(law, Law::Bound) {
                v(4)
            } else {
                holds(v(2))
            };
            lam(
                [denial(v(2)), holds(no())],
                apply(absurd(), [goal, Term::app(clash(), v(0))]),
            )
        }
        Law::Build => lam(
            [denial(v(2)), v(3), holds(v(2))],
            apply(absurd(), [holds(no()), Term::app(v(2), v(1))]),
        ),
    };
    lam(
        [universe(), decision(v(0)), boolean()],
        induct(v(1), motive, [ok, bad]),
    )
}

pub(super) fn law(law: Law) -> Term {
    // lo, head, tail. The lower bound for the recursive call is S head.
    lam(
        [nat(), nat(), items()],
        apply(
            rule(law),
            [
                le(v(2), v(1)),
                apply(decide_le(), [v(2), v(1)]),
                apply(ordered_bit(), [succ(v(1)), v(0)]),
            ],
        ),
    )
}

#[test]
fn order_decides_the_bound_and_the_entire_tail() {
    use super::{
        filter::{literal, numeral},
        relabel,
    };
    use verum_proof::admission::ReplayOutcome::Accepted;
    for (lo, xs, bit) in [
        (0, [0, 1, 2], yes()),
        (1, [0, 1, 2], no()),
        (1, [1, 3, 3], no()),
        (1, [1, 3, 2], no()),
    ] {
        let actual = apply(ordered_bit(), [numeral(lo), literal(&xs)]);
        let ty = Term::id_ty(boolean(), actual, bit.clone());
        relabel::assert_native(&judgment(Term::refl(bit), ty), Accepted, None);
    }
}
