//! Decompose a witness of membership in the result of append.
use super::{T, after, choice, close, ctor, induct, lam, list, member, parameters, v};

pub(super) fn sides(d: usize, zs: T) -> T {
    choice(member(d, zs), member(d, v(d)))
}

fn split_at(d: usize, zs: usize) -> T {
    T::pi(after(d, zs), sides(d + 1, v(zs + 1)))
}

/// Π A s xs ys. Mem s (append xs ys) → Choice (Mem s xs) (Mem s ys).
pub(super) fn statement() -> T {
    close(split_at(0, 1))
}

// Under A,s,xs,ys,h,t,... the four fixed parameters are followed by d locals.
pub(super) fn equal(d: usize) -> T {
    T::id_ty(v(d + 3), v(d + 2), v(d - 1))
}

pub(super) fn input(d: usize) -> T {
    choice(equal(d), after(d, d - 2))
}

pub(super) fn in_cons(d: usize) -> T {
    choice(equal(d), member(d, v(d - 2)))
}

pub(super) fn output(d: usize) -> T {
    choice(in_cons(d), member(d, v(d)))
}

// Send a decomposed tail witness to the same side of the extended list.
// This is also the exact action used in the round-trip induction.
pub(super) fn prepend(d: usize, answer: T) -> T {
    let there = ctor(in_cons(d + 1), 1, [v(0)]);
    let left = T::lam(member(d, v(d - 2)), ctor(output(d + 1), 0, [there]));
    let right = T::lam(member(d, v(d)), ctor(output(d + 1), 1, [v(0)]));
    induct(
        answer,
        T::lam(sides(d, v(d - 2)), output(d + 1)),
        [left, right],
    )
}

/// Structural induction on xs. A head path belongs to the left input.
/// A tail path is decomposed by the IH, then only a left answer crosses h.
/// No comparison of elements or proof irrelevance is used.
pub(super) fn proof() -> T {
    let motive = T::lam(list(v(3)), split_at(1, 0));
    let nil = ctor(list(v(4)), 0, []);
    let base = T::lam(member(0, v(0)), ctor(sides(1, nil), 1, [v(0)]));

    // Step prefix h,t,ih,m.
    let here = ctor(in_cons(5), 0, [v(0)]);
    let head = T::lam(equal(4), ctor(output(5), 0, [here]));
    let tail = T::lam(after(4, 2), prepend(5, T::app(v(2), v(0))));
    let step = lam(
        [v(3), list(v(4)), split_at(2, 0), input(3)],
        induct(v(0), T::lam(input(4), output(5)), [head, tail]),
    );
    lam(parameters(), induct(v(1), motive, [base, step]))
}
