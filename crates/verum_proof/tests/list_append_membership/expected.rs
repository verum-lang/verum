//! Independent expected types. Bind operations by their full syntax before
//! receiving any proposed proof. The test's list folds are local fixtures.
use crate::{T, apply, choice, empty, list, v};

#[path = "address.rs"]
mod address;
pub(super) use address::right_address;

fn mem(a: T, s: T, xs: T) -> T {
    apply(crate::mem(), [a, s, xs])
}

fn append(a: T, xs: T, ys: T) -> T {
    apply(crate::append(), [a, xs, ys])
}

fn close(body: T) -> T {
    T::pi(
        T::universe(0),
        T::pi(v(0), T::pi(list(v(1)), T::pi(list(v(2)), body))),
    )
}

pub(super) fn right_retention() -> T {
    close(T::pi(at(0, 0), concat(1, 2)))
}

pub(super) fn split_membership() -> T {
    close(T::pi(concat(0, 1), sides()))
}

pub(super) fn merge_membership() -> T {
    close(T::pi(choice(at(0, 1), at(0, 0)), concat(1, 2)))
}

fn motive() -> T {
    T::lam(list(v(3)), T::pi(at(1, 0), concat(2, 1)))
}

fn bind<const N: usize>(domains: [T; N], body: T) -> T {
    domains
        .into_iter()
        .rev()
        .fold(body, |body, ty| T::lam(ty, body))
}

fn family(body: T) -> T {
    bind([T::universe(0), v(0), list(v(1)), list(v(2))], body)
}

fn eliminate<const N: usize>(arg: T, motive: T, cases: [T; N]) -> T {
    T::Induct {
        scrutinee: Box::new(arg),
        motive: Box::new(motive),
        cases: cases.into(),
    }
}

fn tag(data: T, constructor: usize, witness: T) -> T {
    T::Construct {
        data: Box::new(data),
        constructor,
        args: [witness].into(),
    }
}

// Count binders after A,s,xs,ys. The right input is always at depth d.
fn at(d: usize, i: usize) -> T {
    mem(v(d + 3), v(d + 2), v(i))
}

fn concat(d: usize, i: usize) -> T {
    mem(v(d + 3), v(d + 2), append(v(d + 3), v(i), v(d)))
}

fn cons_case(d: usize, joined: bool) -> T {
    let tail = if joined {
        concat(d, d - 2)
    } else {
        at(d, d - 2)
    };
    choice(T::id_ty(v(d + 3), v(d + 2), v(d - 1)), tail)
}

fn left() -> T {
    let absurd = T::lam(empty(), eliminate(v(0), T::lam(empty(), at(2, 2)), []));
    let head = T::lam(T::id_ty(v(7), v(6), v(3)), tag(cons_case(5, true), 0, v(0)));
    let tail = T::lam(at(4, 2), tag(cons_case(5, true), 1, T::app(v(2), v(0))));
    let step = bind(
        [
            v(3),
            list(v(4)),
            T::pi(at(2, 0), concat(3, 1)),
            cons_case(3, false),
        ],
        eliminate(
            v(0),
            T::lam(cons_case(4, false), cons_case(5, true)),
            [head, tail],
        ),
    );
    family(eliminate(v(1), motive(), [absurd, step]))
}

fn right() -> T {
    // h,t,ih follow the original witness, so h is at index 2.
    let out = choice(T::id_ty(v(7), v(6), v(2)), concat(4, 1));
    let step = bind([v(4), list(v(5)), concat(3, 0)], tag(out, 1, v(0)));
    let induction = eliminate(v(2), T::lam(list(v(4)), concat(2, 0)), [v(0), step]);
    family(T::lam(at(0, 0), induction))
}

pub(super) fn split() -> T {
    let nil = T::Construct {
        data: Box::new(list(v(4))),
        constructor: 0,
        args: [].into(),
    };
    let base_ty = choice(mem(v(4), v(3), nil), at(1, 1));
    let base = T::lam(at(0, 0), tag(base_ty, 1, v(0)));
    let result = |d| choice(cons_case(d, false), at(d, d));
    let head = T::lam(
        T::id_ty(v(7), v(6), v(3)),
        tag(result(5), 0, tag(cons_case(5, false), 0, v(0))),
    );
    // Under h,t,ih,m,u split the tail occurrence ih(u) before adding h.
    let l = T::lam(
        at(5, 3),
        tag(result(6), 0, tag(cons_case(6, false), 1, v(0))),
    );
    let r = T::lam(at(5, 5), tag(result(6), 1, v(0)));
    let lift = T::lam(choice(at(5, 3), at(5, 5)), result(6));
    let tail = T::lam(concat(4, 2), eliminate(T::app(v(2), v(0)), lift, [l, r]));
    let ih = T::pi(concat(2, 0), choice(at(3, 1), at(3, 3)));
    let step = bind(
        [v(3), list(v(4)), ih, cons_case(3, true)],
        eliminate(v(0), T::lam(cons_case(4, true), result(5)), [head, tail]),
    );
    let property = T::pi(concat(1, 0), choice(at(2, 1), at(2, 2)));
    family(eliminate(v(1), T::lam(list(v(3)), property), [base, step]))
}

// A=4, s=3, xs=2, ys=1, witness=0.
fn specialize(f: T) -> T {
    [v(4), v(3), v(2), v(1)].into_iter().fold(f, T::app)
}

fn sides() -> T {
    choice(at(1, 2), at(1, 1))
}

pub(super) fn inverse(side: usize) -> T {
    let (input, intro) = match side {
        0 => (at(0, 1), left()),
        1 => (at(0, 0), right()),
        _ => panic!("unknown side"),
    };
    let got = T::app(specialize(split()), T::app(specialize(intro), v(0)));
    close(T::pi(
        input,
        T::id_ty(sides(), got, tag(sides(), side, v(0))),
    ))
}

pub(super) fn merge() -> T {
    let cases = [specialize(left()), specialize(right())];
    let body = eliminate(v(0), T::lam(sides(), concat(2, 3)), cases);
    family(T::lam(choice(at(0, 1), at(0, 0)), body))
}

pub(super) fn joined() -> T {
    let got = T::app(specialize(merge()), T::app(specialize(split()), v(0)));
    close(T::pi(concat(0, 1), T::id_ty(concat(1, 2), got, v(0))))
}

pub(super) fn tagged() -> T {
    let input = choice(at(0, 1), at(0, 0));
    let got = T::app(specialize(split()), T::app(specialize(merge()), v(0)));
    close(T::pi(input, T::id_ty(sides(), got, v(0))))
}
