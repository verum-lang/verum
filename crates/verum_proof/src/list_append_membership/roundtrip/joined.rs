//! Pointwise inverse on a witness of the whole concatenation.
//! No premise that the witness originates from either introduction.
use super::super::{
    T, after, apply, close, ctor, induct, lam, list, member, merge, parameters, proof as left,
    right,
    split::{equal, input, prepend, proof as split, sides},
    v,
};
use super::cons;

// d binders after A,s,xs,ys. Only the left list and the payload vary.
fn at(f: T, d: usize, zs: T, w: T) -> T {
    apply(f, [v(d + 3), v(d + 2), zs, v(d), w])
}

fn restore(d: usize, zs: T, w: T) -> T {
    let answer = at(split(), d, zs.clone(), w);
    at(merge::proof(), d, zs, answer)
}

// Q(zs) = Π m : Mem s (append zs ys). Id (Mem s (append zs ys)) (restore m) m.
fn property(d: usize, zs: usize) -> T {
    let recovered = restore(d + 1, v(zs + 1), v(0));
    T::pi(
        after(d, zs),
        T::id_ty(after(d + 1, zs + 1), recovered, v(0)),
    )
}

/// Π A s xs ys m. merge (split m) = m.
pub(in crate::list_append_membership) fn statement() -> T {
    close(property(0, 1))
}

// In the cons case the first two locals are h and t.
fn there(d: usize, u: T) -> T {
    ctor(input(d), 1, [u])
}

fn extended(d: usize, z: T) -> T {
    at(merge::proof(), d, cons(d), prepend(d, z))
}

// Context h,t,ih,m,u. For a neutral z = split t u the outer merge cannot
// inspect the tag yet. Prove merge (prepend z) = there (merge z) by cases
// on z itself. Each branch reduces at the introduction matching its tag.
fn commute() -> T {
    let z = at(split(), 5, v(3), v(0));
    let left_side = extended(6, v(0));
    let right_side = there(6, at(merge::proof(), 6, v(4), v(0)));
    let motive = T::lam(sides(5, v(3)), T::id_ty(input(6), left_side, right_side));
    let branch = |intro| T::refl(there(6, at(intro, 6, v(4), v(0))));
    let from_left = T::lam(member(5, v(3)), branch(left()));
    let from_right = T::lam(member(5, v(5)), branch(right::proof()));
    induct(z, motive, [from_left, from_right])
}

fn tail_case() -> T {
    // h,t,ih,m,u |- ih u : restore t u = u. Transport the right endpoint
    // of commute along this path. In the motive x=0, u=1, t=4 and ys=6.
    let z = at(split(), 6, v(4), v(1));
    let path = T::id_ty(input(6), extended(6, z), there(6, v(0)));
    let motive = T::lam(after(5, 3), path);
    let transport = T::j(motive, commute(), T::app(v(2), v(0)));
    T::lam(after(4, 2), transport)
}

/// Structural induction on xs followed by dependent elimination of m.
pub(in crate::list_append_membership) fn proof() -> T {
    let motive = T::lam(list(v(3)), property(1, 0));
    let base = T::lam(member(0, v(0)), T::refl(v(0)));

    // Under h,t,ih,m, eliminate the actual membership witness.
    let result = T::id_ty(input(5), restore(5, cons(5), v(0)), v(0));
    let family = T::lam(input(4), result);
    let head = T::lam(equal(4), T::refl(ctor(input(5), 0, [v(0)])));
    let step = lam(
        [v(3), list(v(4)), property(2, 0), input(3)],
        induct(v(0), family, [head, tail_case()]),
    );
    lam(parameters(), induct(v(1), motive, [base, step]))
}
