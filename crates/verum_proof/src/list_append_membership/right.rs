//! Introduction of membership from the right input of append.
use super::{T, after, choice, close, ctor, induct, lam, list, member, parameters, v};

/// Π A s xs ys. Mem s ys → Mem s (append xs ys).
pub(super) fn statement() -> T {
    close(T::pi(member(0, v(0)), after(1, 2)))
}

/// Bind m : Mem s ys first. Induct on xs with Q(zs) = Mem s (append zs ys).
/// At nil return m. At cons h t, the right injection stores the IH at t,
/// even if h and s are definitionally equal.
pub(super) fn proof() -> T {
    let input = member(0, v(0));
    let motive = T::lam(list(v(4)), after(2, 0));
    // A=7, s=6, xs=5, ys=4, m=3, h=2, t=1, ih=0.
    let out = choice(T::id_ty(v(7), v(6), v(2)), after(4, 1));
    let step = lam([v(4), list(v(5)), after(3, 0)], ctor(out, 1, [v(0)]));
    lam(
        parameters(),
        T::lam(input, induct(v(2), motive, [v(0), step])),
    )
}
