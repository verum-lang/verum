//! Merge a tagged occurrence using the two existing introductions.
use super::{
    T, after, apply, close, induct, lam, parameters, proof as left, right, split::sides, v,
};

/// Π A s xs ys. Choice (Mem s xs) (Mem s ys) → Mem s (append xs ys).
pub(super) fn statement() -> T {
    close(T::pi(sides(0, v(1)), after(1, 2)))
}

/// The tag alone selects the introduction. Both use the original xs and ys.
pub(super) fn proof() -> T {
    // A=4, s=3, xs=2, ys=1, side=0. Each branch still expects its payload.
    let specialize = |f| apply(f, [v(4), v(3), v(2), v(1)]);
    let motive = T::lam(sides(1, v(2)), after(2, 3));
    let cases = [specialize(left()), specialize(right::proof())];
    lam(
        parameters(),
        T::lam(sides(0, v(1)), induct(v(0), motive, cases)),
    )
}
