//! Recovery of both individual injections and an arbitrary tagged occurrence.
//!
//! For the selected side, split (introduce m) = inject m, even at repeated
//! elements. There is no appeal to proof irrelevance, extensionality or
//! decidable equality. See [`joined`] for recovery from a joined witness.
use super::{
    T, apply, close, ctor, empty, induct, lam, list, member, parameters, proof as from_left, right,
    split::{equal, in_cons, output, prepend, proof as split, sides},
    v,
};

pub(super) mod joined;

/// Which input supplies the occurrence to retain and recover.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Side {
    Left,
    Right,
}

impl Side {
    fn input(self, d: usize, zs: usize) -> T {
        member(
            d,
            v(match self {
                Self::Left => zs,
                Self::Right => d,
            }),
        )
    }

    fn injection(self, carrier: T, witness: T) -> T {
        let tag = match self {
            Self::Left => 0,
            Self::Right => 1,
        };
        ctor(carrier, tag, [witness])
    }

    // d counts binders after A,s,xs,ys. Change only the left list to zs.
    // In particular, both applications keep ys at index d on both sides.
    fn recover(self, d: usize, zs: T, witness: T) -> T {
        let at = |f, w| apply(f, [v(d + 3), v(d + 2), zs.clone(), v(d), w]);
        let intro = match self {
            Self::Left => from_left(),
            Self::Right => right::proof(),
        };
        at(split(), at(intro, witness))
    }
}

/// For arbitrary A, s, xs, ys, quantify over the exact input witness m.
pub(super) fn statement(side: Side) -> T {
    let carrier = sides(1, v(2));
    let recovered = side.recover(1, v(2), v(0));
    let expected = side.injection(carrier.clone(), v(0));
    close(T::pi(
        side.input(0, 1),
        T::id_ty(carrier, recovered, expected),
    ))
}

// Under B : U₀ the type of an observer on S is S → B.
fn observer(carrier: T) -> T {
    T::pi(carrier, v(1))
}

// m is already bound. Quantify over B and f : S(zs) → B. Under f the
// indices of m, B and f are 2, 1 and 0. This motive lives in U₁.
fn observed(side: Side, d: usize, zs: impl Fn(usize) -> T) -> T {
    let f = observer(sides(d + 1, zs(d + 1)));
    let got = side.recover(d + 2, zs(d + 2), v(2));
    let want = side.injection(sides(d + 2, zs(d + 2)), v(2));
    let path = T::id_ty(v(1), T::app(v(0), got), T::app(v(0), want));
    T::pi(T::universe(0), T::pi(f, path))
}

// Q(zs) = Π m B f. Id B (f (recover zs ys m)) (f (inject m)).
fn property(side: Side, d: usize, zs: usize) -> T {
    T::pi(
        side.input(d, zs),
        observed(side, d + 1, |k| v(zs + (k - d))),
    )
}

fn nil(d: usize) -> T {
    ctor(list(v(d + 3)), 0, [])
}

fn cons(d: usize) -> T {
    ctor(list(v(d + 3)), 1, [v(d - 1), v(d - 2)])
}

fn base(side: Side) -> T {
    match side {
        // No left witness at nil. The Empty eliminator binds the witness
        // used by its dependent motive and has exactly zero cases.
        Side::Left => {
            let motive = T::lam(empty(), observed(side, 2, nil));
            T::lam(empty(), induct(v(0), motive, []))
        }
        // On the right, m survives without inspecting ys.
        Side::Right => {
            let want = side.injection(sides(3, nil(3)), v(2));
            lam(
                [member(0, v(0)), T::universe(0), observer(sides(2, nil(2)))],
                T::refl(T::app(v(0), want)),
            )
        }
    }
}

// Prefix h,t,ih; suffix witness,B,f. The left tail branch additionally
// retains the original cons witness between ih and the tail witness.
// Use ih witness B (λ z. f (prepend z)).
fn via_tail(d: usize) -> T {
    let precompose = T::lam(sides(d, v(d - 2)), T::app(v(1), prepend(d + 1, v(0))));
    apply(v(d - 3), [v(2), v(1), precompose])
}

fn step(side: Side) -> T {
    let ih = property(side, 2, 0);
    match side {
        Side::Left => {
            // h,t,ih,m. The target depends on the witness being eliminated.
            let motive = T::lam(in_cons(4), observed(side, 5, cons));
            // h,t,ih,m,e,B,f. Keep the original path e even for neutral h.
            let here = ctor(in_cons(7), 0, [v(2)]);
            let want = side.injection(output(7), here);
            let head = lam(
                [equal(4), T::universe(0), observer(output(6))],
                T::refl(T::app(v(0), want)),
            );
            let tail = lam(
                [member(4, v(2)), T::universe(0), observer(output(6))],
                via_tail(7),
            );
            lam(
                [v(3), list(v(4)), ih, in_cons(3)],
                induct(v(0), motive, [head, tail]),
            )
        }
        Side::Right => lam(
            [
                v(3),
                list(v(4)),
                ih,
                member(3, v(3)),
                T::universe(0),
                observer(output(5)),
            ],
            via_tail(6),
        ),
    }
}

/// Induct on xs, specialize Q at m, then choose the identity observer.
pub(super) fn proof(side: Side) -> T {
    let motive = T::lam(list(v(3)), property(side, 1, 0));
    let general = lam(parameters(), induct(v(1), motive, [base(side), step(side)]));
    let carrier = sides(1, v(2));
    let identity = T::lam(carrier.clone(), v(0));
    // A=4, s=3, xs=2, ys=1, m=0.
    let term = apply(general, [v(4), v(3), v(2), v(1), v(0), carrier, identity]);
    lam(parameters(), T::lam(side.input(0, 1), term))
}

/// Pointwise recovery for any w : Choice (Mem s xs) (Mem s ys).
/// A neutral w need not reduce to either injection.
pub(super) mod tagged {
    use super::super::merge;
    use super::{Side, T, apply, close, induct, lam, parameters, sides, split, v};

    // d binders follow A,s,xs,ys. The occurrence under consideration is
    // always the innermost binder, including inside the dependent motive.
    fn recovery(d: usize) -> T {
        let at = |f, w| apply(f, [v(d + 3), v(d + 2), v(d + 1), v(d), w]);
        let restored = at(split(), at(merge::proof(), v(0)));
        T::id_ty(sides(d, v(d + 1)), restored, v(0))
    }

    /// Π A s xs ys w. split (merge w) = w.
    pub(in crate::list_append_membership) fn statement() -> T {
        close(T::pi(sides(0, v(1)), recovery(1)))
    }

    /// Eliminate w. In each case merge computes to the corresponding
    /// introduction and the existing recovery lemma proves the branch.
    pub(in crate::list_append_membership) fn proof() -> T {
        let motive = T::lam(sides(1, v(2)), recovery(2));
        let cases = [Side::Left, Side::Right]
            .map(|side| apply(super::proof(side), [v(4), v(3), v(2), v(1)]));
        let body = induct(v(0), motive, cases);
        lam(parameters(), T::lam(sides(0, v(1)), body))
    }
}
