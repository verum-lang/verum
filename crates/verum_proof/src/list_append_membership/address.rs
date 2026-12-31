//! Recover any tagged witness in the right-associated concatenation.
//! The judgment preserves the complete local path in x, y or z.
use super::{
    T, append, apply, choice, close, ctor, induct, lam, list, mem, merge, parameters,
    roundtrip::tagged, split, v,
};

// Under A,s,x,y,z and d more binders the indices are d+4,d+3,d+2,d+1,d.
fn member(d: usize, seq: T) -> T {
    apply(mem(), [v(d + 4), v(d + 3), seq])
}

fn suffix(d: usize) -> T {
    apply(append(), [v(d + 4), v(d + 1), v(d)])
}

fn x(d: usize) -> T {
    member(d, v(d + 2))
}

fn pair(d: usize) -> T {
    choice(member(d, v(d + 1)), member(d, v(d)))
}

fn address(d: usize) -> T {
    choice(x(d), pair(d))
}

fn compressed(d: usize) -> T {
    choice(x(d), member(d, suffix(d)))
}

fn inner(d: usize, f: T, w: T) -> T {
    apply(f, [v(d + 4), v(d + 3), v(d + 1), v(d), w])
}

fn outer(d: usize, f: T, w: T) -> T {
    apply(f, [v(d + 4), v(d + 3), v(d + 2), suffix(d), w])
}

// The domain of the right branch is at d. Each branch and the motive
// bind exactly one value, so the complete output type is at d+1.
fn map_right(d: usize, w: T, domain: T, out: T, f: T) -> T {
    let motive = T::lam(choice(x(d), domain.clone()), out.clone());
    let left = T::lam(x(d), ctor(out.clone(), 0, [v(0)]));
    let right = T::lam(domain, ctor(out, 1, [inner(d + 1, f, v(0))]));
    induct(w, motive, [left, right])
}

// In the statement keep the exact reviewed functions. In the term only,
// the checked Let context is [law, merge, split, A, s, x, y, z, ...].
#[derive(Clone, Copy)]
enum Ops {
    Literal,
    Local,
}

impl Ops {
    fn merge(self, d: usize) -> T {
        match self {
            Self::Literal => merge::proof(),
            Self::Local => v(d + 6),
        }
    }

    fn split(self, d: usize) -> T {
        match self {
            Self::Literal => split::proof(),
            Self::Local => v(d + 5),
        }
    }

    fn pack(self, d: usize, w: T) -> T {
        // The operator occurrence is under the right branch binder.
        map_right(d, w, pair(d), compressed(d + 1), self.merge(d + 1))
    }

    fn unpack(self, d: usize, w: T) -> T {
        map_right(
            d,
            w,
            member(d, suffix(d)),
            address(d + 1),
            self.split(d + 1),
        )
    }

    fn b(self, d: usize, a: T) -> T {
        let joined = outer(d, self.merge(d), self.pack(d, a));
        outer(d, self.split(d), joined)
    }
}

/// Π A s x y z a. Id W (unpack (b a)) a, W = X + (Y + Z).
pub(super) fn statement() -> T {
    let endpoint = Ops::Literal.unpack(1, Ops::Literal.b(1, v(0)));
    let path = T::id_ty(address(1), endpoint, v(0));
    close(T::pi(list(v(3)), T::pi(address(0), path)))
}

fn law(d: usize) -> T {
    v(d + 7)
}

// R (split[y,z] (merge[y,z] q)).
fn restored_right(d: usize, q: T) -> T {
    let joined = inner(d, Ops::Local.merge(d), q);
    ctor(address(d), 1, [inner(d, Ops::Local.split(d), joined)])
}

// Under law,merge,split,A,s,x,y,z,a,q. Lift the inner equality through R by J.
// Under the motive binder r, q has moved to 1 and r is at 0.
fn right_path() -> T {
    let rhs = ctor(address(3), 1, [v(0)]);
    let motive = T::lam(pair(2), T::id_ty(address(3), restored_right(3, v(1)), rhs));
    let base = T::refl(restored_right(2, v(0)));
    T::j(motive, base, inner(2, law(2), v(0)))
}

// Under law,merge,split,A,s,x,y,z,a. Eliminate a, including the neutral right payload.
fn local_inverse() -> T {
    let result = T::id_ty(
        address(2),
        Ops::Local.unpack(2, Ops::Local.pack(2, v(0))),
        v(0),
    );
    let motive = T::lam(address(1), result);
    let left = T::lam(x(1), T::refl(ctor(address(2), 0, [v(0)])));
    let right = T::lam(pair(1), right_path());
    induct(v(0), motive, [left, right])
}

// The outer instance gives b(a) = pack(a). J with C(r) = (r = b(a))
// reverses this path before the final transport. Under r the original a is 1.
fn reverse_outer() -> T {
    let path = outer(1, law(1), Ops::Local.pack(1, v(0)));
    let motive = T::lam(
        compressed(1),
        T::id_ty(compressed(2), v(0), Ops::Local.b(2, v(1))),
    );
    T::j(motive, T::refl(Ops::Local.b(1, v(0))), path)
}

/// Transport unpack(pack a) = a along pack(a) = b(a). The shared law is a
/// closed proof included in full, never a premise of the external statement.
pub(super) fn proof() -> T {
    let family = T::lam(
        compressed(1),
        T::id_ty(address(2), Ops::Local.unpack(2, v(0)), v(1)),
    );
    let path = T::j(family, local_inverse(), reverse_outer());
    let body = lam(parameters(), T::lam(list(v(3)), T::lam(address(0), path)));
    let define = |value, body| T::Let {
        value: Box::new(value),
        body: Box::new(body),
    };
    define(
        tagged::proof(),
        define(merge::proof(), define(split::proof(), body)),
    )
}
