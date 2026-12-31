//! The three-list type additionally binds z before the address.
use super::{T, append, choice, close, eliminate, list, mem, merge, split, tag, v};

// d local binders follow A, s, xs, ys, zs. The binary helpers at(d,i)
// and concat(d,i) assume only two lists and must not be used here.
fn member(d: usize, xs: T) -> T {
    mem(v(d + 4), v(d + 3), xs)
}

fn yz(d: usize) -> T {
    append(v(d + 4), v(d + 1), v(d))
}

fn call(op: T, d: usize, xs: T, ys: T, input: T) -> T {
    [v(d + 4), v(d + 3), xs, ys, input]
        .into_iter()
        .fold(op, T::app)
}

#[derive(Clone, Copy)]
enum Form {
    Tagged,
    Joined,
}

impl Form {
    fn suffix(self, d: usize) -> T {
        match self {
            Self::Tagged => choice(member(d, v(d + 1)), member(d, v(d))),
            Self::Joined => member(d, yz(d)),
        }
    }

    fn carrier(self, d: usize) -> T {
        choice(member(d, v(d + 2)), self.suffix(d))
    }

    // Apply the inner binary operation under the right tag. Both the
    // motive and each branch bind one local, independently of each other.
    fn map_suffix(self, d: usize, input: T) -> T {
        let (op, dest) = match self {
            Self::Tagged => (merge(), Self::Joined),
            Self::Joined => (split(), Self::Tagged),
        };
        let out = dest.carrier(d + 1);
        let payload = call(op, d + 1, v(d + 2), v(d + 1), v(0));
        let left = T::lam(member(d, v(d + 2)), tag(out.clone(), 0, v(0)));
        let right = T::lam(self.suffix(d), tag(out.clone(), 1, payload));
        eliminate(input, T::lam(self.carrier(d), out), [left, right])
    }
}

/// Π A s xs ys zs (a : X + (Y + Z)). Id (X + (Y + Z)) (decodeR (encodeR a)) a.
/// X, Y and Z denote membership types. No premise fixes a concrete tag.
pub(crate) fn right_address() -> T {
    // A=5, s=4, xs=3, ys=2, zs=1, a=0.
    let packed = Form::Tagged.map_suffix(1, v(0));
    let joined = call(merge(), 1, v(3), yz(1), packed);
    let outer = call(split(), 1, v(3), yz(1), joined);
    let restored = Form::Joined.map_suffix(1, outer);
    let path = T::id_ty(Form::Tagged.carrier(1), restored, v(0));
    close(T::pi(list(v(3)), T::pi(Form::Tagged.carrier(0), path)))
}
