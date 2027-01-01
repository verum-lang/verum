//! Closed intensional judgments about membership under list concatenation.
//!
//! A witness consists of a constructor path and an equality at the selected
//! position. A repeated element can therefore have several different witnesses.
//! The declarations of List, Empty and Choice and both folds are in the terms.
//! These judgments concern only those definitions. Consumers own the translation
//! from their source language and the independent approval of the complete type.
use crate::{
    admission::{Judgment, PROFILE},
    proof_checker::{Certificate, DataField, Level, Term, Term as T, Term::Var as v},
};

mod address;
pub mod binding;
mod merge;
mod right;
mod roundtrip;
mod split;

/// Each law quantifies over a small type A, an element s and arbitrary lists.
/// Split and merge retain the precise occurrence witness, including its tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Law {
    /// Membership in x implies membership in x ++ y.
    RetainLeft,
    /// Membership in y implies membership in x ++ y.
    RetainRight,
    /// Recover the tagged source of a witness in x ++ y.
    Split,
    /// Embed a tagged witness into x ++ y.
    Merge,
    /// Splitting the left introduction recovers the original left witness.
    RecoverLeft,
    /// Splitting the right introduction recovers the original right witness.
    RecoverRight,
    /// Merging after splitting recovers any witness in x ++ y.
    RecoverJoined,
    /// Splitting after merging recovers any tagged witness.
    RecoverTagged,
    /// Encoding and decoding x ++ (y ++ z) recovers any of the three addresses.
    RecoverAddress,
}

impl Law {
    fn builders(self) -> (fn() -> Term, fn() -> Term) {
        use roundtrip::Side;
        match self {
            Self::RetainLeft => (statement, proof),
            Self::RetainRight => (right::statement, right::proof),
            Self::Split => (split::statement, split::proof),
            Self::Merge => (merge::statement, merge::proof),
            Self::RecoverLeft => (
                || roundtrip::statement(Side::Left),
                || roundtrip::proof(Side::Left),
            ),
            Self::RecoverRight => (
                || roundtrip::statement(Side::Right),
                || roundtrip::proof(Side::Right),
            ),
            Self::RecoverJoined => (roundtrip::joined::statement, roundtrip::joined::proof),
            Self::RecoverTagged => (roundtrip::tagged::statement, roundtrip::tagged::proof),
            Self::RecoverAddress => (address::statement, address::proof),
        }
    }

    /// Construct the closed type without requesting evidence.
    pub fn statement(self) -> Term {
        let (build, _) = self.builders();
        build()
    }

    /// Produce a candidate. Replay it against a separately approved type.
    pub fn produce(self) -> Judgment {
        let (statement, proof) = self.builders();
        let statement = statement();
        Judgment {
            profile: PROFILE.into(),
            certificate: Certificate {
                term: proof(),
                claimed_type: statement.clone(),
                metadata: Default::default(),
            },
            statement,
        }
    }
}

fn parameters() -> [T; 4] {
    [T::universe(0), v(0), list(v(1)), list(v(2))]
}

fn close(body: T) -> T {
    parameters()
        .into_iter()
        .rev()
        .fold(body, |b, a| T::pi(a, b))
}

fn lam<const N: usize>(domains: [T; N], body: T) -> T {
    domains.into_iter().rev().fold(body, |b, a| T::lam(a, b))
}

fn apply<const N: usize>(f: T, args: [T; N]) -> T {
    args.into_iter().fold(f, T::app)
}

/// List of small elements. Constructor 0 is nil, constructor 1 is cons.
fn list(element: T) -> T {
    T::Data {
        name: "List".into(),
        level: Level::Concrete(0),
        indices: vec![],
        constructors: vec![
            vec![].into(),
            vec![DataField::Value(Box::new(element)), DataField::Recursive].into(),
        ],
    }
}

fn empty() -> T {
    T::Data {
        name: "Empty".into(),
        level: Level::Concrete(0),
        indices: vec![],
        constructors: vec![],
    }
}

fn choice(head: T, tail: T) -> T {
    T::Data {
        name: "Choice".into(),
        level: Level::Concrete(0),
        indices: vec![],
        constructors: [head, tail]
            .map(|ty| vec![DataField::Value(Box::new(ty))].into())
            .into_iter()
            .collect(),
    }
}

fn ctor<const N: usize>(data: T, constructor: usize, args: [T; N]) -> T {
    T::Construct {
        data: Box::new(data),
        constructor,
        args: args.into(),
    }
}

fn induct<const N: usize>(scrutinee: T, motive: T, cases: [T; N]) -> T {
    T::Induct {
        scrutinee: Box::new(scrutinee),
        motive: Box::new(motive),
        cases: cases.into(),
    }
}

/// Closed function taking A, xs, ys. Fold xs with nil ↦ ys and cons ↦ cons.
fn append() -> T {
    let step = lam(
        [v(2), list(v(3)), list(v(4))],
        ctor(list(v(5)), 1, [v(2), v(0)]),
    );
    lam(
        [T::universe(0), list(v(0)), list(v(1))],
        induct(v(1), T::lam(list(v(2)), list(v(3))), [v(0), step]),
    )
}

/// Closed function taking A, s, xs. Membership is Empty at nil, and
/// Choice (Id A s h) (Mem A s t) at cons h t. Repeated occurrences stay distinct.
fn mem() -> T {
    let step = lam(
        [v(2), list(v(3)), T::universe(0)],
        choice(T::id_ty(v(5), v(4), v(2)), v(0)),
    );
    lam(
        [T::universe(0), v(0), list(v(1))],
        induct(v(0), T::lam(list(v(2)), T::universe(0)), [empty(), step]),
    )
}

// d counts local binders after A, s, xs, ys. ys is always at index d.
fn member(d: usize, xs: T) -> T {
    apply(mem(), [v(d + 3), v(d + 2), xs])
}

fn after(d: usize, xs: usize) -> T {
    member(d, apply(append(), [v(d + 3), v(xs), v(d)]))
}

fn retains(d: usize, xs: usize) -> T {
    T::pi(member(d, v(xs)), after(d + 1, xs + 1))
}

/// Closed target ∀ A s xs ys, Mem A s xs → Mem A s (append A xs ys).
/// The construction does not inspect any certificate or proof.
fn statement() -> T {
    close(retains(0, 1))
}

/// Closed structural proof. Apply to A, s, xs, ys and a witness in xs.
fn proof() -> T {
    let motive = T::lam(list(v(3)), retains(1, 0));
    // No member can inhabit Empty. The target reduces to Mem A s ys.
    let absurd = T::lam(empty(), member(2, v(2)));
    let nil = T::lam(empty(), induct(v(0), absurd, []));

    // Step locals h, t, ih, membership. A final binder carries either
    // the original head equality or the tail witness consumed by ih.
    let equal = |d: usize| T::id_ty(v(d + 3), v(d + 2), v(d - 1));
    let input = |d: usize| choice(equal(d), member(d, v(d - 2)));
    let output = choice(equal(5), after(5, 3));
    let head = T::lam(equal(4), ctor(output.clone(), 0, [v(0)]));
    let tail = T::lam(
        member(4, v(2)),
        ctor(output.clone(), 1, [T::app(v(2), v(0))]),
    );
    let step = lam(
        [v(3), list(v(4)), retains(2, 0), input(3)],
        induct(v(0), T::lam(input(4), output), [head, tail]),
    );
    lam(parameters(), induct(v(1), motive, [nil, step]))
}
