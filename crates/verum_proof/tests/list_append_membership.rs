//! Structural list induction in the intensional native profile. Every datatype,
//! reduction and case is in the judgment. No premise supplies append or retention.
#[path = "support/inductives.rs"]
#[allow(dead_code)]
mod fixtures;
#[path = "list_append_membership/laws.rs"]
mod laws;
use fixtures::{certificate, ctor, induct, list, nat, succ, zero};
use verum_proof::{
    admission::{self, Judgment, PROFILE, ReplayOutcome},
    proof_checker::{Certificate, DataField, Level, Term as T},
    proof_checker_nbe,
};

fn v(index: usize) -> T {
    T::var(index)
}
fn lam<const N: usize>(domains: [T; N], body: T) -> T {
    domains.into_iter().rev().fold(body, |b, a| T::lam(a, b))
}
fn apply<const N: usize>(f: T, args: [T; N]) -> T {
    args.into_iter().fold(f, T::app)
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

// append A xs ys = fold xs ys (fun h t ih => cons h ih).
fn append() -> T {
    let step = lam(
        [v(2), list(v(3)), list(v(4))],
        ctor(list(v(5)), 1, vec![v(2), v(0)]),
    );
    lam(
        [T::universe(0), list(v(0)), list(v(1))],
        induct(v(1), T::lam(list(v(2)), list(v(3))), vec![v(0), step]),
    )
}

// Mem A s [] = Empty. Mem A s (h :: t) = Choice (s = h) (Mem A s t).
// Type-valued recursion uses the very same eliminator as append.
fn mem() -> T {
    let step = lam(
        [v(2), list(v(3)), T::universe(0)],
        choice(T::id_ty(v(5), v(4), v(2)), v(0)),
    );
    lam(
        [T::universe(0), v(0), list(v(1))],
        induct(v(0), T::lam(list(v(2)), T::universe(0)), vec![empty(), step]),
    )
}

// Outer binders in order: A, s, xs, ys. d counts additional local binders.
// A suffix index of 1 is a deliberately different theorem with xs in place of ys.
fn member(d: usize, xs: T) -> T {
    apply(mem(), [v(d + 3), v(d + 2), xs])
}
fn after(d: usize, xs: usize, suffix: usize) -> T {
    member(d, apply(append(), [v(d + 3), v(xs), v(d + suffix)]))
}
fn retains(d: usize, xs: usize, suffix: usize) -> T {
    T::pi(member(d, v(xs)), after(d + 1, xs + 1, suffix))
}
fn statement(suffix: usize) -> T {
    let root = retains(0, 1, suffix);
    T::pi(
        T::universe(0),
        T::pi(v(0), T::pi(list(v(1)), T::pi(list(v(2)), root))),
    )
}

#[derive(Clone, Copy, PartialEq)]
enum Branches {
    Both,
    MissingTail,
    IgnoreInduction,
    InventHead,
}

fn proof(suffix: usize, branches: Branches) -> T {
    let motive = T::lam(list(v(3)), retains(1, 0, suffix));
    // Nil: no member can inhabit Empty. The codomain uses append [] ys = ys.
    let absurd = T::lam(empty(), member(2, v(2 + suffix)));
    let nil = T::lam(empty(), induct(v(0), absurd, vec![]));

    // Step locals: h, t, ih, membership. Eliminating membership introduces
    // one more binder carrying either the head equality or a tail witness.
    let equal = |d: usize| T::id_ty(v(d + 3), v(d + 2), v(d - 1));
    let input = |d: usize| choice(equal(d), member(d, v(d - 2)));
    let output = choice(equal(5), after(5, 3, suffix));
    let head = match branches {
        Branches::InventHead => T::refl(v(4)),
        _ => v(0),
    };
    let mut cases = vec![T::lam(equal(4), ctor(output.clone(), 0, vec![head]))];
    if branches != Branches::MissingTail {
        let tail = match branches {
            Branches::IgnoreInduction => v(0),
            _ => T::app(v(2), v(0)),
        };
        cases.push(T::lam(member(4, v(2)), ctor(output.clone(), 1, vec![tail])));
    }
    let step = lam(
        [v(3), list(v(4)), retains(2, 0, suffix), input(3)],
        induct(v(0), T::lam(input(4), output), cases),
    );
    lam(
        [T::universe(0), v(0), list(v(1)), list(v(2))],
        induct(v(1), motive, vec![nil, step]),
    )
}

fn replay(statement: T, certificate: Certificate) -> admission::Report {
    let bytes = serde_json::to_vec(&Judgment {
        profile: PROFILE.into(),
        statement,
        certificate,
    })
    .unwrap();
    let report = admission::replay(&bytes);
    assert!(report.is_consistent(), "{report:?}");
    report
}

#[test]
fn left_membership_needs_both_branches_and_the_exact_suffix() {
    let expected = statement(0);
    let valid = certificate(proof(0, Branches::Both), expected.clone());
    let report = replay(expected.clone(), valid);
    assert_eq!(report.outcome, ReplayOutcome::Accepted, "{report:?}");

    for branches in [Branches::MissingTail, Branches::IgnoreInduction, Branches::InventHead] {
        let bad = certificate(proof(0, branches), expected.clone());
        let err = proof_checker_nbe::verify_certificate(&bad).unwrap_err();
        assert_eq!(admission::classify_check_failure(&err).0, ReplayOutcome::Rejected);
        let report = replay(expected.clone(), bad);
        assert_eq!(report.outcome, ReplayOutcome::Rejected, "{report:?}");
        assert_eq!(report.diagnostic.unwrap().stage, "substitution");
    }

    // A valid derivation for append xs xs does not discharge append xs ys.
    let other = certificate(proof(1, Branches::Both), statement(1));
    let report = replay(statement(1), other.clone());
    assert_eq!(report.outcome, ReplayOutcome::Accepted, "{report:?}");
    let report = replay(expected.clone(), other.clone());
    assert_eq!(report.outcome, ReplayOutcome::Rejected);
    assert_eq!(report.diagnostic.unwrap().code, "statement_mismatch");
    let relabelled = certificate(other.term, expected.clone());
    let report = replay(expected, relabelled);
    assert_eq!(report.outcome, ReplayOutcome::Rejected, "{report:?}");
    assert_eq!(report.diagnostic.unwrap().stage, "substitution");
}

#[test]
fn a_real_tail_witness_survives_a_nonempty_suffix() {
    // 0 belongs to [1,0] via there(here(refl 0)). Appending [1] reduces
    // to [1,0,1] and the result is checked at that explicit list.
    let nil = || ctor(list(nat()), 0, vec![]);
    let cons = |x, xs| ctor(list(nat()), 1, vec![x, xs]);
    let one = || succ(zero());
    let here = choice(T::id_ty(nat(), zero(), zero()), empty());
    let there = choice(T::id_ty(nat(), zero(), one()), here.clone());
    let witness = ctor(there, 1, vec![ctor(here, 0, vec![T::refl(zero())])]);
    let xs = cons(one(), cons(zero(), nil()));
    let ys = cons(one(), nil());
    let result = cons(one(), cons(zero(), ys.clone()));
    let ty = apply(mem(), [nat(), zero(), result]);
    let term = apply(proof(0, Branches::Both), [nat(), zero(), xs, ys, witness]);
    // Force iota reduction of the proof as well as its result type. The
    // target witness is built directly and contains neither fold.
    let last = choice(T::id_ty(nat(), zero(), one()), empty());
    let middle = choice(T::id_ty(nat(), zero(), zero()), last);
    let first = choice(T::id_ty(nat(), zero(), one()), middle.clone());
    let kept = ctor(first, 1, vec![ctor(middle, 0, vec![T::refl(zero())])]);
    let expected = T::id_ty(ty, term, kept.clone());
    let report = replay(expected.clone(), certificate(T::refl(kept), expected));
    assert_eq!(report.outcome, ReplayOutcome::Accepted, "{report:?}");
}
