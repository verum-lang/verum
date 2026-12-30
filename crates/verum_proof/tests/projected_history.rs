//! T6832. Arbitrary-length *projected* histories in verum-native/1.
//! Successful acquire/renew choose any Nat inputs. Successful renew/release
//! require an occupied predecessor. Every refusal preserves the entire projected
//! state. This over-approximates transitions: it does not check owner, fence,
//! clock guards, source code, or the correspondence to machine arithmetic.
#[path = "support/inductives.rs"]
#[allow(dead_code)]
mod fixtures;

use fixtures::{certificate, ctor, induct, nat, succ, zero};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    proof_checker::{DataConstructor, DataField, Level, Term as T},
    proof_checker_nbe,
};

fn v(i: usize) -> T {
    T::var(i)
}

fn field(t: T) -> DataField {
    DataField::Value(Box::new(t))
}

// State = vacant(expiry) | held(expiry). Absence is not the owner value zero.
fn state() -> T {
    T::Data {
        name: "State".into(),
        level: Level::Concrete(0),
        indices: [].into(),
        constructors: [0, 1]
            .map(|_| DataConstructor {
                fields: [field(nat())].into(),
                indices: [].into(),
            })
            .into(),
    }
}

fn vacant(e: T) -> T {
    ctor(state(), 0, [e].into())
}

fn held(e: T) -> T {
    ctor(state(), 1, [e].into())
}

// The kernel reduces 0 + t to t and succ(n) + t to succ(n + t).
fn plus(n: T, t: T) -> T {
    let step = T::lam(nat(), T::lam(nat(), succ(v(0))));
    induct(n, T::lam(nat(), nat()), [t, step].into())
}

#[derive(Clone, Copy)]
enum Release {
    Reset,
    Retain,
}

// Last constructor field is a strictly positive history indexed by the
// predecessor. 'before' is in scope before that field, 'after' after it.
fn rule(first: T, arity: usize, before: T, after: T) -> DataConstructor {
    DataConstructor {
        fields: std::iter::once(field(first))
            .chain((0..arity).map(|_| field(nat())))
            .chain([DataField::RecursiveAt([before].into())])
            .collect(),
        indices: [after].into(),
    }
}

fn history(release: Release) -> T {
    let deadline = match release {
        Release::Reset => zero(),
        Release::Retain => v(3), // old expiry, owner, fence, history
    };
    // Inputs: acquire(owner, now, ttl), renew(owner, fence, now, ttl),
    // release(owner, fence). No shared upper bound on inputs or path length.
    let grant = || held(plus(v(2), v(1)));
    T::Data {
        name: "History".into(),
        level: Level::Concrete(0),
        indices: [state()].into(),
        constructors: [
            DataConstructor {
                fields: [].into(),
                indices: [vacant(zero())].into(),
            },
            rule(state(), 3, v(3), grant()),
            rule(nat(), 4, held(v(4)), grant()),
            rule(nat(), 2, held(v(2)), vacant(deadline)),
            rule(state(), 3, v(3), v(4)),
            rule(state(), 4, v(4), v(5)),
            rule(state(), 2, v(2), v(3)),
        ]
        .into(),
    }
}

// A type, not a host verdict: Inv(V(e)) = (e = 0), Inv(H(e)) = (0 = 0).
fn invariant(s: T) -> T {
    let vacant_case = T::lam(nat(), T::id_ty(nat(), v(0), zero()));
    let held_case = T::lam(nat(), T::id_ty(nat(), zero(), zero()));
    induct(
        s,
        T::lam(state(), T::universe(0)),
        [vacant_case, held_case].into(),
    )
}

fn root(release: Release) -> T {
    T::pi(
        state(),
        T::pi(T::app(history(release), v(0)), invariant(v(1))),
    )
}

#[derive(Clone, Copy)]
enum Derivation {
    Complete,
    MissingRefusal,
    IgnorePrior(usize),
}

fn proof(release: Release, mode: Derivation) -> T {
    let at = |s| T::app(history(release), s);
    let motive = T::lam(state(), T::lam(at(v(0)), invariant(v(1))));
    // Each constructor binds a predecessor (state or held expiry), request
    // parameters, the prior history and its induction hypothesis, in order.
    let branch = |first, arity: usize, index: fn(T) -> T, witness| {
        let ih = T::lam(invariant(index(v(arity + 1))), witness);
        let prior = T::lam(at(index(v(arity))), ih);
        T::lam(first, (0..arity).fold(prior, |body, _| T::lam(nat(), body)))
    };
    let refl = || T::refl(zero());
    let cases = [
        refl(),
        branch(state(), 3, |s| s, refl()),
        branch(nat(), 4, held, refl()),
        branch(nat(), 2, held, refl()),
    ];
    let count = if matches!(mode, Derivation::MissingRefusal) {
        2
    } else {
        3
    };
    let refusals = [3, 4, 2]
        .into_iter()
        .take(count)
        .enumerate()
        .map(|(i, arity)| {
            let witness = match mode {
                Derivation::IgnorePrior(j) if j == i => refl(),
                _ => v(0),
            };
            branch(state(), arity, |s| s, witness)
        });
    let cases = cases.into_iter().chain(refusals).collect();
    T::lam(state(), T::lam(at(v(0)), induct(v(0), motive, cases)))
}

fn check(statement: T, term: T, expected: ReplayOutcome) {
    let certificate = certificate(term, statement.clone());
    if expected == ReplayOutcome::Rejected {
        // A substitution failure normally returns before the second checker.
        // Require its negative control separately, excluding operational failure.
        let err = proof_checker_nbe::verify_certificate(&certificate).unwrap_err();
        assert_eq!(admission::classify_check_failure(&err).0, expected);
    }
    let input = Judgment {
        profile: admission::PROFILE.into(),
        statement,
        certificate,
    };
    let report = admission::replay(&serde_json::to_vec(&input).unwrap());
    assert!(report.is_consistent(), "{report:?}");
    assert_eq!(report.outcome, expected, "{report:?}");
    if expected == ReplayOutcome::Rejected {
        assert_eq!(report.diagnostic.unwrap().stage, "substitution");
    }
}

#[test]
fn induction_needs_the_reset_and_all_three_refusal_hypotheses() {
    use Derivation::*;
    use Release::*;
    use ReplayOutcome::*;

    let approved = root(Reset);
    check(approved.clone(), proof(Reset, Complete), Accepted);
    for broken in [
        MissingRefusal,
        IgnorePrior(0),
        IgnorePrior(1),
        IgnorePrior(2),
    ] {
        check(approved.clone(), proof(Reset, broken), Rejected);
    }
    // Change both the family and the proof context. The release step itself
    // must now derive e = 0 from a held predecessor with arbitrary expiry e.
    check(root(Retain), proof(Retain, Complete), Rejected);
    check(approved, proof(Retain, Complete), Rejected);
}

fn empty() -> T {
    T::Data {
        name: "Empty".into(),
        level: Level::Concrete(0),
        indices: [].into(),
        constructors: [].into(),
    }
}

// Id(1,0) -> Empty by transport along the equality, discriminating Nat's
// constructors through the native eliminator. No trusted disequality.
fn refute_one() -> T {
    let positive = T::lam(nat(), T::lam(T::universe(0), nat()));
    let distinguish = T::lam(
        nat(),
        induct(
            v(0),
            T::lam(nat(), T::universe(0)),
            [empty(), positive].into(),
        ),
    );
    T::lam(
        invariant(vacant(succ(zero()))),
        T::j(distinguish, zero(), v(0)),
    )
}

fn path(release: Release, ttl: T) -> T {
    let h = || history(release);
    let init = ctor(h(), 0, [].into());
    let acquire = ctor(h(), 1, [vacant(zero()), zero(), zero(), ttl, init].into());
    ctor(h(), 3, [succ(zero()), zero(), succ(zero()), acquire].into())
}

#[test]
fn retaining_expiry_has_an_inhabited_counterexample() {
    use Release::*;
    use ReplayOutcome::*;

    // Init; acquire(owner=0, now=0, ttl=1); release(owner=0, fence=1).
    // The constructor arguments record requests. Eligibility is a separate
    // obligation in the full state machine; this test checks the projection.
    let one = || succ(zero());
    let bad = vacant(one());
    let violation = |release| {
        T::sigma(
            T::app(history(release), bad.clone()),
            T::pi(invariant(bad.clone()), empty()),
        )
    };
    let witness = |release, ttl| T::pair(path(release, ttl), refute_one());
    check(
        T::app(history(Reset), vacant(zero())),
        path(Reset, one()),
        Accepted,
    );
    check(violation(Retain), witness(Retain, one()), Accepted);
    check(violation(Reset), witness(Reset, one()), Rejected);
    // Unrelated prior index: expiry 0 no longer matches the release's 1.
    check(violation(Retain), witness(Retain, zero()), Rejected);
}
