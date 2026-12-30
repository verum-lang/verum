//! T6831. The bound-zero lemma for arbitrary Nat, with no host numeral search.
//! This does not yet identify min(t, r), the source contract or a minimal core.
#[path = "support/inductives.rs"]
#[allow(dead_code)]
mod fixtures;

#[cfg(feature = "process")]
#[path = "support/supervised.rs"]
mod supervised;

use fixtures::{certificate, induct, nat, succ, zero};
use verum_proof::{
    admission::{self, Judgment, PROFILE, ReplayOutcome},
    proof_checker::{Level, Term as T},
    proof_checker_nbe,
};

fn v(i: usize) -> T {
    T::var(i)
}

fn empty() -> T {
    T::Data {
        name: "Empty".into(),
        level: Level::Concrete(0),
        indices: [].into(),
        constructors: [].into(),
    }
}

fn equals_zero(d: T) -> T {
    T::id_ty(nat(), d, zero())
}

// LE(0, r) = Id(0, 0), LE(succ d, 0) = Empty,
// LE(succ d, succ r) = LE(d, r). The kernel checks both recursors.
fn le(d: T, r: T) -> T {
    let family = || T::pi(nat(), T::universe(0));
    let base = T::lam(nat(), equals_zero(zero()));
    // Locals d, outer IH, right, predecessor of right, inner IH.
    let next = T::lam(nat(), T::lam(T::universe(0), T::app(v(3), v(1))));
    let right = induct(v(0), T::lam(nat(), T::universe(0)), [empty(), next].into());
    let step = T::lam(nat(), T::lam(family(), T::lam(nat(), right)));
    T::app(induct(d, T::lam(nat(), family()), [base, step].into()), r)
}

// In context d : Nat, with a closed right endpoint.
fn conclusion(r: T) -> T {
    T::pi(le(v(0), r), equals_zero(v(1)))
}

fn le_zero() -> T {
    let base = T::lam(equals_zero(zero()), T::refl(zero()));
    // In the successor case LE(succ d, 0) reduces to Empty. Eliminate
    // that witness, with d under the IH, the witness and the motive binder.
    let absurd = T::lam(empty(), equals_zero(succ(v(3))));
    let impossible = T::lam(empty(), induct(v(0), absurd, [].into()));
    let step = T::lam(nat(), T::lam(conclusion(zero()), impossible));
    let motive = T::lam(nat(), conclusion(zero()));
    T::lam(nat(), induct(v(0), motive, [base, step].into()))
}

fn check(statement: T, term: T, expected: ReplayOutcome) {
    let certificate = certificate(term, statement.clone());
    if expected == ReplayOutcome::Rejected {
        // Admission stops at the first error. Require a genuine refusal
        // from the independent normalizer too, excluding resource failures.
        let err = proof_checker_nbe::verify_certificate(&certificate).unwrap_err();
        assert_eq!(admission::classify_check_failure(&err).0, expected);
    }
    let encoded = serde_json::to_vec(&Judgment {
        profile: PROFILE.into(),
        statement: statement.clone(),
        certificate,
    })
    .unwrap();
    let report = admission::replay(&encoded);
    assert!(report.is_consistent(), "{report:?}");
    assert_eq!(report.checker, admission::checker_identity());
    assert_eq!(report.outcome, expected, "{report:?}");
    #[cfg(feature = "process")]
    supervised::check(&statement, &encoded, &report);
    if expected == ReplayOutcome::Rejected {
        assert_eq!(report.diagnostic.unwrap().stage, "substitution");
    }
}

#[test]
fn zero_upper_bound_forces_zero_for_every_natural() {
    use ReplayOutcome::{Accepted, Rejected};
    check(T::pi(nat(), conclusion(zero())), le_zero(), Accepted);

    // Incompatible with the fixed negative goal d != 0, for arbitrary d.
    let denied = T::pi(equals_zero(v(1)), empty());
    let conflict = T::pi(
        nat(),
        T::pi(le(v(0), zero()), T::pi(denied.clone(), empty())),
    );
    let equality = T::app(T::app(le_zero(), v(2)), v(1));
    let body = T::lam(denied, T::app(v(0), equality));
    let proof = T::lam(nat(), T::lam(le(v(0), zero()), body));
    check(conflict, proof, Accepted);

    // Weaken only the removable bound to 1. Do not change the fixed goal.
    let one = || succ(zero());
    check(T::pi(nat(), conclusion(one())), le_zero(), Rejected);

    // An actual countermodel, not an inference from rejection. At d = 1,
    // transport LE(1, 1) along 1 = 0 into the empty fiber LE(1, 0).
    let row = T::sigma(le(v(0), one()), T::pi(equals_zero(v(1)), empty()));
    let motive = T::lam(nat(), le(one(), v(0)));
    let absurd = T::j(motive, T::refl(zero()), v(0));
    let distinct = T::lam(equals_zero(one()), absurd);
    let witness = T::pair(one(), T::pair(T::refl(zero()), distinct));
    check(T::sigma(nat(), row), witness, Accepted);
}
