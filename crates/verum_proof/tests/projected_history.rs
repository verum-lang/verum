//! T6832. Arbitrary-length *projected* histories in verum-native/1.
//! Successful acquire/renew choose any Nat inputs. Successful renew/release
//! require an occupied predecessor. Every refusal preserves the entire projected
//! state. This over-approximates transitions: it does not check owner, fence,
//! clock guards, source code, or the correspondence to machine arithmetic.
#[path = "support/inductives.rs"]
#[allow(dead_code)]
mod fixtures;

#[path = "projected_history/clock.rs"]
mod clock;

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

// An independently constructed reference, fixed before generating terms.
// The five full closed types include both release rules in separate families.
// They are data, not a verdict. Never regenerate this file from a candidate.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Reviewed {
    reset: T,
    retained: T,
    reset_path: T,
    retained_violation: T,
    reset_violation: T,
}

fn reviewed() -> Reviewed {
    serde_json::from_slice(include_bytes!("fixtures/projected_history.json")).unwrap()
}

#[cfg(feature = "process")]
fn supervised(approved: &T, bytes: &[u8], local: &admission::Report) {
    use std::path::Path;
    use verum_proof::{
        limits::ReplayLimits, process::effective_limits, projection::replay_supervised_at,
    };

    let worker = Path::new(env!("CARGO_BIN_EXE_verum-proof"));
    let policy = ReplayLimits::default();
    let installed = effective_limits(policy.process);
    let mut checked = replay_supervised_at(approved, worker, bytes, policy);
    assert!(checked.is_consistent(), "{checked:?}");
    assert_eq!(checked.profile, "verum-native/1");
    assert_eq!(checked.checker, admission::checker_identity());
    assert_eq!(checked.limits, policy.admission);
    let receipt = checked.worker.take().expect("missing supervisor receipt");
    assert_eq!(receipt.requested, policy);
    #[cfg(unix)]
    {
        // Compare with the actual inherited ceilings. In particular, macOS
        // does not install an address-space limit and may cap stack below 16 MiB.
        assert_eq!(receipt.installed, Some(installed.unwrap()));
        assert_eq!(&checked, local);
    }
    #[cfg(not(unix))]
    {
        let _ = local;
        assert!(installed.is_err());
        assert!(receipt.installed.is_none());
        assert_eq!(checked.outcome, ReplayOutcome::Inconclusive);
        let d = checked.diagnostic.unwrap();
        assert_eq!(
            (d.stage.as_str(), d.code.as_str()),
            ("process", "sandbox_unavailable"),
        );
    }
}

fn check(approved: &T, statement: T, term: T, rejection: Option<&str>) {
    assert_eq!(
        &statement, approved,
        "generated root differs from the reviewed type",
    );
    let certificate = certificate(term, statement.clone());
    let expected = if rejection.is_some() {
        // A substitution failure normally returns before the second checker.
        // Require its negative control separately, excluding operational failure.
        let err = proof_checker_nbe::verify_certificate(&certificate).unwrap_err();
        assert_eq!(
            admission::classify_check_failure(&err).0,
            ReplayOutcome::Rejected,
        );
        ReplayOutcome::Rejected
    } else {
        ReplayOutcome::Accepted
    };
    let input = Judgment {
        profile: admission::PROFILE.into(),
        statement,
        certificate,
    };
    let bytes = serde_json::to_vec(&input).unwrap();
    let report = admission::replay(&bytes);
    assert!(report.is_consistent(), "{report:?}");
    assert_eq!(report.profile, "verum-native/1");
    assert_eq!(report.checker, admission::checker_identity());
    assert_eq!(report.limits, verum_proof::limits::AdmissionLimits::default());
    assert!(report.worker.is_none());
    assert_eq!(report.outcome, expected, "{report:?}");
    let diagnostic = report
        .diagnostic
        .as_ref()
        .map(|d| (d.stage.as_str(), d.code.as_str()));
    assert_eq!(diagnostic, rejection.map(|code| ("substitution", code)));
    #[cfg(feature = "process")]
    supervised(approved, &bytes, &report);
}

#[test]
fn induction_needs_the_reset_and_all_three_refusal_hypotheses() {
    use Derivation::*;
    use Release::*;

    let pins = reviewed();
    let reset = root(Reset);
    check(&pins.reset, reset.clone(), proof(Reset, Complete), None);
    check(
        &pins.reset,
        reset.clone(),
        proof(Reset, MissingRefusal),
        Some("invalid_inductive"),
    );
    for i in 0..3 {
        check(
            &pins.reset,
            reset.clone(),
            proof(Reset, IgnorePrior(i)),
            Some("type_mismatch"),
        );
    }
    // Change both the family and the proof context. The release step itself
    // must now derive e = 0 from a held predecessor with arbitrary expiry e.
    check(
        &pins.retained,
        root(Retain),
        proof(Retain, Complete),
        Some("type_mismatch"),
    );
    check(
        &pins.reset,
        reset,
        proof(Retain, Complete),
        Some("type_mismatch"),
    );
}

fn empty() -> T {
    T::Data {
        name: "Empty".into(),
        level: Level::Concrete(0),
        indices: [].into(),
        constructors: [].into(),
    }
}

// Map zero to Empty, all successors to Nat through the native eliminator.
fn positive_predicate() -> T {
    let positive = T::lam(nat(), T::lam(T::universe(0), nat()));
    T::lam(
        nat(),
        induct(
            v(0),
            T::lam(nat(), T::universe(0)),
            [empty(), positive].into(),
        ),
    )
}

// Id(1,0) -> Empty by transport. No trusted disequality.
fn refute_one() -> T {
    T::lam(
        invariant(vacant(succ(zero()))),
        T::j(positive_predicate(), zero(), v(0)),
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

    let pins = reviewed();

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
        &pins.reset_path,
        T::app(history(Reset), vacant(zero())),
        path(Reset, one()),
        None,
    );
    check(
        &pins.retained_violation,
        violation(Retain),
        witness(Retain, one()),
        None,
    );
    check(
        &pins.reset_violation,
        violation(Reset),
        witness(Reset, one()),
        Some("type_mismatch"),
    );
    // Unrelated prior index: expiry 0 no longer matches the release's 1.
    check(
        &pins.retained_violation,
        violation(Retain),
        witness(Retain, zero()),
        Some("type_mismatch"),
    );
}

#[cfg(feature = "process")]
#[test]
fn valid_retained_counterexample_cannot_replace_a_reset_judgment() {
    use std::path::Path;
    use verum_proof::projection::replay_supervised_at;

    let pins = reviewed();
    let term = T::pair(path(Release::Retain, succ(zero())), refute_one());
    let input = Judgment {
        profile: admission::PROFILE.into(),
        statement: pins.retained_violation.clone(),
        certificate: certificate(term, pins.retained_violation),
    };
    let bytes = serde_json::to_vec(&input).unwrap();
    assert_eq!(admission::replay(&bytes).outcome, ReplayOutcome::Accepted);
    // A complete valid statement/proof swap must be rejected before launch.
    let absent = Path::new(env!("CARGO_BIN_EXE_verum-proof")).with_file_name("absent-worker");
    let report = replay_supervised_at(&pins.reset_violation, &absent, &bytes, Default::default());
    assert!(report.is_consistent() && !report.accepted);
    assert_eq!(report.outcome, ReplayOutcome::Rejected);
    assert!(report.worker.is_none());
    let diagnostic = report.diagnostic.unwrap();
    assert_eq!(diagnostic.stage, "statement");
    assert_eq!(diagnostic.code, "projection_mismatch");
}
