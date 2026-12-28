//! Check a factored native proof against its original, unfactored Pi type.
//! This constructs proof terms directly. It does not test source elaboration.
use verum_proof::{
    admission::{self, AdmissionLimits, Judgment, ReplayOutcome},
    proof_checker::{Certificate, Foundation, Term},
};

// m types A0 .. A(m-1), followed by r0 : A0 and ri : A(i-1) → Ai.
// The codomain of each arrow is under one additional binder.
fn arrow(index: usize) -> Term {
    Term::pi(Term::var(index), Term::var(index))
}

fn statement(m: usize) -> Term {
    let mut result = Term::var(m);
    for _ in 1..m {
        result = Term::pi(arrow(m), result);
    }
    result = Term::pi(Term::var(m - 1), result);
    for _ in 0..m {
        result = Term::pi(Term::universe(0), result);
    }
    result
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Change {
    None,
    WrongInput(usize),
    WrongBridge,
    UnshiftedDomain,
}

// A balanced interval exposes only its last witness to the next interval.
// Each half has at most 32 leaves, so construction needs at most five splits.
fn derive(lo: usize, hi: usize, end: usize, locals: usize, change: Change) -> Term {
    if hi == lo + 1 {
        let rule = end - 1 - lo + locals;
        if lo == 0 {
            return Term::var(rule);
        }
        let witness = if change == Change::WrongInput(lo) {
            rule
        } else if locals == 0 {
            end - lo // x, just below the continuation's rule parameters
        } else {
            0 // immediately preceding checked definition
        };
        return Term::app(Term::var(rule), Term::var(witness));
    }
    let k = (lo + hi) / 2;
    Term::Let {
        value: Box::new(derive(lo, k, end, locals, change)),
        body: Box::new(derive(k, hi, end, locals + 1, change)),
    }
}

fn factored(n: usize, change: Change) -> Judgment {
    assert!((59..=62).contains(&n));
    let m = n + 2;
    let split = m / 2;
    // The suffix captures the types and one proof x. None of the prefix
    // rules is in scope here. Their removal shifts every suffix domain.
    let mut suffix = derive(split, m, m, 0, change);
    for i in (split..m).rev() {
        let index = if i == split && change == Change::UnshiftedDomain {
            m
        } else {
            m + 1 - split
        };
        suffix = Term::lam(arrow(index), suffix);
    }
    let continuation = Term::lam(Term::var(m - split), suffix);
    // The prefix sees the extra definition k below all its parameters.
    let witness = if change == Change::WrongBridge {
        Term::var(split - 1)
    } else {
        derive(0, split, split, 0, change)
    };
    let mut prefix = Term::app(Term::var(split), witness);
    for _ in 1..split {
        prefix = Term::lam(arrow(m + 1), prefix);
    }
    let mut term = Term::Let {
        value: Box::new(continuation),
        body: Box::new(Term::lam(Term::var(m), prefix)),
    };
    for _ in 0..m {
        term = Term::lam(Term::universe(0), term);
    }
    let statement = statement(m);
    Judgment {
        profile: admission::PROFILE.into(),
        statement: statement.clone(),
        certificate: Certificate {
            term,
            claimed_type: statement,
            metadata: Default::default(),
        },
    }
}

#[test]
fn the_exact_goal_fits_at_its_own_depth_with_a_checked_continuation() {
    for n in 59..=61 {
        let judgment = factored(n, Change::None);
        let bytes = serde_json::to_vec(&judgment).unwrap();
        let depth = 2 * (n + 2) + 1;
        assert!(depth <= admission::MAX_DEPTH);
        let check = |max_depth| {
            admission::replay_with_limits(
                &bytes,
                Foundation::Intensional,
                AdmissionLimits {
                    max_depth,
                    ..Default::default()
                },
            )
        };
        let accepted = check(depth);
        assert!(accepted.accepted, "{n}: {:?}", accepted.diagnostic);
        let tight = check(depth - 1);
        assert_eq!(tight.outcome, ReplayOutcome::ResourceExhausted);
        assert_eq!(tight.diagnostic.unwrap().code, "structural_limit");
    }
}

#[test]
fn neither_half_can_change_an_argument_or_capture_a_different_domain() {
    let n = 59;
    let split = (n + 2) / 2;
    for change in [
        Change::WrongInput(split - 1),
        Change::WrongInput(split),
        Change::WrongBridge,
        Change::UnshiftedDomain,
    ] {
        let judgment = factored(n, change);
        let report = admission::replay(&serde_json::to_vec(&judgment).unwrap());
        assert_eq!(report.outcome, ReplayOutcome::Rejected, "{change:?}");
        let diagnostic = report.diagnostic.unwrap();
        assert_eq!(diagnostic.stage, "substitution");
        assert_eq!(diagnostic.code, "domain_mismatch");
    }
    let mut altered = factored(n, Change::None);
    altered.statement = statement(n + 1);
    let report = admission::replay(&serde_json::to_vec(&altered).unwrap());
    assert_eq!(report.diagnostic.unwrap().code, "statement_mismatch");
}

#[test]
fn a_shorter_proof_cannot_admit_an_overdeep_statement() {
    // The last arrow of the original Pi telescope reaches depth 129.
    let judgment = factored(62, Change::None);
    let report = admission::replay(&serde_json::to_vec(&judgment).unwrap());
    assert!(!report.accepted);
    assert_eq!(report.outcome, ReplayOutcome::ResourceExhausted);
    assert_eq!(report.diagnostic.unwrap().code, "structural_limit");
}
