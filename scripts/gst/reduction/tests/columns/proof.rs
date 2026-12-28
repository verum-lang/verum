//! Closed table equalities for ordinary verum-native/1. Both the
//! universal claim and a concrete changed entry go through the workers.
use super::super::{fixture, lean};
use std::path::Path;
use verum_common::Maybe;
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    process,
    proof_checker::{Certificate, Level, Term as T},
};

pub(super) fn carrier(name: &str, size: usize) -> T {
    T::Data {
        name: name.into(),
        level: Level::Concrete(0),
        indices: Default::default(),
        constructors: (0..size).map(|_| vec![].into()).collect(),
    }
}

pub(super) fn tag(domain: &T, constructor: usize) -> T {
    T::Construct {
        data: Box::new(domain.clone()),
        constructor,
        args: Default::default(),
    }
}

pub(super) fn select(domain: &T, range: &T, index: T, values: impl Iterator<Item = T>) -> T {
    T::Induct {
        scrutinee: Box::new(index),
        motive: Box::new(T::lam(domain.clone(), range.clone())),
        cases: values.collect(),
    }
}

pub(super) fn check(lean: Maybe<&Path>, label: &str, term: T, statement: T, changed: T) {
    assert_ne!(statement, changed);
    let j = Judgment {
        profile: admission::PROFILE.into(),
        certificate: Certificate {
            term,
            claimed_type: statement.clone(),
            metadata: Default::default(),
        },
        statement,
    };
    let native = process::replay(&fixture::config().1, &serde_json::to_vec(&j).unwrap());
    assert_eq!(
        native.outcome,
        ReplayOutcome::Accepted,
        "{label} {native:?}"
    );
    assert_eq!(native.checker, admission::checker_identity());
    assert!(native.worker.as_ref().unwrap().installed.is_some());
    let mut altered = j.clone();
    altered.statement = changed.clone();
    altered.certificate.claimed_type = changed.clone();
    fixture::reject_native(&altered, "type_mismatch");
    if let Some(checker) = lean {
        lean::replay(checker, label, &j, &[("changed", changed)]);
    }
}

pub(super) fn prove(
    lean: Maybe<&Path>,
    label: &str,
    domains: (&T, &T),
    original: (T, T),
    substitution: (T, T),
    witnesses: impl Iterator<Item = T>,
    point: usize,
) {
    let (domain, range) = domains;
    let equality = |(lhs, rhs)| T::id_ty(range.clone(), lhs, rhs);
    let body = equality(original);
    let wrong = equality(substitution);
    let motive = T::lam(domain.clone(), body.clone());
    let proof = T::lam(
        domain.clone(),
        T::Induct {
            scrutinee: Box::new(T::var(0)),
            motive: Box::new(motive.clone()),
            cases: witnesses.map(T::refl).collect(),
        },
    );
    check(
        lean,
        label,
        proof.clone(),
        T::pi(domain.clone(), body),
        T::pi(domain.clone(), wrong.clone()),
    );

    // Check that the two claims really disagree after reduction at the
    // supplied index. Different open motives alone are insufficient.
    let entry = tag(domain, point);
    check(
        lean,
        &format!("{label}/at-{point}"),
        T::app(proof, entry.clone()),
        T::app(motive, entry.clone()),
        T::app(T::lam(domain.clone(), wrong), entry),
    );
}
