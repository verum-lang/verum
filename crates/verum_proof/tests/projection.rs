use verum_proof::admission::{self, Judgment, ReplayOutcome};
use verum_proof::projection::{
    Atom::{Equal, Proposition},
    Projection, ProjectionError,
};
use verum_proof::proof_checker::Term as T;

fn encode(j: &Judgment) -> Box<[u8]> {
    serde_json::to_vec(j).unwrap().into_boxed_slice()
}

fn plan() -> Projection<'static> {
    Projection {
        values: 6,
        propositions: 6,
        premises: &[0, 1, 2, 3],
        denied: (4, 1),
        conjunction: &[Proposition(4), Equal(0, 3), Equal(1, 4), Proposition(5)],
    }
}

fn leaf(mut t: &mut T) -> &mut T {
    while let T::Lam(_, body) = t {
        t = body;
    }
    t
}

#[test]
fn exact_telescope_is_independent_of_producer() {
    // D, a:D, b:D, H, F, h:H, n:(a=b -> F), p:(H × (a=b)) ⊢ F
    let p = Projection {
        values: 2,
        propositions: 1,
        premises: &[0],
        denied: (0, 1),
        conjunction: &[Proposition(0), Equal(0, 1)],
    };
    let v = T::var;
    let domains = [
        T::universe(0),
        v(0),
        v(1),
        T::universe(0),
        T::universe(0),
        v(1),
        T::pi(T::id_ty(v(5), v(4), v(3)), v(2)),
        T::sigma(v(3), T::id_ty(v(7), v(6), v(5))),
    ];
    let expected = domains.into_iter().rev().fold(v(3), |t, d| T::pi(d, t));
    assert_eq!(p.statement().unwrap(), expected);
    let mut j = p.produce().unwrap();
    assert_eq!(&*leaf(&mut j.certificate.term), &T::app(v(1), T::snd(v(0))));
    assert!(p.replay(&encode(&j)).unwrap().accepted);
}

#[test]
fn projects_from_any_position_in_both_orientations() {
    for factor in [Equal(1, 4), Equal(4, 1)] {
        for factors in [
            &[factor][..],
            &[factor, Proposition(0)][..],
            &[Proposition(5), factor, Proposition(1)][..],
            &[Proposition(0), Proposition(3), factor][..],
        ] {
            let p = Projection {
                conjunction: factors,
                premises: &[],
                ..plan()
            };
            let report = p.replay(&encode(&p.produce().unwrap())).unwrap();
            assert_eq!(report.outcome, ReplayOutcome::Accepted, "{report:?}");
        }
    }
}

#[test]
fn accepts_another_proof_of_the_reviewed_statement() {
    let p = plan();
    let mut j = p.produce().unwrap();
    let initial = encode(&j);
    j.certificate.term = T::Let {
        value: Box::new(j.certificate.term),
        body: Box::new(T::var(0)),
    };
    let alternative = encode(&j);
    assert_ne!(initial, alternative);
    for bytes in [initial, alternative] {
        let report = p.replay(&bytes).unwrap();
        assert_eq!(report.outcome, ReplayOutcome::Accepted, "{report:?}");
    }
}

#[test]
fn jointly_swapped_valid_statement_and_certificate_are_rejected() {
    let p = plan();
    for other in [
        Projection {
            premises: &[1, 0, 2, 3],
            ..p
        },
        Projection {
            premises: &[0, 1, 2],
            ..p
        },
        Projection {
            denied: (0, 3),
            ..p
        },
        Projection {
            denied: (1, 4),
            ..p
        },
        Projection {
            conjunction: &[Equal(1, 4), Proposition(5)],
            ..p
        },
        Projection { values: 7, ..p },
    ] {
        let bytes = encode(&other.produce().unwrap());
        assert!(admission::replay(&bytes).accepted);
        let report = p.replay(&bytes).unwrap();
        assert_eq!(report.outcome, ReplayOutcome::Rejected);
        assert_eq!(report.diagnostic.unwrap().code, "projection_mismatch");
    }
}

#[test]
fn invalid_steps_never_discharge_the_same_root() {
    let p = plan();
    let mut j = p.produce().unwrap();
    let v = T::var;
    for wrong in [
        T::app(v(1), T::snd(T::fst(v(0)))), // missing symmetry
        T::app(v(1), T::snd(v(0))),         // unrelated proposition
        T::app(v(0), v(1)),                 // reversed application
        T::app(v(1), T::refl(v(0))),        // wrong endpoints
        v(999),                             // unbound
    ] {
        *leaf(&mut j.certificate.term) = wrong;
        let report = p.replay(&encode(&j)).unwrap();
        assert_eq!(report.outcome, ReplayOutcome::Rejected, "{report:?}");
    }
}

#[test]
fn no_projection_is_distinct_from_an_invalid_context_or_budget() {
    let p = plan();
    let missing = Projection {
        denied: (0, 5),
        ..p
    };
    assert!(missing.statement().is_ok());
    assert_eq!(
        missing.produce().unwrap_err(),
        ProjectionError::NoProjection
    );
    for bad in [
        Projection {
            denied: (0, 0),
            ..p
        },
        Projection {
            denied: (0, 6),
            ..p
        },
        Projection {
            premises: &[6],
            ..p
        },
        Projection {
            conjunction: &[],
            ..p
        },
        Projection {
            conjunction: &[Equal(7, 2)],
            ..p
        },
    ] {
        assert_eq!(bad.statement(), Err(ProjectionError::InvalidContext));
    }
    let huge = Projection {
        values: usize::MAX,
        ..p
    };
    assert_eq!(huge.statement(), Err(ProjectionError::TooLarge));
}

#[cfg(feature = "process")]
#[test]
fn only_the_reviewed_root_reaches_the_supervised_kernel() {
    use std::path::Path;
    use verum_proof::limits::ReplayLimits;

    let worker = Path::new(env!("CARGO_BIN_EXE_verum-proof"));
    let absent = worker.with_file_name("absent-projection-worker");
    let p = plan();
    let mut j = p.produce().unwrap();
    let bytes = encode(&j);
    let mut policy = ReplayLimits::default();
    policy.admission.max_bytes = bytes.len();
    let ok = p.replay_supervised(worker, &bytes, policy).unwrap();
    assert_eq!(ok.outcome, ReplayOutcome::Accepted, "{ok:?}");
    let receipt = ok.worker.unwrap();
    assert_eq!(receipt.requested, policy);
    assert!(receipt.installed.is_some());

    let other = Projection {
        denied: (0, 3),
        ..p
    };
    let mismatch = other.replay_supervised(&absent, &bytes, policy).unwrap();
    assert_eq!(mismatch.diagnostic.unwrap().code, "projection_mismatch");
    assert!(mismatch.worker.is_none());
    let missing = p.replay_supervised(&absent, &bytes, policy).unwrap();
    assert_eq!(missing.outcome, ReplayOutcome::Inconclusive);
    assert_eq!(missing.diagnostic.unwrap().code, "worker_unavailable");

    *leaf(&mut j.certificate.term) = T::var(0);
    let wrong = p.replay_supervised(worker, &encode(&j), policy).unwrap();
    assert_eq!(wrong.outcome, ReplayOutcome::Rejected);
    assert!(wrong.worker.unwrap().installed.is_some());

    policy.admission.max_bytes -= 1;
    let exhausted = p.replay_supervised(&absent, &bytes, policy).unwrap();
    assert_eq!(exhausted.outcome, ReplayOutcome::ResourceExhausted);
    assert!(exhausted.worker.is_none());
    policy.process.cpu_seconds = 0;
    let invalid = p.replay_supervised(&absent, &bytes, policy).unwrap();
    assert_eq!(invalid.outcome, ReplayOutcome::Inconclusive);
    assert_eq!(invalid.diagnostic.unwrap().code, "invalid_limits");
}

#[test]
fn argument_domain_result_type_and_statement_have_distinct_rejections() {
    // D : U, a b : D, P F : U, n : (a=b -> F), h : ((a=b) × P).
    // Approve F independently. The same context also supports a proof of P.
    let v = T::var;
    let closed = |conclusion: T| {
        [
            T::universe(0),
            v(0),
            v(1),
            T::universe(0),
            T::universe(0),
            T::pi(T::id_ty(v(4), v(3), v(2)), v(1)),
            T::sigma(T::id_ty(v(5), v(4), v(3)), v(3)),
        ]
        .into_iter()
        .rev()
        .fold(conclusion, |codomain, domain| T::pi(domain, codomain))
    };
    let p = Projection {
        values: 2,
        propositions: 1,
        premises: &[],
        denied: (0, 1),
        conjunction: &[Equal(0, 1), Proposition(0)],
    };
    let approved = closed(v(2));
    let alternative = closed(v(3));
    assert_eq!(p.statement().unwrap(), approved);
    let mut candidate = p.produce().unwrap();
    let positive = encode(&candidate);
    let good = p.replay(&positive).unwrap();
    assert!(good.is_consistent() && good.accepted);

    // n(fst(h)) : F. Replacing fst by snd mismatches the domain of n.
    *leaf(&mut candidate.certificate.term) = T::app(v(1), T::snd(v(0)));
    let wrong_argument = encode(&candidate);
    // snd(h) itself is well typed. It inhabits P, not the approved F.
    *leaf(&mut candidate.certificate.term) = T::snd(v(0));
    let wrong_result = encode(&candidate);
    candidate.statement = alternative.clone();
    candidate.certificate.claimed_type = alternative;
    let other_valid = encode(&candidate);
    let other = admission::replay(&other_valid);
    assert!(other.is_consistent() && other.accepted);

    for (bytes, stage, code) in [
        (wrong_argument, "substitution", "domain_mismatch"),
        (wrong_result, "substitution", "type_mismatch"),
        (other_valid, "statement", "projection_mismatch"),
    ] {
        let exact = |r: &admission::Report| {
            assert!(r.is_consistent() && !r.accepted, "{r:?}");
            assert_eq!(r.outcome, ReplayOutcome::Rejected);
            assert_eq!(r.profile, admission::PROFILE);
            assert_eq!(r.checker, admission::checker_identity());
            let d = r.diagnostic.as_ref().unwrap();
            assert_eq!((d.stage.as_str(), d.code.as_str()), (stage, code));
        };
        let direct = p.replay(&bytes).unwrap();
        exact(&direct);
        assert!(direct.worker.is_none());
        #[cfg(feature = "process")]
        {
            let worker = std::path::Path::new(env!("CARGO_BIN_EXE_verum-proof"));
            let report = p.replay_supervised(worker, &bytes, Default::default()).unwrap();
            exact(&report);
            if stage == "statement" {
                assert!(report.worker.is_none());
            } else {
                assert!(report.worker.unwrap().installed.is_some());
            }
        }
    }
}
