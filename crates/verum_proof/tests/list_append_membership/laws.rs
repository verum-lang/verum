//! Verify the library candidates against separately built complete roots.
#[path = "binding.rs"]
mod binding;
#[path = "expected.rs"]
mod expected;

use crate::{Judgment, PROFILE, ReplayOutcome, T, admission, apply, proof_checker_nbe, v};
use verum_proof::list_append_membership::Law;

#[cfg(feature = "process")]
fn supervised(root: &T, input: &[u8]) -> admission::Report {
    verum_proof::projection::replay_supervised_at(
        root,
        std::path::Path::new(env!("CARGO_BIN_EXE_verum-proof")),
        input,
        Default::default(),
    )
}

fn check(root: &T, item: &Judgment, rejection: Option<&str>) {
    assert_eq!(item.profile, PROFILE);
    assert_eq!(&item.statement, root);
    assert_eq!(&item.certificate.claimed_type, root);
    let bytes = serde_json::to_vec(item).unwrap();
    let report = admission::replay(&bytes);
    assert!(report.is_consistent(), "{report:?}");
    if let Some(code) = rejection {
        assert_eq!(report.outcome, ReplayOutcome::Rejected, "{report:?}");
        let error = report.diagnostic.as_ref().unwrap();
        assert_eq!(
            (error.stage.as_str(), error.code.as_str()),
            ("substitution", code)
        );
        // Replay stops at the first failure. Check the other implementation too.
        let second = proof_checker_nbe::verify_certificate(&item.certificate).unwrap_err();
        assert_eq!(
            admission::classify_check_failure(&second).0,
            ReplayOutcome::Rejected
        );
    } else {
        assert_eq!(report.outcome, ReplayOutcome::Accepted, "{report:?}");
    }
    #[cfg(feature = "process")]
    {
        let verified = supervised(root, &bytes);
        assert!(verified.is_consistent(), "{verified:?}");
        assert_eq!(verified.outcome, report.outcome, "{verified:?}");
        assert_eq!(verified.diagnostic, report.diagnostic);
        assert!(verified.worker.and_then(|w| w.installed).is_some());
    }
}

fn body(mut term: &mut T, count: usize) -> &mut T {
    for _ in 0..count {
        let T::Lam(_, next) = term else {
            panic!("expected binder")
        };
        term = next;
    }
    term
}

#[test]
fn all_laws_have_independently_specified_types() {
    let roots = [
        (Law::RetainLeft, crate::statement(0)),
        (Law::RetainRight, expected::right_retention()),
        (Law::Split, expected::split_membership()),
        (Law::Merge, expected::merge_membership()),
        (Law::RecoverLeft, expected::inverse(0)),
        (Law::RecoverRight, expected::inverse(1)),
        (Law::RecoverJoined, expected::joined()),
        (Law::RecoverTagged, expected::tagged()),
        (Law::RecoverAddress, expected::right_address()),
    ];
    for (i, (law, root)) in roots.iter().enumerate() {
        assert!(!roots[..i].iter().any(|(_, earlier)| earlier == root));
        assert_eq!(&law.statement(), root);
        check(root, &law.produce(), None);
    }
}

#[test]
fn retention_via_merge_accepts_an_alternative_proof_but_checks_the_tag() {
    let goal = crate::statement(0);
    let merge_goal = expected::merge_membership();
    let mut proposal = Law::RetainLeft.produce();
    let merge = Law::Merge.produce();
    check(&goal, &proposal, None);
    check(&merge_goal, &merge, None);

    // Derive left retention by applying merge to the left injection.
    // Under A, s, xs, ys, m the witness m has type Mem A s xs.
    let sides = crate::choice(crate::member(1, v(2)), crate::member(1, v(1)));
    let from_left = crate::ctor(sides, 0, vec![v(0)]);
    let call = apply(merge.certificate.term, [v(4), v(3), v(2), v(1), from_left]);
    let domains = [
        T::universe(0),
        v(0),
        crate::list(v(1)),
        crate::list(v(2)),
        crate::member(0, v(1)),
    ];
    let alternative = crate::lam(domains, call);
    assert_ne!(alternative, proposal.certificate.term);
    proposal.certificate.term = alternative;
    check(&goal, &proposal, None);

    // Keep both roots, both list arguments, the witness and every term node.
    // Changing only the tag would require m to prove membership in ys.
    let T::App(_, argument) = body(&mut proposal.certificate.term, 5) else {
        panic!("expected the final merge argument");
    };
    let T::Construct { constructor, .. } = argument.as_mut() else {
        panic!("expected a tagged occurrence");
    };
    assert_eq!(*constructor, 0);
    *constructor = 1;
    check(&goal, &proposal, Some("domain_mismatch"));
}

#[test]
fn the_other_introduction_does_not_prove_the_requested_type() {
    let left = crate::statement(0);
    let right = expected::right_retention();
    let mut other = Law::RetainRight.produce();
    check(&right, &other, None);
    #[cfg(feature = "process")]
    {
        let refusal = supervised(&left, &serde_json::to_vec(&other).unwrap());
        assert!(refusal.is_consistent() && refusal.worker.is_none());
        assert_eq!(refusal.outcome, ReplayOutcome::Rejected);
        assert_eq!(refusal.diagnostic.unwrap().code, "projection_mismatch");
    }

    other.statement = left.clone();
    let report = admission::replay(&serde_json::to_vec(&other).unwrap());
    assert_eq!(report.outcome, ReplayOutcome::Rejected);
    assert_eq!(report.diagnostic.unwrap().code, "statement_mismatch");
    other.certificate.claimed_type = left.clone();
    check(&left, &other, Some("type_mismatch"));
}

#[test]
fn retention_requires_the_tail_and_recovery_uses_its_actual_payload() {
    let left = crate::statement(0);
    let mut item = Law::RetainLeft.produce();
    let T::Induct { cases, .. } = body(&mut item.certificate.term, 4) else {
        panic!("expected list induction");
    };
    let T::Induct { cases, .. } = body(&mut cases[1], 4) else {
        panic!("expected membership elimination");
    };
    assert_eq!(cases.len(), 2);
    cases.truncate(1);
    check(&left, &item, Some("invalid_inductive"));

    let joined = expected::joined();
    let mut item = Law::RecoverJoined.produce();
    let T::Induct { cases, .. } = body(&mut item.certificate.term, 4) else {
        panic!("expected list induction");
    };
    let T::Induct { cases, .. } = body(&mut cases[1], 4) else {
        panic!("expected membership elimination");
    };
    let T::J { scrutinee, .. } = body(&mut cases[1], 1) else {
        panic!("expected transport along the tail equality");
    };
    assert_eq!(**scrutinee, T::app(v(2), v(0)));
    **scrutinee = T::app(v(2), v(1));
    check(&joined, &item, Some("domain_mismatch"));
}

#[test]
fn both_tags_must_use_their_own_recovery_paths() {
    let root = expected::tagged();
    for omit in [false, true] {
        let mut item = Law::RecoverTagged.produce();
        let T::Induct { cases, .. } = body(&mut item.certificate.term, 5) else {
            panic!("expected tagged occurrence");
        };
        assert_eq!(cases.len(), 2);
        if omit {
            cases.truncate(1);
            check(&root, &item, Some("invalid_inductive"));
        } else {
            cases.swap(0, 1);
            check(&root, &item, Some("type_mismatch"));
        }
    }
}

#[test]
fn the_right_address_uses_the_bound_occurrence_and_the_ordered_suffix() {
    let root = expected::right_address();
    for exchange in [false, true] {
        let mut item = Law::RecoverAddress.produce();
        let mut term = &mut item.certificate.term;
        for _ in 0..3 {
            let T::Let { body, .. } = term else {
                panic!("expected local definition")
            };
            term = body;
        }
        let T::J { base, .. } = body(term, 6) else {
            panic!("expected outer transport")
        };
        let T::Induct { motive, cases, .. } = base.as_mut() else {
            panic!("expected local inverse");
        };
        if exchange {
            let T::J { scrutinee, .. } = body(&mut cases[1], 1) else {
                panic!("expected inner transport");
            };
            let call = |y, z| apply(v(9), [v(6), v(5), v(y), v(z), v(0)]);
            assert_eq!(**scrutinee, call(3, 2));
            **scrutinee = call(2, 3);
        } else {
            // Both variables have the same type. Only the inner binder is valid.
            let T::Id { rhs, .. } = body(motive, 1) else {
                panic!("expected recovery")
            };
            assert_eq!(**rhs, v(0));
            **rhs = v(1);
        }
        check(&root, &item, Some("domain_mismatch"));
    }
}

#[test]
fn identical_singletons_keep_distinct_paths_and_indices_in_both_directions() {
    use crate::{certificate, choice, ctor, empty, induct, lam, list, nat, succ, zero};

    // Under A,s both lists are [s]. Both tagged payloads are identical.
    let nil = ctor(list(v(1)), 0, vec![]);
    let singleton = ctor(list(v(1)), 1, vec![v(0), nil]);
    let eq = T::id_ty(v(1), v(0), v(0));
    let single = choice(eq.clone(), empty());
    let joined = choice(eq.clone(), single.clone());
    let sides = choice(single.clone(), single.clone());
    let here = ctor(single.clone(), 0, vec![T::refl(v(0))]);
    let positions = [
        ctor(joined.clone(), 0, vec![T::refl(v(0))]),
        ctor(joined, 1, vec![here.clone()]),
    ];
    let tags = [
        ctor(sides.clone(), 0, vec![here.clone()]),
        ctor(sides, 1, vec![here]),
    ];
    let call = |op: &T, input: &T| {
        apply(
            op.clone(),
            [
                v(1),
                v(0),
                singleton.clone(),
                singleton.clone(),
                input.clone(),
            ],
        )
    };

    // For this two-position input a single elimination reads the ordinal.
    // The independent table fixes the output path and ordinal together.
    for (law, reference, input, output, first) in [
        (
            Law::Split,
            expected::split(),
            &positions,
            &tags,
            single.clone(),
        ),
        (Law::Merge, expected::merge(), &tags, &positions, eq),
    ] {
        let carrier = choice(first.clone(), single.clone());
        let observe = |path: T, flip: bool| {
            let mut labels = [zero(), succ(zero())];
            if flip {
                labels.swap(0, 1);
            }
            let [l, r] = labels;
            let index = induct(
                path.clone(),
                T::lam(carrier.clone(), nat()),
                vec![T::lam(first.clone(), l), T::lam(single.clone(), r)],
            );
            T::pair(path, index)
        };
        let roots = [0usize, 1].map(|i| {
            let got = observe(call(&reference, &input[i]), false);
            let ordinal = if i == 0 { zero() } else { succ(zero()) };
            let want = T::pair(output[i].clone(), ordinal);
            let path = T::id_ty(T::sigma(carrier.clone(), nat()), got, want);
            T::pi(T::universe(0), T::pi(v(0), path))
        });

        let operation = law.produce().certificate.term;
        for (i, root) in roots.iter().enumerate() {
            // Swap the occurrence, then independently reverse only the labels.
            for (j, flip) in [(i, false), (1 - i, false), (i, true)] {
                let witness = observe(call(&operation, &input[j]), flip);
                let term = lam([T::universe(0), v(0)], T::refl(witness));
                let item = Judgment {
                    profile: PROFILE.into(),
                    statement: root.clone(),
                    certificate: certificate(term, root.clone()),
                };
                let rejection = (i != j || flip).then_some("type_mismatch");
                check(root, &item, rejection);
            }
        }
    }
}
