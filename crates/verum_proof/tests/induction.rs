#[path = "support/inductives.rs"]
mod fixtures;
use verum_proof::proof_checker::{Certificate, Term};

#[test]
fn native_induction_checks_complete_declarations_cases_and_exact_statements() {
    for (name, cert, expected) in fixtures::battery() {
        let substitution = cert.verify();
        let nbe = verum_proof::proof_checker_nbe::verify_certificate(&cert);
        assert_eq!(
            substitution.is_ok(),
            expected,
            "substitution: {name}: {substitution:?}"
        );
        assert_eq!(nbe.is_ok(), expected, "NbE: {name}: {nbe:?}");
        let encoded = serde_json::to_vec(&cert).unwrap();
        let decoded: Certificate = serde_json::from_slice(&encoded).unwrap();
        assert_eq!(decoded.term, cert.term);
    }
}

#[test]
fn captured_type_parameters_survive_application() {
    let list = fixtures::list(Term::var(1));
    let body = fixtures::ctor(
        list.clone(),
        1,
        vec![Term::var(0), fixtures::ctor(list.clone(), 0, vec![])],
    );
    let term = Term::lam(Term::universe(0), Term::lam(Term::var(0), body));
    let claim = Term::pi(Term::universe(0), Term::pi(Term::var(0), list));
    let cert = fixtures::certificate(term.clone(), claim);
    assert!(cert.verify().is_ok());
    assert!(verum_proof::proof_checker_nbe::verify_certificate(&cert).is_ok());
    let value = Term::app(Term::app(term, fixtures::nat()), fixtures::zero());
    assert!(
        fixtures::certificate(value, fixtures::list(fixtures::nat()))
            .verify()
            .is_ok()
    );
}

#[test]
fn inductive_wire_schema_rejects_invented_recursion_forms_and_extra_fields() {
    let mut raw = serde_json::to_value(fixtures::nat()).unwrap();
    raw["Data"]["constructors"][1][0] = serde_json::json!({"Negative":"Recursive"});
    assert!(serde_json::from_value::<Term>(raw).is_err());
    let mut raw = serde_json::to_value(fixtures::nat()).unwrap();
    raw["Data"]["assume_positive"] = serde_json::json!(true);
    assert!(serde_json::from_value::<Term>(raw).is_err());
}

#[test]
fn admission_counts_constructor_and_recursive_slot_nodes() {
    use verum_proof::admission::{Judgment, MAX_NODES, PROFILE, replay};
    use verum_proof::proof_checker::Level;
    let declaration = Term::Data {
        name: "ManyConstructors".into(),
        level: Level::Concrete(0),
        indices: vec![],
        constructors: vec![vec![]; MAX_NODES + 1]
            .into_iter()
            .map(Into::into)
            .collect(),
    };
    let cert = fixtures::certificate(declaration, Term::universe(0));
    let judgment = Judgment {
        profile: PROFILE.into(),
        statement: cert.claimed_type.clone(),
        certificate: cert,
    };
    let result = replay(&serde_json::to_vec(&judgment).unwrap());
    assert!(!result.accepted);
    assert_eq!(result.diagnostic.unwrap().code, "structural_limit");
}

#[test]
fn admission_scopes_dependent_fields_without_admitting_self_references() {
    use verum_proof::admission::{Judgment, PROFILE, replay};
    use verum_proof::proof_checker::{DataField, Level};
    for (index, expected) in [(0, true), (1, false)] {
        let declaration = Term::Data {
            name: "Package".into(),
            level: Level::Concrete(1),
            indices: vec![],
            constructors: vec![vec![
                DataField::Value(Box::new(Term::universe(0))),
                DataField::Dependent(Box::new(Term::var(index))),
            ]]
            .into_iter()
            .map(Into::into)
            .collect(),
        };
        let certificate = fixtures::certificate(declaration, Term::universe(1));
        let report = replay(
            &serde_json::to_vec(&Judgment {
                profile: PROFILE.into(),
                statement: certificate.claimed_type.clone(),
                certificate,
            })
            .unwrap(),
        );
        assert_eq!(report.accepted, expected, "{report:?}");
        if !expected {
            assert_eq!(report.diagnostic.unwrap().code, "unbound_variable");
        }
    }
}

// Check readback and conversion independently. The equality certificate
// forces both kernels to check the term, including every unused case.
mod induction_hypotheses {
    use super::fixtures::{certificate, induct, list, nat, succ, zero};
    use verum_proof::{
        admission::{ReplayOutcome, classify_check_failure},
        proof_checker::{DataConstructor, DataField, Level, Term as T},
        proof_checker_nbe as nbe,
    };

    fn v(i: usize) -> T {
        T::var(i)
    }

    fn normalizes(ty: T, term: T, normal: T) {
        let actual = nbe::eval(&term, &nbe::Env::new());
        assert_eq!(nbe::quote(&actual, 0), normal);
        let expected = nbe::eval(&normal, &nbe::Env::new());
        assert!(nbe::def_eq(&actual, &expected, 0));
        let cert = certificate(T::refl(normal.clone()), T::id_ty(ty, term, normal));
        cert.verify().unwrap();
        nbe::verify_certificate(&cert).unwrap();
    }

    fn fold(n: T, base: T, step: T) -> T {
        induct(n, T::lam(nat(), nat()), [base, step].into())
    }

    #[test]
    fn ignored_hypothesis_preserves_the_predecessor_and_outer_capture() {
        // Locals x, p, ih. Even when the IH is unused, the predecessor p
        // must still be one and the free x must still be a neutral.
        for (index, expected) in [(1, succ(zero())), (2, v(0))] {
            let step = T::lam(nat(), T::lam(nat(), v(index)));
            let body = fold(succ(succ(zero())), zero(), step);
            normalizes(
                T::pi(nat(), nat()),
                T::lam(nat(), body),
                T::lam(nat(), expected),
            );
        }
    }

    #[test]
    fn hypothesis_survives_nested_lambda_and_let() {
        let fun = || T::pi(nat(), nat());
        let base = T::lam(nat(), succ(v(0)));
        // Locals p, ih, x, y. The only mention of ih is underneath two
        // binders. Returning the predecessor instead would apply a Nat.
        let delayed = T::Let {
            value: Box::new(v(0)),
            body: Box::new(T::app(v(2), v(0))),
        };
        let step = T::lam(nat(), T::lam(fun(), T::lam(nat(), delayed)));
        let term = induct(
            succ(zero()),
            T::lam(nat(), fun()),
            [base.clone(), step].into(),
        );
        normalizes(fun(), term, base);
    }

    #[test]
    fn hypothesis_can_occur_only_inside_a_dependent_field() {
        let package = |ty| T::Data {
            name: "Package".into(),
            level: Level::Concrete(0),
            indices: [].into(),
            constructors: [DataConstructor {
                fields: [
                    DataField::Value(Box::new(nat())),
                    DataField::Dependent(Box::new(ty)),
                ]
                .into(),
                indices: [].into(),
            }]
            .into(),
        };
        let universe = || T::universe(0);
        // The dependent field binds the preceding field before the IH.
        let step = T::lam(nat(), T::lam(universe(), package(v(1))));
        let base = list(nat());
        let term = induct(
            succ(zero()),
            T::lam(nat(), universe()),
            [base.clone(), step].into(),
        );
        normalizes(universe(), term, package(base));
    }

    #[test]
    fn neutral_step_and_neutral_hypothesis_have_distinct_normal_forms() {
        // A neutral step must retain both applications, including the IH.
        let handler = || T::pi(nat(), T::pi(nat(), nat()));
        let body = fold(succ(zero()), succ(zero()), v(0));
        let applied = T::app(T::app(v(0), zero()), succ(zero()));
        normalizes(
            T::pi(handler(), nat()),
            T::lam(handler(), body),
            T::lam(handler(), applied),
        );

        // A demanded IH of a neutral predecessor is a stuck eliminator.
        let step = || T::lam(nat(), T::lam(nat(), v(0)));
        let lhs = T::lam(nat(), fold(succ(v(0)), zero(), step()));
        let rhs = T::lam(nat(), fold(v(0), zero(), step()));
        normalizes(T::pi(nat(), nat()), lhs, rhs);
    }

    #[test]
    fn computation_never_licenses_invalid_cases_or_arguments() {
        let ignore = || T::lam(nat(), T::lam(nat(), zero()));
        let malformed = fold(succ(zero()), succ(zero()), T::lam(nat(), nat()));
        let bad_base = fold(succ(zero()), T::universe(0), ignore());
        let bad_field = fold(succ(T::universe(0)), zero(), ignore());
        for (term, expected) in [
            // An ill-typed non-function result keeps the real application.
            (malformed, T::app(nat(), succ(zero()))),
            (bad_base, zero()),
            (bad_field, zero()),
        ] {
            let raw = nbe::eval(&term, &nbe::Env::new());
            assert_eq!(nbe::quote(&raw, 0), expected);
            let cert = certificate(term, nat());
            let direct = cert.verify().unwrap_err();
            let other = nbe::verify_certificate(&cert).unwrap_err();
            for error in [direct, other] {
                assert_eq!(classify_check_failure(&error).0, ReplayOutcome::Rejected);
            }
        }
    }
}
