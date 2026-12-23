//! Indexed hypotheses and expression-valued goals must denote the same family.
use std::path::Path;
use verum_proof::{admission, process, proof_checker::Term, proof_checker_nbe};
use verum_source_proof::{
    PROFILE, SourceOutcome, SourceReport, SourceRequest, WORKER_LIMITS, replay,
};

fn request(hypothesis: &str, goal: &str) -> SourceRequest {
    SourceRequest {
        profile: PROFILE.into(),
        declaration: "nested".into(),
        source: format!(
            "public theorem nested(X:Type,L:fn(X,X)->Type,R:fn(X)->X,x:X,a:{hypothesis}):{goal}\nproof = a;"
        ),
    }
}

#[test]
fn bounded_worker_agrees_with_the_alpha_renamed_declaration() {
    let input = request("L(R(x),x)", "L(R(x),x)");
    let bytes = process::run_worker_with_limits(
        Path::new(env!("CARGO_BIN_EXE_verum-source-replay")),
        "--worker",
        &serde_json::to_vec(&input).unwrap(),
        WORKER_LIMITS,
    )
    .unwrap();
    let report: SourceReport = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(report.validate_for(&input), Ok(SourceOutcome::Verified));
    let mut renamed = request("L(R(Y),Y)", "L(R(Y),Y)");
    renamed.source = renamed.source.replace("x:X", "Y:X");
    let other = replay(&serde_json::to_vec(&renamed).unwrap());
    assert_eq!(other.validate_for(&renamed), Ok(SourceOutcome::Verified));
    assert_eq!(
        report.judgment.unwrap().statement,
        other.judgment.unwrap().statement
    );
}

fn nested(hypothesis: &str, goal: &str, expected: SourceOutcome) -> SourceReport {
    let input = request(hypothesis, goal);
    let report = replay(&serde_json::to_vec(&input).unwrap());
    assert_eq!(
        report.validate_for(&input),
        Ok(expected),
        "{}: {:?}",
        input.source,
        report.diagnostic
    );
    report
}

#[test]
fn quantified_and_lambda_inputs_retain_the_declared_family() {
    let source = "theorem nested(X:Type,L:fn(X,X)->Type,R:fn(X)->X,x:X):
        forall a:L(R(x),x). L(R(x),x) proof = |a:L(R(x),x)| a;";
    let input = SourceRequest {
        source: source.into(),
        profile: PROFILE.into(),
        declaration: "nested".into(),
    };
    let report = replay(&serde_json::to_vec(&input).unwrap());
    assert_eq!(
        report.validate_for(&input),
        Ok(SourceOutcome::Verified),
        "{report:?}"
    );
    let direct = nested("L(R(x),x)", "L(R(x),x)", SourceOutcome::Verified);
    assert_eq!(
        report.judgment.unwrap().statement,
        direct.judgment.unwrap().statement
    );
}

// In the hypothesis X, L, R, x have indices 3, 2, 1, 0. The goal adds a.
fn relation(shift: usize, left: bool, right: bool) -> Term {
    let index = |apply| {
        let x = Term::var(shift);
        if apply {
            Term::app(Term::var(shift + 1), x)
        } else {
            x
        }
    };
    Term::app(Term::app(Term::var(shift + 2), index(left)), index(right))
}

#[test]
fn replay_preserves_every_index_in_the_domain_and_shifted_goal() {
    let cases = [
        ("L(x,x)", false, false),
        ("L(R(x),x)", true, false),
        ("L(x,R(x))", false, true),
        ("L(R(x),R(x))", true, true),
    ];
    for (source, left, right) in cases {
        let report = nested(source, source, SourceOutcome::Verified);
        let domains = [
            Term::universe(0),
            Term::pi(Term::var(0), Term::pi(Term::var(1), Term::universe(0))),
            Term::pi(Term::var(1), Term::var(2)),
            Term::var(2),
            relation(0, left, right),
        ];
        let goal = relation(1, left, right);
        assert_eq!(report.telescope.len(), domains.len());
        assert_eq!(report.telescope[4].domain, domains[4]);
        assert_eq!(report.conclusion, Some(goal.clone()));
        let statement = domains
            .iter()
            .rev()
            .fold(goal, |body, d| Term::pi(d.clone(), body));
        let proof = domains
            .into_iter()
            .rev()
            .fold(Term::var(0), |body, d| Term::lam(d, body));
        let judgment = report.judgment.unwrap();
        assert_eq!(judgment.statement, statement);
        assert_eq!(judgment.certificate.claimed_type, statement);
        assert_eq!(judgment.certificate.term, proof);
        judgment.certificate.verify().unwrap();
        proof_checker_nbe::verify_certificate(&judgment.certificate).unwrap();
        assert!(admission::replay(&serde_json::to_vec(&judgment).unwrap()).accepted);

        for (different, ..) in cases {
            if different != source {
                let bad = nested(source, different, SourceOutcome::Rejected);
                assert!(bad.judgment.is_none());
                assert_eq!(bad.diagnostic.unwrap().code, "ill_typed_source");
            }
        }
    }
}

#[test]
fn ternary_relation_keeps_the_middle_index_distinct_from_both_neighbors() {
    let source = "theorem nested(X:Type,L:fn(X,X,X)->Type,R:fn(X)->X,x:X,a:L(R(x),x,R(x)))";
    for goal in ["L(R(x),x,R(x))", "L(x,R(x),R(x))", "L(R(x),R(x),x)"] {
        let input = SourceRequest {
            source: format!("{source}:{goal}\nproof = a;"),
            profile: PROFILE.into(),
            declaration: "nested".into(),
        };
        let report = replay(&serde_json::to_vec(&input).unwrap());
        if goal == "L(R(x),x,R(x))" {
            assert_eq!(report.validate_for(&input), Ok(SourceOutcome::Verified));
        } else {
            assert_eq!(report.validate_for(&input), Ok(SourceOutcome::Rejected));
            assert_eq!(report.diagnostic.unwrap().code, "ill_typed_source");
            assert!(report.judgment.is_none());
        }
    }
}

#[test]
fn invalid_indices_fail_at_the_inner_term_and_generic_syntax_stays_distinct() {
    for (bad, code) in [
        ("R(X)", "ill_typed_source"),
        ("R(missing)", "unbound_or_duplicate_binder"),
    ] {
        for domain in [format!("L({bad},x)"), format!("L(x,{bad})")] {
            let report = nested(&domain, "L(x,x)", SourceOutcome::Rejected);
            assert_eq!(report.diagnostic.unwrap().code, code);
            assert!(report.judgment.is_none());
            let span = report.diagnostic_span.unwrap();
            let target = if bad == "R(X)" { bad } else { "missing" };
            assert_eq!(span.sha256, verum_source_proof::sha256(target.as_bytes()));
        }
    }
    let bad = nested("L(R(X),R(X))", "L(x,x)", SourceOutcome::Rejected);
    assert_eq!(bad.diagnostic.unwrap().code, "ill_typed_source");
    let generic = nested("L<R(x),x>", "L(R(x),x)", SourceOutcome::Unsupported);
    assert!(generic.judgment.is_none());
}

fn check_family_renamings(
    template: &str,
    binder: &str,
    names: &[&str],
    term: &str,
    mutation: &str,
    generic_form: &str,
) {
    assert_eq!(template.matches(term).count(), 1);
    let mut canonical = None;
    for name in names {
        let check = |source: &str, expected| {
            let input = SourceRequest {
                profile: PROFILE.into(),
                declaration: "nested".into(),
                source: source.replace(binder, name),
            };
            let report = replay(&serde_json::to_vec(&input).unwrap());
            assert_eq!(
                report.validate_for(&input),
                Ok(expected),
                "{name}: {report:?}"
            );
            report
        };
        let valid = check(template, SourceOutcome::Verified).judgment.unwrap();
        valid.certificate.verify().unwrap();
        proof_checker_nbe::verify_certificate(&valid.certificate).unwrap();
        let first = canonical.get_or_insert_with(|| valid.statement.clone());
        assert_eq!(*first, valid.statement);
        let invalid = check(&template.replace(term, mutation), SourceOutcome::Rejected);
        assert!(invalid.judgment.is_none());
        assert_eq!(invalid.diagnostic.unwrap().code, "ill_typed_source");
        let generic = check(
            &template.replace(term, generic_form),
            SourceOutcome::Unsupported,
        );
        assert!(generic.judgment.is_none());
    }
}

#[test]
fn inner_unary_step_keeps_the_outer_family_and_successor_binders() {
    let template = "theorem nested(N:Type,z:N,succ:fn(N)->N,n:N,P:fn(N)->Type,zero:P(z),
        step:fn<t:meta N>(P(t))->P(succ(t)),
        steps:fn<M:meta fn(N)->Type>(M(z),fn<t:meta N>(M(t))->M(succ(t)))->M(n)):P(n)
        proof = steps(P,zero,step);";
    // Only the eliminator loses the successor. The supplied step still advances.
    check_family_renamings(
        template,
        "succ",
        &["succ", "S", "s", "Advance"],
        "M(succ(t))",
        "M(t)",
        "M<succ(t)>",
    );
}

#[test]
fn rank_two_indices_are_invariant_under_renaming_but_not_argument_swaps() {
    let template = "theorem nested(X:Type,act:fn(X,X)->X,i:X,j:X,P:fn(X)->Type,h:P(i),
        step:fn<u:meta X,v:meta X>(P(v))->P(act(u,v)),
        path:fn<M:meta fn(X)->Type>(M(i),fn<u:meta X,v:meta X>(M(v))->M(act(u,v)))->M(j)):P(j)
        proof = path(P,h,step);";
    check_family_renamings(
        template,
        "act",
        &["act", "op", "l", "L", "K"],
        "M(act(u,v))",
        "M(act(v,u))",
        "M<act(u,v)>",
    );
}
