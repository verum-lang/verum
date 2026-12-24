//! Parsed source must retain its declared predicate and actual proposition.
use verum_ast::ItemKind;
use verum_common::span::FileId;
use verum_compiler::phases::proof_verification::{
    ProofEvidence, ProofVerificationPolicy, ProofVerificationResult, verify_proof_body_with_policy,
};
use verum_fast_parser::FastParser;
use verum_smt::Context;
use verum_smt::expr_to_smtlib::{ReflectionTypeEnv, try_reflect_function_with_env};
use verum_smt::proof_search::ProofSearchEngine;
use verum_smt::refinement_reflection::RefinementReflectionRegistry;

fn verify(source: &str) -> ProofVerificationResult {
    verify_under(source, ProofVerificationPolicy::legacy_unrestricted())
}

fn verify_under(source: &str, policy: ProofVerificationPolicy) -> ProofVerificationResult {
    let module = FastParser::new()
        .parse_module_str(source, FileId::new(0))
        .expect("valid source");
    let env = ReflectionTypeEnv::from_module(&module);
    let mut reflection = RefinementReflectionRegistry::new();
    let mut engine = ProofSearchEngine::new();
    for item in &module.items {
        if let ItemKind::Function(function) = &item.kind {
            let Some(reflected) = try_reflect_function_with_env(function, &env) else {
                continue;
            };
            engine.register_callee_signature(
                reflected.name.clone(),
                reflected.parameter_sorts.clone().into_iter().collect(),
                reflected.return_sort.clone(),
            );
            reflection.register(reflected).expect("unique declaration");
        }
    }
    engine.set_reflection_registry(reflection);
    let theorem = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Theorem(theorem) => Some(theorem),
            _ => None,
        })
        .expect("theorem");
    verify_proof_body_with_policy(
        &mut engine,
        &Context::new(),
        theorem,
        &Default::default(),
        None,
        Some(&module),
        &Default::default(),
        policy,
    )
}

#[test]
fn local_values_are_neither_assumptions_nor_equations_about_free_parameters() {
    for source in [
        "theorem t(): false proof { let x = false; show false by assumption; }",
        "theorem t(): false proof { let x: Bool = false; show false by assumption; }",
        "theorem t(x:Bool): x == false proof by { let x = false; assumption };",
        "theorem t(x:Bool): x == false proof by { let x: Bool = false; assumption };",
    ] {
        let result = verify(source);
        let ProofVerificationResult::Failed { unproved, .. } = result else {
            panic!("unsupported local binding verified: {source}\n{result:?}");
        };
        assert!(format!("{unproved:?}").contains("checked scoped binding semantics"), "{source}: {unproved:?}");
    }
    assert!(matches!(verify("theorem t(x:Bool) requires x == false : x == false proof by assumption;"),
        ProofVerificationResult::Verified(_)));
}

#[test]
fn elementary_order_laws_need_the_actual_bounds_and_branches() {
    use verum_compiler::phases::proof_verification::ProofFailureKind;

    let source = include_str!("../../../core/math/elementary.vr");
    let module = FastParser::new().parse_module_str(source, FileId::new(0)).unwrap();
    for (name, original, changed) in [
        ("abs_non_negative", "-radius <= x", "radius <= x"),
        ("abs_zero", "(x == 0)", "(x == 1)"),
        ("clamp_identity_at_bounds", "x <= hi", "x < hi"),
        ("min_leq_both", "a < b", "a > b"),
        ("max_geq_both", "a > b", "a < b"),
    ] {
        let theorem = module.items.iter().find_map(|item| match &item.kind {
            ItemKind::Theorem(t) if t.name.as_str() == name => Some(t),
            _ => None,
        }).expect("elementary order law");
        let statement = &source[theorem.span.start as usize..theorem.span.end as usize];
        let positive = verify_under(statement, ProofVerificationPolicy::strict());
        assert!(matches!(positive, ProofVerificationResult::Verified(_)), "{name}: {positive:?}");
        let mutation = statement.replacen(original, changed, 1);
        assert_ne!(statement, mutation);
        let negative = verify_under(&mutation, ProofVerificationPolicy::strict());
        assert!(
            matches!(negative, ProofVerificationResult::Failed { kind: ProofFailureKind::Counterexample, .. }),
            "{name}: {negative:?}"
        );
    }
}

#[test]
fn one_generated_token_needs_room_for_an_actual_step() {
    use verum_compiler::phases::proof_verification::ProofFailureKind;

    let source = include_str!("../../../core/math/agent.vr");
    let module = FastParser::new().parse_module_str(source, FileId::new(0)).unwrap();
    let theorem = module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Theorem(t) if t.name.as_str() == "generation_step_bound" => Some(t),
        _ => None,
    }).expect("generation bound");
    let statement = &source[theorem.span.start as usize..theorem.span.end as usize];
    let verdict = verify_under(statement, ProofVerificationPolicy::strict());
    assert!(matches!(verdict, ProofVerificationResult::Verified(_)), "{verdict:?}");
    for (original, changed) in [("step < limit", "step <= limit"), ("emitted + 1", "emitted + 2")] {
        let mutation = statement.replacen(original, changed, 1);
        assert_ne!(mutation, statement);
        let verdict = verify_under(&mutation, ProofVerificationPolicy::strict());
        assert!(
            matches!(verdict, ProofVerificationResult::Failed { kind: ProofFailureKind::Counterexample, .. }),
            "{verdict:?}"
        );
    }
}

#[test]
fn matching_contracts_cannot_discharge_a_different_proposition() {
    let result = verify(
        r#"
        fn emp() -> Bool { true }
        theorem false_claim() requires emp() ensures emp() : false
            proof by auto;
    "#,
    );
    assert!(
        matches!(result, ProofVerificationResult::Failed { .. }),
        "{result:?}"
    );
}

#[test]
fn user_predicate_named_emp_does_not_acquire_builtin_truth() {
    let result = verify(
        r#"
        fn emp() -> Bool { false }
        theorem false_claim() ensures emp() proof by auto;
    "#,
    );
    assert!(
        matches!(result, ProofVerificationResult::Failed { .. }),
        "{result:?}"
    );
}

#[test]
fn user_predicate_named_points_to_keeps_its_declared_meaning() {
    let result = verify(
        r#"
        fn points_to(address: Int, value: Int) -> Bool { address == value }
        theorem reflexive(n: Int) ensures points_to(n, n) proof by auto;
    "#,
    );
    assert!(
        matches!(result, ProofVerificationResult::Verified(_)),
        "{result:?}"
    );
}

#[test]
fn renamed_predicate_has_the_same_truth_value() {
    let result = verify(
        r#"
        fn user_predicate(value: Bool) -> Bool { false }
        theorem false_claim() ensures user_predicate(true) proof by auto;
    "#,
    );
    assert!(
        matches!(result, ProofVerificationResult::Failed { .. }),
        "{result:?}"
    );
}

#[test]
fn machine_successor_requires_a_representable_next_grade() {
    let definitions = "
        type Budget is { amount:Int };
        pure fn fits(n:Int, e:Budget)->Bool { n >= 0 && e.amount >= 0 && e.amount <= n }
    ";
    for (premise, conclusion, accepted) in [
        ("n >= 0", "n + 1 > n", false),
        ("n < 9223372036854775807", "n + 1 > n", true),
        ("fits(n,e)", "fits(n + 1,e)", false),
        (
            "fits(n,e) && n < 9223372036854775807",
            "fits(n + 1,e)",
            true,
        ),
    ] {
        let source = format!(
            "{definitions} theorem t(n:Int,e:Budget) requires {premise}
            ensures {conclusion} proof by omega;"
        );
        let result = verify(&source);
        assert_eq!(
            matches!(result, ProofVerificationResult::Verified(_)),
            accepted,
            "{source}\n{result:?}"
        );
        if !accepted {
            assert!(
                format!("{result:?}").contains("n = 9223372036854775807"),
                "{result:?}"
            );
        }
    }
}

#[test]
fn exact_word_check_covers_quantifiers_scopes_and_untranslated_operands() {
    for source in [
        "theorem t(n:Int) requires n >= 0 : n * 2 >= 0 proof by omega;",
        "theorem t(): forall n:Int. n + 1 > n proof by smt;",
        "theorem t<T>(n:Int): n + 1 > n proof by omega;",
        "theorem t(n:Int,unused:Unknown): n + 1 > n proof by omega;",
        "theorem t(): forall n:Int. exists m:Int. m > n proof by smt;",
        "pure fn bump(x:Int)->Int { let x = x + 1; x } theorem t(x:Int): bump(x) > x proof by omega;",
        "pure fn bump(x:Int)->Int { let y = x + 1; y } theorem t(x:Int): bump(x) > x / 1 proof by omega;",
    ] {
        let result = verify(source);
        let ProofVerificationResult::Failed { unproved, .. } = result else {
            panic!("{source}: {result:?}")
        };
        assert!(
            format!("{unproved:?}").contains("signed"),
            "{source}: {unproved:?}"
        );
    }
}

#[test]
fn automatic_word_refutation_preserves_the_model_and_respects_exhaustion() {
    use verum_compiler::phases::proof_verification::ProofFailureKind;
    use verum_smt::ContextConfig;

    let source = "theorem boundary(rows:Int, devices:Int)
        requires rows >= 0 && devices > 0
        ensures (if devices < rows { devices } else { rows }) > 0
        proof by auto;";
    let result = verify_under(source, ProofVerificationPolicy::strict());
    let ProofVerificationResult::Failed {
        kind: ProofFailureKind::Counterexample, unproved, ..
    } = result else {
        panic!("expected a source counterexample, got {result:?}");
    };
    assert_eq!(unproved.len(), 1);
    assert!(unproved[0].goal.as_str().contains("rows = 0"), "{unproved:?}");

    let module = FastParser::new().parse_module_str(source, FileId::new(0)).unwrap();
    let ItemKind::Theorem(theorem) = &module.items[0].kind else { panic!("expected theorem") };
    let exhausted = Context::with_config(ContextConfig {
        timeout: Some(std::time::Duration::ZERO),
        ..Default::default()
    });
    let mut expired_engine = ProofSearchEngine::new();
    expired_engine.set_timeout(std::time::Duration::ZERO);
    for (mut engine, context) in [
        (ProofSearchEngine::new(), exhausted),
        (expired_engine, Context::new()),
    ] {
        let result = verify_proof_body_with_policy(
            &mut engine, &context, theorem, &Default::default(), None,
            Some(&module), &Default::default(), ProofVerificationPolicy::strict(),
        );
        assert!(matches!(result, ProofVerificationResult::Failed {
            kind: ProofFailureKind::Timeout, ..
        }), "{result:?}");
    }
}

#[test]
fn unsupported_source_calls_cannot_discharge_false_propositions() {
    let result = verify(
        r#"
        theorem false_claim() requires points_to(unknown_call(), 0)
            ensures points_to(unknown_call(), 0) : false proof by auto;
    "#,
    );
    assert!(
        matches!(result, ProofVerificationResult::Failed { .. }),
        "{result:?}"
    );
}

#[test]
fn matching_contracts_do_not_hide_a_failing_tactic() {
    let result = verify(
        r#"
        theorem explicit_failure() requires emp() ensures emp()
            proof by fail("deliberate refusal");
    "#,
    );
    assert!(
        matches!(result, ProofVerificationResult::Failed { .. }),
        "{result:?}"
    );
}

#[test]
fn matching_contracts_do_not_erase_an_admitted_proof() {
    let result = verify(
        r#"
        theorem unfinished() requires emp() ensures emp() proof by admit;
    "#,
    );
    let ProofVerificationResult::Verified(summary) = result else {
        panic!("{result:?}");
    };
    assert!(summary.has_incomplete_steps(), "{summary:?}");
}

#[test]
fn proof_summary_preserves_the_goal_and_evidence_kind() {
    let result = verify("theorem reflexive(n: Int) requires n > 0 : n == n proof by auto;");
    let ProofVerificationResult::Verified(summary) = result else {
        panic!("{result:?}");
    };
    assert_eq!(summary.evidence, ProofEvidence::TacticDischarge);
    assert_eq!(summary.goal.hypotheses.len(), 1);
    assert!(matches!(
        summary.goal.goal.kind,
        verum_ast::ExprKind::Binary {
            op: verum_ast::BinOp::Eq,
            ..
        }
    ));
    let result = verify("theorem assumption() : false;");
    let ProofVerificationResult::Verified(summary) = result else {
        panic!("{result:?}");
    };
    assert_eq!(summary.evidence, ProofEvidence::Assumed);
    assert!(!summary.has_incomplete_steps());
}

#[test]
fn written_branch_and_term_evidence_cannot_be_replaced_by_automatic_success() {
    for source in [
        "theorem t(b:Bool): true proof by cases on b { case true => fail(\"invalid evidence\"), case false => trivial };",
        "theorem t(b:Bool): true proof by cases on b { case true => { fail(\"invalid evidence\"); } case false => {} };",
        "theorem t(n:Int): true proof by induction on n { case _ => { have invented: false; } case _ => {} case _ => {} };",
        "theorem t(): true proof { fail(\"invalid evidence\"); }",
        "theorem t(): true proof { exact(missing); }",
        "theorem t(): true proof = missing;",
        "theorem t(): true proof by custom<Bool>();",
        "theorem t(): true proof by simp at absent;",
    ] {
        let result = verify(source);
        assert!(matches!(result, ProofVerificationResult::Failed { .. }), "{source}: {result:?}");
    }
}

#[test]
fn case_coverage_and_each_actual_conclusion_are_obligations() {
    for source in [
        "theorem t(b:Bool): b proof by cases on b { case true => {} case false => {} };",
        "theorem t(b:Bool): false proof by cases { case b == true => {} case b == false => {} };",
        "theorem t(b:Bool): true proof by cases { case b == true => trivial };",
        "theorem t(b:Bool): true proof by cases on b { case true where false => {} case false => {} };",
        "theorem t(b:Bool): true proof by cases { case b == true where false => {} case b == false => {} };",
        "theorem t(b:Bool): false proof by cases { case b && !b => {} };",
        "theorem t(): true proof by cases {};",
        "theorem t(b:Bool): true proof by cases on b { case unused => trivial };",
        "theorem t(n:Int): true proof by induction on n { case _ => {} };",
        "theorem t(n:Int): true proof by induction on n { case _ => {} case _ => {} case _ => {} case _ => {} };",
    ] {
        let result = verify(source);
        assert!(matches!(result, ProofVerificationResult::Failed { .. }), "{source}: {result:?}");
    }
}

#[test]
fn guarded_elimination_retains_valid_boolean_and_arithmetic_proofs() {
    for source in [
        "theorem t(b:Bool): b || !b proof by cases on b { case true => trivial, case false => trivial };",
        "theorem t(b:Bool): b || !b proof { cases b { case true => { show b by auto; } case false => { show !b by auto; } } }",
        "theorem t(n:Int): n >= 0 || n < 0 proof by cases { case n >= 0 => { show n >= 0 by assumption; } case n < 0 => { show n < 0 by assumption; } };",
        "theorem t(n:Int) requires n == 0 || n == 1 : n >= 0 proof by cases on n { case 0 => auto, case 1 => auto };",
        "theorem t(b:Bool): true proof by cases { case b == true => trivial, case b == false => trivial, case _ => trivial };",
        "theorem t(): true proof { show true by trivial; trivial; }",
        "theorem t(): true proof by exact(true);",
        "theorem t(): true proof by contradiction { show false by auto; };",
        "theorem nonnegative_double(n:Int) requires n >= 0 requires n <= 4611686018427387903 : n * 2 >= 0 { proof { have lower_bound: n >= 0 by assumption; show n * 2 >= 0 by omega; } }",
        "theorem nonnegative_double(n:Int) requires n >= 0 requires n <= 4611686018427387903 : n * 2 >= 0 proof by induction on n { case _ => auto, case _ => auto, case _ => auto };",
        "theorem nonnegative_double(n:Int) requires n >= 0 requires n <= 4611686018427387903 : n * 2 >= 0 proof by { induction n; all_goals { auto } };",
    ] {
        let result = verify(source);
        let ProofVerificationResult::Verified(summary) = result else { panic!("{source}: {result:?}") };
        assert!(!summary.has_incomplete_steps(), "{source}: {summary:?}");
    }
}

#[test]
fn quantified_examples_preserve_their_domain_and_witness_constraints() {
    for source in [
        "theorem additive_identity(): forall n: Int. n + 0 == n proof by smt;",
        "theorem zero_exists(): exists n: Int. n == 0 proof by smt;",
    ] {
        let result = verify(source);
        assert!(matches!(result, ProofVerificationResult::Verified(_)), "{source}: {result:?}");
    }
    let source = "theorem impossible_bound(lower: Int) requires lower >= 1000000 : exists n: Int. n >= lower && n < 1000000 proof by smt;";
    let result = verify(source);
    assert!(matches!(result, ProofVerificationResult::Failed { .. }), "{result:?}");
}

#[test]
fn contradiction_cannot_discard_an_unproved_false_goal() {
    for source in [
        "theorem t(): true => false proof by contradiction {};",
        "theorem t(b:Bool): b proof by contradiction { trivial; };",
        "theorem t(): true proof by contradiction { fail(\"invalid evidence\"); };",
    ] {
        let result = verify(source);
        assert!(matches!(result, ProofVerificationResult::Failed { .. }), "{source}: {result:?}");
    }
}

#[test]
fn integer_induction_requires_negative_and_positive_obligations() {
    for source in [
        "theorem t(n:Int): n >= 0 proof by induction on n { case _ => {} case _ => {} case _ => {} };",
        "theorem t(n:Int): n >= 0 proof by { induction n; auto };",
        "theorem t(n:Int): true proof by induction on n { case _ => {} case _ => {} };",
        "theorem t(n:Int): true proof by strong_induction on n { case _ => trivial };",
        "theorem t(n:Int): true proof by well_founded_induction on n ordered_by invalid { case _ => trivial };",
    ] {
        let result = verify(source);
        assert!(matches!(result, ProofVerificationResult::Failed { .. }), "{source}: {result:?}");
    }
    let source = "theorem t(n:Int) requires n >= 0 requires n <= 4611686018427387903 : n * 2 >= 0 proof by induction on n { case _ => {} case _ => { have ih: n >= 0 && n <= 4611686018427387903 => n * 2 >= 0 by assumption; } case _ => {} };";
    let result = verify(source);
    assert!(matches!(result, ProofVerificationResult::Verified(_)), "{result:?}");
}

#[test]
fn shared_helper_graphs_preserve_symbolic_arguments_and_dead_branches() {
    let mut definitions =
        String::from("pure fn p0(n:Int)->Bool { if false { n / 0 == 4 } else { n == 0 } }\n");
    for level in 1..=18 {
        let parent = level - 1;
        definitions.push_str(&format!(
            "pure fn p{level}(n:Int)->Bool {{ p{parent}(n) && p{parent}(n) }}\n"
        ));
    }
    let chain = vec!["p18(n)"; 80].join(" && ");
    for (other, expected_witness) in [("!p18(n + 1)", false), ("p18(n + 1)", true)] {
        let source = format!(
            "{definitions} theorem t(n:Int) requires n == 0 : {chain} && {other} proof by smt;"
        );
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let ItemKind::Theorem(theorem) = &module.items.last().unwrap().kind else {
            unreachable!()
        };
        let result = verum_smt::source_words::refute(
            &Context::new(),
            theorem,
            &theorem.proposition,
            Some(&module),
            &Default::default(),
        ).map(|reason| reason.to_string());
        if expected_witness {
            assert!(
                result.as_deref().is_some_and(|m| m.contains("n = 0")),
                "{result:?}"
            );
        } else {
            assert_eq!(result, None);
        }
    }
}

#[test]
fn signed_division_and_remainder_use_executable_truncation() {
    for (goal, failure) in [
        ("n / 2 == -2 && n % 2 == -1", None),
        ("n / 2 == -3 || n % 2 == 1", Some("n = -5")),
        ("n / 0 == n", Some("inconclusive")),
    ] {
        let source = format!("theorem t(n:Int) requires n == -5 : {goal} proof by smt;");
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let ItemKind::Theorem(theorem) = &module.items[0].kind else {
            panic!("missing theorem")
        };
        let verdict = verum_smt::source_words::refute(
            &Context::new(),
            theorem,
            &theorem.proposition,
            Some(&module),
            &Default::default(),
        ).map(|reason| reason.to_string());
        match failure {
            Some(evidence) => assert!(
                verdict.as_ref().is_some_and(|m| m.contains(evidence)),
                "{verdict:?}"
            ),
            None => assert_eq!(verdict, None),
        }
    }
}

#[test]
fn signed_word_refutation_matches_vbc_bitwise_and_shift_counts() {
    // A non-refutation is not a tactic discharge. Check the independent
    // executable-word guard directly, including the model of every mutation.
    for (inputs, goal) in [
        ("x == -8 && k == 1", "(x >> k) == -4"),
        ("x == -8 && k == 64", "(x >> k) == -8"),
        ("x == -8 && k == 65", "(x >> k) == -4"),
        ("x == -8 && k == -1", "(x >> k) == -1"),
        ("x == 1 && k == 64", "(x << k) == 1"),
        ("x == 1 && k == -1", "(x << k) < 0"),
        (
            "x == -8 && k == 3",
            "(x | k) == -5 && (x & k) == 0 && (x ^ k) == -5",
        ),
        ("x == -8 && k == 7", "(~x) == k"),
    ] {
        for negate in [false, true] {
            let op = if negate { "!" } else { "" };
            let source =
                format!("theorem t(x:Int,k:Int) requires {inputs} : {op}({goal}) proof by smt;");
            let module = FastParser::new()
                .parse_module_str(&source, FileId::new(0))
                .unwrap();
            let ItemKind::Theorem(theorem) = &module.items[0].kind else {
                panic!("missing theorem")
            };
            let verdict = verum_smt::source_words::refute(
                &Context::new(),
                theorem,
                &theorem.proposition,
                Some(&module),
                &Default::default(),
            ).map(|reason| reason.to_string());
            if negate {
                let witness = verdict.expect("negation must be refuted");
                assert!(witness.contains("counterexample"), "{source}: {witness}");
                for binding in inputs.split(" && ") {
                    assert!(
                        witness.contains(&binding.replace("==", "=")),
                        "{source}: {witness}"
                    );
                }
            } else {
                assert_eq!(verdict, None, "{source}");
            }
        }
    }
}

#[test]
fn signed_word_refutation_keeps_untranslated_bit_operands_inconclusive() {
    for source in [
        "theorem t(x:UInt64): (x >> 1) == 0 proof by smt;",
        "theorem t(x:UInt32): (~x) == 0 proof by smt;",
        "theorem t(x:Int): (x ^ absent_call(x)) == 0 proof by smt;",
    ] {
        let module = FastParser::new()
            .parse_module_str(source, FileId::new(0))
            .unwrap();
        let ItemKind::Theorem(theorem) = &module.items[0].kind else {
            panic!("missing theorem")
        };
        let verdict = verum_smt::source_words::refute(
            &Context::new(),
            theorem,
            &theorem.proposition,
            Some(&module),
            &Default::default(),
        ).map(|reason| reason.to_string());
        assert!(
            verdict
                .as_deref()
                .is_some_and(|v| v.contains("inconclusive")),
            "{source}: {verdict:?}"
        );
    }
}

#[test]
fn only_unconditionally_asserted_word_equalities_specialize_helper_calls() {
    for (premise, failure) in [
        ("p.x == 3 && 2 == p.y", None),
        ("p.x == 3 || p.y == 2", Some("counterexample")),
        ("p.x != 3 => p.y == 2", Some("counterexample")),
    ] {
        let source = format!(
            "type Pair is {{ x:Int, y:Int }}; pure fn total(p:Pair)->Int {{ p.x + p.y }}
            theorem t(p:Pair) requires {premise} : total(p) == 5 proof by auto;"
        );
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let ItemKind::Theorem(theorem) = &module.items[2].kind else {
            panic!("missing theorem")
        };
        let result = verum_smt::source_words::refute(
            &Context::new(),
            theorem,
            &theorem.proposition,
            Some(&module),
            &Default::default(),
        ).map(|reason| reason.to_string());
        match failure {
            None => assert_eq!(result, None),
            Some(expected) => assert!(
                result
                    .as_deref()
                    .is_some_and(|text| text.contains(expected)),
                "{result:?}"
            ),
        }
    }
}

#[test]
fn automatic_local_record_proofs_check_constructor_domains_on_the_taken_path() {
    let definitions = r#"
        type Digit is { value: Int{>= 0, <= 2} };
        fn step(x: &Digit) -> Digit {
            let n = x.value + 1;
            if n == 3 { Digit { value: 0 } } else { Digit { value: n } }
        }
        fn read(x: &Digit) -> Int { x.value }
    "#;
    let claim = r#"
        theorem period(x: Digit)
            ensures read(&step(&step(&step(&x)))) == x.value
            proof by auto;
    "#;
    let source = format!("{definitions}{claim}");
    let actual = verify_under(&source, ProofVerificationPolicy::strict());
    assert!(matches!(actual, ProofVerificationResult::Verified(ref s)
        if s.evidence == ProofEvidence::TacticDischarge), "{actual:?}");

    // A wrong but still well-typed step must yield a concrete input.
    let changed = source.replace("Digit { value: 0 }", "Digit { value: 1 }");
    let actual = verify_under(&changed, ProofVerificationPolicy::strict());
    assert!(matches!(actual, ProofVerificationResult::Failed {
        kind: verum_compiler::phases::proof_verification::ProofFailureKind::Counterexample, ..
    }), "{actual:?}");
    assert!(format!("{actual:?}").contains("x.value = "), "{actual:?}");

    for rejected in [
        // Constructor without the upper bound. The conclusion about its
        // field alone is true, but the call itself can violate the type.
        format!("{definitions} fn bad(x:&Digit) -> Digit {{ Digit {{ value: x.value + 1 }} }}
            theorem t(x:Digit) ensures bad(&x).value == x.value + 1 proof by auto;"),
        // Two calls at the same arguments in opposite branches cannot
        // share a guarded domain check from the first occurrence.
        format!("{definitions} fn bad(x:Int) -> Digit {{ Digit {{ value: x }} }}
            theorem t(n:Int) requires n >= 0
            ensures (if n < 3 {{ bad(n).value }} else {{ bad(n).value }}) == n proof by auto;"),
        format!("{definitions} theorem t(x: Digit) requires x.value > 2
            ensures step(&x).value == 2 proof by auto;"),
        source.replace("proof by auto", "proof by fail(\"no supplied proof\")"),
        source.replace("proof by auto", "proof by admit"),
    ] {
        let actual = verify_under(&rejected, ProofVerificationPolicy::strict());
        assert!(matches!(actual, ProofVerificationResult::Failed { .. }), "{rejected}: {actual:?}");
    }
}

#[test]
fn automatic_word_proofs_preserve_field_identity_and_operator_domains() {
    for (source, expected) in [
        ("type Point is { a: Int, b: Int }; fn flip(p:&Point) -> Point {
             Point { b:p.a, a:p.b } }
          theorem t(p:Point) ensures flip(&p).b == p.a proof by auto;", true),
        ("type Point is { a: Int, b: Int }; fn flip(p:&Point) -> Point {
             Point { b:p.a, a:p.b } }
          theorem t(p:Point) ensures flip(&p).b == p.b proof by auto;", false),
        ("type Bit is { value:Bool }; fn invert(x:&Bit) -> Bit { Bit { value: !x.value } }
          theorem t(x:Bit) ensures invert(&invert(&x)).value == x.value proof by auto;", true),
        ("type Bit is { value:Bool }; fn invert(x:&Bit) -> Bit { Bit { value: x.value } }
          theorem t(x:Bit) ensures invert(&x).value != x.value proof by auto;", false),
        ("theorem t(x:Int) ensures (x << 1) == x + x proof by auto;", true),
        ("theorem t(x:Int) ensures (x << 1) > x proof by auto;", false),
        ("theorem t(k:Int) requires k >= 0 && k <= 62
          ensures (1 << k) > 0 proof by auto;", true),
        ("theorem t(k:Int) requires k >= 0 && k <= 63
          ensures (1 << k) > 0 proof by auto;", false),
        ("theorem t(n:Int{>= 1, <= 12}) ensures n % n == 0 proof by auto;", true),
        ("theorem t(n:Int{>= 0, <= 12}) ensures n % n == 0 proof by auto;", false),
        // The first conjunct makes the remainder well-defined. Reversing
        // them would let a premise justify its own undefined operation.
        ("theorem t(n:Int) requires n != 0 && n % n == 0
          ensures n + 0 == n proof by auto;", true),
        ("theorem t(n:Int) requires n % n == 0 && n != 0
          ensures n + 0 == n proof by auto;", false),
        ("theorem t(n:Int) ensures n == 0 || n % n == 0 proof by auto;", true),
        ("theorem t(n:Int) ensures n % n == 0 || n == 0 proof by auto;", false),
        // A permanently dead branch still needs a well-typed translation.
        ("theorem t(n:Int) ensures (if true { n } else { false }) == n proof by auto;", false),
        ("theorem t(n:Int) ensures true || n proof by auto;", false),
        ("theorem t(n:Int) requires n == 0 && n > 0
          ensures n + 1 == n proof by auto;", false),
    ] {
        let actual = verify_under(source, ProofVerificationPolicy::strict());
        assert_eq!(matches!(actual, ProofVerificationResult::Verified(_)), expected,
            "{source}: {actual:?}");
    }
}

#[test]
fn compiler_protocol_laws_require_complete_explicit_evidence() {
    use std::time::Duration;
    use verum_compiler::phases::proof_verification::verify_impl_axioms;
    use verum_verification::protocol_axioms::{
        ProtocolAxiomStatus, protocol_record_fields, verify_module_protocol_axioms,
    };

    for (claim, proof, accepted) in [
        ("true && true", "proof law by { split; trivial; trivial };", true),
        ("true && true", "proof law by split;", false),
        ("true && false", "proof law by split;", false),
        ("false || true", "proof law by left;", false),
        ("false", "proof law by admit;", false),
        ("false", "proof law by sorry;", false),
        ("false", "proof law by try { admit };", false),
        ("true", "proof law by admit; proof law by trivial;", false),
        ("true", "proof law by trivial; proof law by admit;", false),
        ("true", "proof typo by trivial;", false),
        ("false", "", false),
        ("true", "", true),
    ] {
        let source = format!(
            "type Laws is protocol {{ axiom law() ensures {claim}; }};
             type Carrier is {{ value: Int }};
             implement Laws for Carrier {{ {proof} }}"
        );
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .expect("valid protocol and implementation");
        let ItemKind::Type(protocol) = &module.items[0].kind else {
            panic!("missing protocol");
        };
        let ItemKind::Impl(implementation) = &module.items[2].kind else {
            panic!("missing implementation");
        };
        let report = verify_impl_axioms(
            implementation,
            protocol,
            &protocol_record_fields(&module),
            Duration::from_secs(5),
        );
        let strict = verify_module_protocol_axioms(&module, 5000, false);
        assert_eq!(report.outcomes.len(), strict.outcomes.len());
        assert_eq!(report.is_fully_verified(), accepted, "{source}: {report:?}");
        for (actual, expected) in report.outcomes.iter().zip(&strict.outcomes) {
            assert_eq!(actual.status, expected.status, "{source}");
            assert_eq!(actual.origin_span, expected.origin_span);
        }
        if proof.contains("typo") {
            assert_eq!(report.outcomes[1].status, ProtocolAxiomStatus::UnknownProofClause);
        }
    }
}

#[test]
fn a_named_rewrite_location_must_exist_in_the_source_context() {
    let good = verify(
        "theorem t(a:Bool,b:Bool) requires a == b requires a : b proof by { rewrite h0 at h1; assumption };",
    );
    assert!(
        matches!(good, ProofVerificationResult::Verified(_)),
        "{good:?}"
    );
    let bad = verify(
        "theorem t(a:Bool,b:Bool) requires a == b : a == b proof by { rewrite h0 at h9; reflexivity };",
    );
    assert!(
        matches!(bad, ProofVerificationResult::Failed { .. }),
        "{bad:?}"
    );
}

#[test]
fn tactic_alternatives_cannot_turn_an_exhausted_budget_into_success() {
    use verum_common::{Heap, List};
    use verum_smt::proof_search::{ProofError, ProofGoal, ProofTactic as T, SolverStop};

    let module = FastParser::new()
        .parse_module_str("theorem t(): true proof by auto;", FileId::new(0))
        .unwrap();
    let ItemKind::Theorem(theorem) = &module.items[0].kind else {
        unreachable!()
    };
    let goal = ProofGoal::new(theorem.proposition.as_ref().clone());
    let expired = || T::Smt {
        solver: None,
        timeout_ms: Some(0),
    };
    let mut engine = ProofSearchEngine::new();
    for tactic in [
        T::Try(Heap::new(expired())),
        T::Alt(Heap::new(expired()), Heap::new(T::Done)),
        T::First(List::from_iter([expired(), T::Done])),
        T::Repeat(Heap::new(expired())),
    ] {
        let result = engine.execute_tactic(&tactic, &goal);
        assert!(
            matches!(result, Err(ProofError::SmtStopped(SolverStop::Timeout))),
            "{result:?}"
        );
    }
    let ordinary = T::Fail {
        message: "SmtTimeout".into(),
    };
    let alternate = T::Alt(Heap::new(ordinary), Heap::new(T::Done));
    assert!(engine.execute_tactic(&alternate, &goal).unwrap().is_empty());
}

#[test]
fn a_trailing_proposition_cannot_discard_postconditions() {
    for source in [
        "theorem t(x: Int) ensures x == 0 : x == x proof by auto;",
        "theorem t(x: Int) requires x > 0 ensures x >= 0, x != 0 : x < 0 proof by auto;",
        "theorem t(x: Int) requires x > 0 ensures x >= 0 : x == x proof by auto;",
        "theorem t(x: Int) ensures 1 + 1 == 2 : x == x proof by auto;",
        "theorem t(x: Int) ensures x == x : x == 0 proof by auto;",
        "theorem t(x: Int) requires x > 0 ensures x > 0, x < 0 : x != 0 proof by auto;",
        "theorem t(x: Int) requires x == 1 ensures x == 2 : x == 1 proof by assumption;",
    ] {
        for policy in [ProofVerificationPolicy::draft(), ProofVerificationPolicy::strict()] {
            let verdict = verify_under(source, policy);
            assert!(matches!(verdict, ProofVerificationResult::Failed { .. }), "{source}: {verdict:?}");
        }
    }
    for source in [
        "theorem t(x: Int) requires x > 0 ensures x >= 0 : x != 0 proof by auto;",
        "theorem t(x: Int) requires x > 0 ensures x > 0 : x != 0 proof by auto;",
        "theorem t(x: Int) requires x > 0 ensures x >= 0, x != 0 proof by auto;",
    ] {
        for policy in [ProofVerificationPolicy::draft(), ProofVerificationPolicy::strict()] {
            let verdict = verify_under(source, policy);
            assert!(matches!(verdict, ProofVerificationResult::Verified(_)), "{source}: {verdict:?}");
        }
    }
}

#[test]
fn mixed_conclusions_audit_all_goals_at_their_own_locations() {
    use verum_compiler::phases::proof_verification::check_theorem_honesty_with_policy;

    let source = "theorem t(x: Int) requires x > 0, x < 10 ensures x > 0 : x < 10 proof by auto;";
    let module = FastParser::new().parse_module_str(source, FileId::new(0)).unwrap();
    let ItemKind::Theorem(theorem) = &module.items[0].kind else { panic!("missing theorem") };
    let (errors, warnings) =
        check_theorem_honesty_with_policy(theorem, ProofVerificationPolicy::strict());
    assert!(warnings.is_empty());
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].rule.code(), "ARH-003");
    assert_eq!(errors[0].span, Some(theorem.ensures[0].span));
    assert!(errors[0].clause_text.contains("x < 10"), "{errors:?}");
    let (draft_errors, draft_warnings) =
        check_theorem_honesty_with_policy(theorem, ProofVerificationPolicy::draft());
    assert!(draft_errors.is_empty());
    assert_eq!(draft_warnings, errors);

    let source = "theorem t(x: Int) requires x > 0 ensures x >= 0, x != 0 : x == x proof by auto;";
    let module = FastParser::new().parse_module_str(source, FileId::new(0)).unwrap();
    let ItemKind::Theorem(theorem) = &module.items[0].kind else { panic!("missing theorem") };
    for policy in [ProofVerificationPolicy::draft(), ProofVerificationPolicy::strict()] {
        let (errors, warnings) = check_theorem_honesty_with_policy(theorem, policy);
        assert!(warnings.is_empty());
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].rule.code(), "ARH-002");
        let span = errors[0].span.expect("location of the trailing proposition");
        assert_eq!(&source[span.start as usize..span.end as usize], "x == x");
    }
}
