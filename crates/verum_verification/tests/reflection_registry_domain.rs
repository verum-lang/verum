//! Compare ordinary body VCs with the public reflection/discharge path.
//! The parsed declarations determine both goals and all definitions.
use std::time::Duration;
use verum_ast::{FileId, FunctionDecl, ItemKind, Module};
use verum_fast_parser::FastParser;
use verum_smt::context::{Context, ContextConfig};
use verum_smt::expr_to_smtlib::{ReflectionTypeEnv, try_reflect_function_with_env};
use verum_smt::proof_search::{ProofError, ProofGoal, ProofSearchEngine, ProofTerm, SolverStop};
use verum_smt::refinement_reflection::RefinementReflectionRegistry;
use verum_verification::HoareZ3Verifier;
use verum_verification::vcgen::{VCGenerator, VCKind};
use z3::{SatResult, Solver};

fn function(module: &Module, index: usize) -> &FunctionDecl {
    let ItemKind::Function(f) = &module.items[index].kind else {
        panic!("expected function at index {index}")
    };
    f
}

fn premises(registry: &RefinementReflectionRegistry) -> SatResult {
    // Observe the exact emitted definitions on a separate solver. Nothing
    // is inserted into the proof engine except the registry itself.
    let solver = Solver::new();
    let block = registry.to_smtlib_block();
    if !block.as_str().is_empty() {
        solver.load_smtlib2(block.as_str()).unwrap();
    }
    solver.check()
}

fn discharge(registry: RefinementReflectionRegistry, goal: &ProofGoal) -> bool {
    let mut engine = ProofSearchEngine::new();
    engine.set_reflection_registry(registry);
    engine
        .try_smt_discharge(&Context::new(), goal)
        .unwrap()
        .is_some()
}

#[test]
fn an_unrelated_partial_definition_must_not_prove_the_opposite_contract() {
    for (relation, expected) in [(">", true), ("<=", false)] {
        // Well below the signed i128 boundary, above the entire u64 range.
        // Keep the effect of inconsistent definitions separate from sign loss.
        let amount = "18446744073709551616u128";
        let source = format!(
            "fn amount(n: Int) -> UInt128 {{ {amount} }}
             fn demand(x: UInt128) -> UInt128 requires x {relation} 1u128 {{ x }}
             fn direct() -> UInt128 {{ demand({amount}) }}
             fn relay(n: Int) -> UInt128 ensures amount(n) {relation} 1u128 {{ amount(n) }}
             fn paradox(n: Int) -> Bool requires n != 0 {{
                 if n == 0 {{ !paradox(0) }} else {{ true }}
             }}"
        );
        let module = FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let table = VCGenerator::build_module_contract_table(&module);
        let mut generator = VCGenerator::new().with_symbol_table(table);
        let vcs = generator.generate_body_obligation_vcs(function(&module, 2));
        assert_eq!(vcs.len(), 1);
        assert_eq!(
            generator.obligation_meta(0).unwrap().kind,
            VCKind::Precondition
        );
        let ctx = Context::new();
        let outcome = HoareZ3Verifier::new(&ctx)
            .verify_labeled_formula(&vcs[0].formula.simplify())
            .unwrap();
        assert_eq!(outcome.valid, expected);
        assert_eq!(outcome.failed_labels.contains(&0), !expected);

        // The declaration determines the query. Only the inventory changes.
        let goal = ProofGoal::new(function(&module, 3).ensures[0].clone());
        let mut registry = RefinementReflectionRegistry::new();
        assert!(registry.is_empty());
        assert_eq!(premises(&registry), SatResult::Sat);
        assert!(!discharge(registry.clone(), &goal));

        let env = ReflectionTypeEnv::from_module(&module);
        let definition = try_reflect_function_with_env(function(&module, 0), &env).unwrap();
        registry.register(definition).unwrap();
        assert_eq!(premises(&registry), SatResult::Sat);
        assert_eq!(discharge(registry.clone(), &goal), expected);

        // n = 0 is outside the declared domain. The source has no recursive
        // step on its domain. A universal, unguarded equation would have one.
        let partial = try_reflect_function_with_env(function(&module, 4), &env).unwrap();
        registry.register(partial).unwrap();
        assert!(registry.open_entry_drops().is_empty());
        assert_eq!(premises(&registry), SatResult::Sat);
        assert_eq!(discharge(registry, &goal), expected);
    }
}

#[test]
fn joint_background_is_rechecked_when_the_registry_is_replaced() {
    // The recursive call always reaches a base case in one step.
    // The universal definition has the constant model settle = 13.
    let module = FastParser::new()
        .parse_module_str(
            "fn settle(n: Int) -> Int { if n == 0 { 13 } else { settle(0) } }
             fn observe() -> Int ensures settle(1) == 13 { settle(1) }
             fn changed() -> Int ensures settle(1) != 13 { settle(1) }",
            FileId::new(0),
        )
        .unwrap();
    let env = ReflectionTypeEnv::from_module(&module);
    let mut registry = RefinementReflectionRegistry::new();
    registry
        .register(try_reflect_function_with_env(function(&module, 0), &env).unwrap())
        .unwrap();
    assert!(registry.open_entry_drops().is_empty());
    let good = ProofGoal::new(function(&module, 1).ensures[0].clone());
    let bad = ProofGoal::new(function(&module, 2).ensures[0].clone());

    let mut engine = ProofSearchEngine::new();
    engine.set_reflection_registry(registry.clone());
    let spent = Context::with_config(ContextConfig::default().with_timeout(Duration::ZERO));
    assert!(matches!(
        engine.try_smt_discharge(&spent, &good),
        Err(ProofError::SmtStopped(SolverStop::Timeout))
    ));
    let ctx = Context::new();
    assert!(matches!(
        engine.try_smt_discharge(&ctx, &good),
        Ok(Some(ProofTerm::SmtProof { solver, .. })) if solver.as_str() == "z3"
    ));
    assert!(engine.try_smt_discharge(&ctx, &bad).unwrap().is_none());

    // The negative fact alone is consistent for an uninterpreted settle.
    // Both sides separately admit models. Only the combination is UNSAT.
    engine.set_reflection_registry(RefinementReflectionRegistry::new());
    engine.register_axiom(bad.goal.clone());
    assert!(engine.try_smt_discharge(&ctx, &good).unwrap().is_none());
    engine.set_reflection_registry(registry);
    for goal in [&good, &bad] {
        let result = engine.try_smt_discharge(&ctx, goal);
        assert!(
            matches!(&result, Err(ProofError::SmtStopped(SolverStop::Unknown(reason)))
                if reason.as_str() == "inconsistent SMT background"),
            "{result:?}"
        );
    }
    engine.set_reflection_registry(RefinementReflectionRegistry::new());
    assert!(engine.try_smt_discharge(&ctx, &good).unwrap().is_none());
}

#[test]
fn a_partial_definition_constrains_only_the_intersection_of_its_requires() {
    let module = FastParser::new()
        .parse_module_str(
            "fn bounded(n: Int) -> Int requires n > 0, n < 3 { n + 7 }",
            FileId::new(0),
        )
        .unwrap();
    let env = ReflectionTypeEnv::from_module(&module);
    let mut registry = RefinementReflectionRegistry::new();
    let bounded = try_reflect_function_with_env(function(&module, 0), &env).unwrap();
    registry.register(bounded).unwrap();
    assert!(registry.open_entry_drops().is_empty());
    let block = registry.to_smtlib_block();
    assert!(!block.is_empty());
    for (n, inside) in [(0, false), (1, true), (2, true), (3, false)] {
        for (op, agrees) in [("=", true), ("distinct", false)] {
            let query = format!("{block}\n(assert ({op} (bounded {n}) {}))", n + 7);
            let solver = Solver::new();
            solver.load_smtlib2(query.as_str()).unwrap();
            assert_eq!(
                solver.check(),
                if !inside || agrees {
                    SatResult::Sat
                } else {
                    SatResult::Unsat
                },
                "{query}"
            );
        }
    }
}

#[test]
fn a_renamed_partial_function_does_not_depend_on_the_old_spelling() {
    let module = FastParser::new()
        .parse_module_str(
            "fn upstream(n: Int) -> Int requires n > 0 { n + 1 }",
            FileId::new(0),
        )
        .unwrap();
    let env = ReflectionTypeEnv::from_module(&module);
    let mut f = try_reflect_function_with_env(function(&module, 0), &env).unwrap();
    assert_eq!(f.requires_smtlib.len(), 1);
    f.name = "local_fn".into();
    let mut registry = RefinementReflectionRegistry::new();
    registry.register(f).unwrap();
    assert!(registry.open_entry_drops().is_empty());
    let block = registry.to_smtlib_block();
    assert!(!block.as_str().contains("upstream"));
    for (conditions, expected) in [
        ("(= (local_fn 0) 73)", SatResult::Sat),
        ("(= (local_fn 0) 91)", SatResult::Sat),
        ("(distinct (local_fn 1) 2)", SatResult::Unsat),
    ] {
        let solver = Solver::new();
        solver
            .load_smtlib2(format!("{block}\n(assert {conditions})"))
            .unwrap();
        assert_eq!(solver.check(), expected, "{block}");
    }
}
