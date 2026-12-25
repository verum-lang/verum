#![allow(
    dead_code,
    unused_imports,
    unused_variables,
    unused_mut,
    unused_must_use,
    unused_unsafe,
    deprecated,
    unexpected_cfgs,
    unused_comparisons,
    forgetting_copy_types,
    useless_ptr_null_checks,
    unused_assignments
)]
// Tests for optimizer module
// Migrated from src/optimizer.rs per AGENTS.md standards

use verum_smt::optimizer::*;
use z3::ast::Bool;

#[test]
fn test_maxsat_solver() {
    let mut solver = MaxSATSolver::new();

    // Add some hard and soft clauses
    let x = Bool::new_const("x");
    let y = Bool::new_const("y");

    solver.add_hard(Bool::or(&[&x, &y]));
    solver.add_soft(x.clone(), 1).unwrap();
    solver.add_soft(y.clone(), 2).unwrap();

    let result = solver.solve();
    assert_eq!(result.status, z3::SatResult::Sat);
}

// =============================================================================
// OptimizerConfig.method wiring tests
// =============================================================================
//

// Pin: `OptimizerConfig.method` reaches Z3's `:opt.priority`
// parameter through `Z3Optimizer::new`. Pre-fix the field landed
// on the optimizer but no code path consulted it, so callers
// that set `method = Pareto` for multi-objective frontier
// exploration silently got the lex default.

#[test]
fn optimizer_config_method_default_is_lexicographic() {
    let cfg = OptimizerConfig::default();
    assert!(matches!(cfg.method, OptimizationMethod::Lexicographic));
}

#[test]
fn optimizer_method_round_trips_for_all_variants() {
    // Pin: every documented method variant is constructible and
    // round-trips through the config without coupling. This
    // catches a future regression where someone removes a
    // variant or changes the discriminant ordering.
    for method in [
        OptimizationMethod::Lexicographic,
        OptimizationMethod::Pareto,
        OptimizationMethod::Independent,
        OptimizationMethod::Box,
    ] {
        let cfg = OptimizerConfig {
            method: method.clone(),
            ..OptimizerConfig::default()
        };
        assert_eq!(cfg.method, method);
    }
}

#[test]
fn optimizer_constructor_accepts_all_methods_without_panic() {
    // Pin: Z3Optimizer::new wires `method` into Z3's
    // :opt.priority via Params. The visible failure mode if
    // priority_str were set to something Z3 rejects (e.g. an
    // unknown symbol) would be a panic at set_params time. This
    // test exercises the wire-up for every variant — if a
    // future change introduces a typo or a Z3-incompatible
    // priority string, it surfaces here, not in production
    // optimizer construction.
    for method in [
        OptimizationMethod::Lexicographic,
        OptimizationMethod::Pareto,
        OptimizationMethod::Independent,
        OptimizationMethod::Box,
    ] {
        let cfg = OptimizerConfig {
            method: method.clone(),
            ..OptimizerConfig::default()
        };
        let _opt = Z3Optimizer::new(cfg);
        // If we got here, set_params accepted the priority.
    }
}

#[test]
fn maxsat_groups_penalties_and_does_not_wrap_the_cost() {
    let mut solver = MaxSATSolver::new();
    let flag = Bool::new_const("flag");
    solver.add_soft(flag.clone(), 1).unwrap();
    solver.add_soft(flag.not(), 3).unwrap();
    for _ in 0..2 {
        solver.add_soft(Bool::from_bool(false), u64::MAX).unwrap();
    }
    let result = solver.solve();
    assert_eq!(result.status, z3::SatResult::Sat);
    assert_eq!(result.cost, Some(u128::from(u64::MAX) * 2 + 1));
    assert_eq!(result.satisfied_clauses.as_slice(), &[1]);
}

#[test]
fn unsatisfiable_maxsat_has_no_optimum() {
    let mut solver = MaxSATSolver::new();
    solver.add_hard(Bool::from_bool(false));
    let result = solver.solve();
    assert_eq!(result.status, z3::SatResult::Unsat);
    assert_eq!(result.cost, None);
}
