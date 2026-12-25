//! T6064. Keep the solver's logic separate from its labels and scopes.
use verum_common::Text;
use verum_smt::z3_backend::{AdvancedResult, Z3Solver};
use z3::ast::{Bool, Int};

#[test]
fn a_tracking_label_must_not_constrain_an_existing_variable() {
    let flag = Bool::new_const("flag");
    let mut solver = Z3Solver::new(None);
    solver.assert_tracked(&flag.not(), "flag");
    assert!(matches!(solver.check_sat(), AdvancedResult::Sat { .. }));
}

#[test]
fn minimal_core_contains_the_two_indispensable_assumptions() {
    let x = Int::new_const("x");
    let mut solver = Z3Solver::new(None);
    solver.assert_tracked(&x.eq(3), "three");
    solver.assert_tracked(&x.eq(5), "five");
    assert!(matches!(solver.check_sat(), AdvancedResult::Unsat { .. }));
    let core = solver.get_minimal_unsat_core().unwrap();
    assert!(core.is_minimal);
    assert_eq!(core.assertions.len(), 2);
    assert!(core.assertions.contains(&Text::from("three")));
    assert!(core.assertions.contains(&Text::from("five")));
}

#[test]
fn an_empty_hard_goal_must_still_optimize_soft_constraints() {
    let flag = Bool::new_const("flag");
    let mut solver = Z3Solver::new(None);
    solver.enable_optimization();
    solver.assert_soft(&flag, 3);
    solver.assert_soft(&flag.not(), 1);
    let AdvancedResult::SatOptimal {
        model: Some(model), ..
    } = solver.check_sat()
    else {
        panic!("the optimizer did not return a model");
    };
    assert_eq!(model.eval(&flag, true).unwrap().as_bool(), Some(true));
}

#[test]
fn popped_hard_constraints_must_not_stick_in_the_optimizer() {
    let x = Int::new_const("x");
    let mut solver = Z3Solver::new(None);
    solver.enable_optimization();
    solver.push();
    solver.assert(&x.eq(1));
    assert!(matches!(
        solver.check_sat(),
        AdvancedResult::SatOptimal { .. }
    ));
    solver.pop().unwrap();
    solver.assert(&x.eq(2));
    assert!(matches!(
        solver.check_sat(),
        AdvancedResult::SatOptimal { .. }
    ));
}

#[test]
fn labels_are_groups_and_hard_background_stays_active() {
    let x = Int::new_const("x");
    let mut solver = Z3Solver::new(None);
    solver.assert(&x.ge(0));
    solver.assert_tracked(&x.lt(5), "spare");
    solver.push();
    solver.assert_tracked(&x.lt(0), "group");
    solver.assert_tracked(&x.ge(-10), "group");
    let core = solver.get_minimal_unsat_core().unwrap();
    assert_eq!(core.assertions.len(), 1);
    assert!(core.assertions.contains(&Text::from("group")));
    solver.pop().unwrap();
    assert!(solver.get_minimal_unsat_core().is_err());
    solver.clear_assertions();
    solver.assert(&x.lt(0));
    assert!(matches!(solver.check_sat(), AdvancedResult::Unsat { .. }));
}

#[test]
fn grouping_retains_each_formula_until_its_own_scope_ends() {
    let x = Int::new_const("x");
    let mut solver = Z3Solver::new(None);
    solver.assert_tracked(&x.eq(1), "line");
    solver.push();
    solver.assert_tracked(&x.eq(2), "line");
    let core = solver.get_minimal_unsat_core().unwrap();
    assert_eq!(core.assertions.len(), 1);
    assert!(core.assertions.contains(&Text::from("line")));
    solver.pop().unwrap();
    solver.assert(&x.eq(2));
    assert!(matches!(solver.check_sat(), AdvancedResult::Unsat { .. }));
}

#[test]
fn a_popped_soft_objective_cannot_influence_a_later_model() {
    let flag = Bool::new_const("flag");
    let mut solver = Z3Solver::new(None);
    solver.push();
    solver.enable_optimization();
    solver.assert_soft(&flag, 10);
    solver.pop().unwrap();
    solver.assert_soft(&flag.not(), 1);
    let AdvancedResult::SatOptimal {
        model: Some(model), ..
    } = solver.check_sat()
    else {
        panic!("the optimizer did not return a model");
    };
    assert_eq!(model.eval(&flag, true).unwrap().as_bool(), Some(false));
}

#[test]
fn exceeding_the_tracking_budget_refuses_the_incomplete_problem() {
    let mut solver = Z3Solver::new(None);
    let flag = Bool::new_const("flag");
    solver.push();
    for _ in 0..=10_000 {
        solver.assert_tracked(&flag, "group");
    }
    assert!(matches!(solver.check_sat(), AdvancedResult::Unknown { .. }));
    assert!(solver.get_minimal_unsat_core().is_err());
    solver.pop().unwrap();
    assert!(matches!(solver.check_sat(), AdvancedResult::Sat { .. }));
}
