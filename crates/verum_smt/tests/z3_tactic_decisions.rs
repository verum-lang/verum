//! Regression tests for decisions about negated verification conditions.
use verum_smt::goal_analysis::{GoalAnalyzer, SatResult, classify_subgoals};
use verum_smt::proof_extraction::ProofExtractor;
use verum_smt::tactics::{TacticCombinator, TacticKind};
use verum_smt::z3_backend::{AdvancedResult, Z3Solver};
use z3::{Goal, Tactic, ast::Bool};

fn branch(formula: Bool) -> Goal {
    let goal = Goal::new(false, false, false);
    goal.assert(&formula);
    goal
}

#[test]
fn empty_result_is_not_an_unsat_certificate_and_empty_goal_is_sat() {
    assert_eq!(classify_subgoals(&[]), None);
    let empty = Goal::new(false, false, false);
    assert_eq!(classify_subgoals(&[empty]), Some(SatResult::Sat));
    let mut analyzer = GoalAnalyzer::new();
    assert_eq!(
        analyzer.apply_simplify_tactic(&branch(Bool::from_bool(false).not())),
        Some(SatResult::Sat)
    );
    assert_eq!(
        analyzer.apply_simplify_tactic(&branch(Bool::from_bool(true).not())),
        Some(SatResult::Unsat)
    );
}

#[test]
fn only_a_complete_refutation_of_all_alternatives_proves_unsat() {
    let sat = || branch(Bool::from_bool(true));
    let unsat = || branch(Bool::from_bool(false));
    let open = || branch(Bool::new_const("x"));
    assert_eq!(classify_subgoals(&[unsat(), sat()]), Some(SatResult::Sat));
    assert_eq!(classify_subgoals(&[sat(), unsat()]), Some(SatResult::Sat));
    assert_eq!(classify_subgoals(&[open(), unsat()]), None);
    assert_eq!(classify_subgoals(&[open(), sat()]), Some(SatResult::Sat));
    assert_eq!(
        classify_subgoals(&[unsat(), unsat()]),
        Some(SatResult::Unsat)
    );
}

#[test]
fn unresolved_tactic_result_is_checked_by_the_original_solver() {
    let mut solver = Z3Solver::new(None);
    solver.set_tactic(Tactic::new("skip"));
    let x = Bool::new_const("x");
    solver.assert(&x);
    solver.push();
    solver.assert(&x.not());
    assert!(matches!(solver.check_sat(), AdvancedResult::Unsat { .. }));
    solver.pop().unwrap();
    assert!(matches!(solver.check_sat(), AdvancedResult::Sat { .. }));
    assert!(solver.pop().is_err());
}

#[test]
fn a_satisfied_negated_goal_never_yields_a_proof_term() {
    let extractor = ProofExtractor::new();
    let strategy = TacticCombinator::Single(TacticKind::Simplify);
    let goal = branch(Bool::from_bool(false).not());
    assert!(extractor.apply_tactic_strategy(&goal, &strategy).is_none());
}
