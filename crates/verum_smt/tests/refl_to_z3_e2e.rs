//! End-to-end: a refinement-reflection registry installed on
//! `ProofSearchEngine` actually flows through to the Z3 solver
//! during proof discharge.
//!
//! The test injects a tiny reflected definition `add(a, b) = a + b`
//! and confirms two things:
//!
//! 1. The registry's SMT-LIB block parses cleanly through Z3
//!  via `Solver::load_smtlib2` (no syntax errors, no unknown
//!  sorts on the surface form).
//! 2. After installation, the reflected axiom is queryable from
//!  the engine's public accessor, demonstrating the registry
//!  survives engine setup and is available at proof time.
//!
//! The actual SMT round-trip — asserting the axiom into Z3,
//! then proving a goal that needs to unfold `add` — uses the
//! Z3 solver directly to keep this test independent of the
//! larger proof-search pipeline.

use verum_common::{List, Text};

use verum_smt::proof_search::ProofSearchEngine;
use verum_smt::refinement_reflection::{RefinementReflectionRegistry, ReflectedFunction};

fn add_def() -> ReflectedFunction {
    ReflectedFunction {
        name: Text::from("add"),
        parameters: List::from_iter([Text::from("a"), Text::from("b")]),
        requires_smtlib: List::new(),
        body_smtlib: Text::from("(+ a b)"),
        return_sort: Text::from("Int"),
        parameter_sorts: List::from_iter([Text::from("Int"), Text::from("Int")]),
        aux_decls: List::new(),
    }
}

#[test]
fn registry_smtlib_block_parses_through_z3_solver() {
    let mut reg = RefinementReflectionRegistry::new();
    reg.register(add_def()).unwrap();

    let block = reg.to_smtlib_block();
    let s = block.as_str();

    // Sanity: the rendered block contains both the declare-fun
    // and the universally-quantified equality axiom.
    assert!(s.contains("(declare-fun add (Int Int) Int)"));
    assert!(s.contains("(assert (forall ((a Int) (b Int)) (= (add a b) (+ a b))))"));

    // Prove the reflected equality itself, not an unrelated arithmetic fact.
    let solver = z3::Solver::new();
    solver.load_smtlib2(s).unwrap();
    solver
        .load_smtlib2("(assert (not (= (add 2 3) 5)))")
        .unwrap();
    assert_eq!(solver.check(), z3::SatResult::Unsat);
}

#[test]
fn rejected_smtlib_never_returns_a_solver_verdict() {
    use verum_smt::smtlib_check::{CheckError, check_smtlib_string};
    for input in [
        "(assert false) (assert missing_symbol) (check-sat)",
        "(assert (= true #b1)) (check-sat)",
        // With the pinned Z3, Bool can coerce to the numerals 0 and 1.
        // Disable coercion explicitly to exercise the Bool/Int sort error.
        "(set-option :int-real-coercions false) (assert (= true 1)) (check-sat)",
        "(assert true)\0(assert false) (check-sat)",
    ] {
        assert!(matches!(
            check_smtlib_string(input, "z3", 5),
            Err(CheckError::InvalidInput(message)) if !message.is_empty()
        ));
    }
}

#[test]
fn raw_z3_coercion_policy_is_isolated_per_query() {
    use verum_smt::smtlib_check::{CheckError, CheckVerdict, check_smtlib_string};

    let eq = "(assert (= true 1)) (check-sat)";
    let strict = format!("(set-option :int-real-coercions false) {eq}");
    assert_eq!(check_smtlib_string(eq, "z3", 5).unwrap(), CheckVerdict::Sat);
    assert!(matches!(
        check_smtlib_string(&strict, "z3", 5),
        Err(CheckError::InvalidInput(message)) if !message.is_empty()
    ));
    assert_eq!(check_smtlib_string(eq, "z3", 5).unwrap(), CheckVerdict::Sat);
    assert_eq!(
        check_smtlib_string("(assert (not (= true 1))) (check-sat)", "z3", 5).unwrap(),
        CheckVerdict::Unsat
    );
}

#[test]
fn engine_with_registry_survives_to_proof_time() {
    let mut reg = RefinementReflectionRegistry::new();
    reg.register(add_def()).unwrap();

    let mut engine = ProofSearchEngine::new();
    engine.set_reflection_registry(reg);

    // The registry is queryable post-install, demonstrating the
    // engine retains it for the proof-search lifetime.
    assert_eq!(engine.reflection_registry().len(), 1);
    let cert = engine.reflection_registry().lookup(&Text::from("add"));
    assert!(cert.is_some());
    assert_eq!(cert.unwrap().body_smtlib.as_str(), "(+ a b)");
}

#[test]
fn engine_renders_block_through_registry_accessor() {
    let mut reg = RefinementReflectionRegistry::new();
    reg.register(add_def()).unwrap();

    let mut engine = ProofSearchEngine::new();
    engine.set_reflection_registry(reg);

    let block = engine.reflection_registry().to_smtlib_block();
    let s = block.as_str();
    assert!(s.contains("(declare-fun add"));
    assert!(s.contains("(assert (forall"));
}

#[test]
fn empty_registry_renders_empty_block() {
    let engine = ProofSearchEngine::new();
    let block = engine.reflection_registry().to_smtlib_block();
    assert!(block.as_str().is_empty());
}
