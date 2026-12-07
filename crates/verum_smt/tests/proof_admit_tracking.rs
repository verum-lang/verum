//! Pin: `ProofTactic::Admit` records incomplete proofs identically to
//! `ProofTactic::Sorry` (ARH-006), so admitted goals can never silently appear
//! complete.

use verum_ast::{BinOp, Expr, ExprKind, Ident, Literal, Span};
use verum_common::{Heap, List};
use verum_smt::proof_search::{ProofGoal, ProofSearchEngine, ProofTactic};

fn bool_expr(value: bool) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal::bool(value, Span::dummy())),
        Span::dummy(),
    )
}

fn unproven_goal() -> ProofGoal {
    let eq = Expr::new(
        ExprKind::Binary {
            op: BinOp::Eq,
            left: Heap::new(Expr::ident(Ident::new("x", Span::dummy()))),
            right: Heap::new(Expr::ident(Ident::new("y", Span::dummy()))),
        },
        Span::dummy(),
    );
    ProofGoal::with_hypotheses(eq, List::new())
}

#[test]
fn admit_tactic_records_incomplete_proof() {
    let mut engine = ProofSearchEngine::new();
    let goal = unproven_goal();

    assert!(!engine.has_incomplete_proofs());
    assert!(engine.incomplete_proofs().is_empty());

    let remaining = engine
        .execute_tactic(&ProofTactic::Admit, &goal)
        .expect("admit discharges goal in dev mode");
    assert!(remaining.is_empty());
    assert!(
        engine.has_incomplete_proofs(),
        "ProofTactic::Admit must mark the proof search engine as having incomplete proofs"
    );
    assert_eq!(engine.incomplete_proofs().len(), 1);
}

#[test]
fn sorry_tactic_records_incomplete_proof() {
    let mut engine = ProofSearchEngine::new();
    let goal = unproven_goal();

    let remaining = engine
        .execute_tactic(&ProofTactic::Sorry, &goal)
        .expect("sorry discharges goal in dev mode");
    assert!(remaining.is_empty());
    assert!(engine.has_incomplete_proofs());
    assert_eq!(engine.incomplete_proofs().len(), 1);
}

#[test]
fn genuine_proof_tactic_does_not_record_incomplete_proof() {
    let mut engine = ProofSearchEngine::new();
    let goal = ProofGoal::with_hypotheses(bool_expr(true), List::new());

    let remaining = engine
        .execute_tactic(&ProofTactic::Done, &goal)
        .expect("Done proves trivially true goal");
    assert!(remaining.is_empty());
    assert!(
        !engine.has_incomplete_proofs(),
        "genuine tactic completion must not record an incomplete proof"
    );
}
