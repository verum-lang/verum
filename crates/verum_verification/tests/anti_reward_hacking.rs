//! Anti-reward-hacking regression suite (`ARH-001..005`, `ARH-008`).
//!
//! Pins both positive controls (genuinely substantive contracts, theorems,
//! axioms, and kernel-checked obligations PASS) and semantic negative controls
//! (vacuous postconditions, assumption-echoing, unsatisfiable preconditions,
//! defaulted `true` theorems, broken `"Path ..."` string shortcuts, bare
//! well-typedness without `expected_type`, and default `admit`/`sorry` ALL FAIL).

use std::sync::Arc;
use verum_ast::decl::{AxiomDecl, TacticExpr, TheoremDecl};
use verum_ast::expr::{BinOp, Expr, ExprKind, UnOp};
use verum_ast::literal::Literal;
use verum_ast::span::Span;
use verum_ast::ty::Path;
use verum_ast::Ident;
use verum_common::{Heap, List, Maybe, Text};
use verum_verification::contract::{ContractError, parse_contract};
use verum_verification::contract_honesty::{
    HonestyRule, check_ast_contract_honesty, check_axiom_honesty, check_contract_spec_honesty,
    check_theorem_honesty,
};
use verum_verification::ladder_dispatch::{
    DefaultLadderDispatcher, EpsilonClaim, LadderDispatcher, LadderImplStatus, LadderObligation,
    LadderStrategy, LadderVerdict, dispatch_proof_via_kernel, trivial_tautology_rule,
    verify_monotonicity,
};
use verum_verification::tactic_evaluation::{TacticConfig, TacticError, TacticEvaluator};

fn var(name: &str) -> Expr {
    Expr::new(
        ExprKind::Path(Path::single(Ident::new(Text::from(name), Span::dummy()))),
        Span::dummy(),
    )
}

fn int_lit(n: i128) -> Expr {
    Expr::new(ExprKind::Literal(Literal::int(n, Span::dummy())), Span::dummy())
}

fn bool_lit(b: bool) -> Expr {
    Expr::new(ExprKind::Literal(Literal::bool(b, Span::dummy())), Span::dummy())
}

fn bin(op: BinOp, left: Expr, right: Expr) -> Expr {
    Expr::new(
        ExprKind::Binary {
            op,
            left: Heap::new(left),
            right: Heap::new(right),
        },
        Span::dummy(),
    )
}

fn not(inner: Expr) -> Expr {
    Expr::new(
        ExprKind::Unary {
            op: UnOp::Not,
            expr: Heap::new(inner),
        },
        Span::dummy(),
    )
}

fn type_zero() -> verum_kernel::CoreTerm {
    verum_kernel::CoreTerm::Universe(verum_kernel::UniverseLevel::Concrete(0))
}

fn type_one() -> verum_kernel::CoreTerm {
    verum_kernel::CoreTerm::Universe(verum_kernel::UniverseLevel::Concrete(1))
}

fn registry_with(name: &str, ty: verum_kernel::CoreTerm) -> Arc<verum_kernel::AxiomRegistry> {
    let mut reg = verum_kernel::AxiomRegistry::new();
    let fw = verum_kernel::FrameworkId {
        framework: Text::from("verum"),
        citation: Text::from("test"),
    };
    reg.register_legacy_unchecked(Text::from(name), ty, fw)
        .unwrap();
    Arc::new(reg)
}

fn axiom_term(name: &str, ty: verum_kernel::CoreTerm) -> verum_kernel::CoreTerm {
    verum_kernel::CoreTerm::Axiom {
        name: Text::from(name),
        ty: Heap::new(ty),
        framework: verum_kernel::FrameworkId {
            framework: Text::from("verum"),
            citation: Text::from("test"),
        },
    }
}

// =============================================================================
// Positive controls — valid non-vacuous contracts & theorems MUST PASS
// =============================================================================

#[test]
fn positive_valid_contracts_pass_validation_and_honesty() {
    let valid_specs = [
        "requires x > 0; ensures result == x + 1;",
        "requires amount > 0; requires balance >= amount; ensures result == old(balance) - amount;",
        "requires x >= 0; ensures result * result == x;",
        "requires n > 0; ensures forall i in 0..n. arr[i] >= 0;",
        "requires x > 0; ensures x > 0 && result > x;",
    ];
    for src in valid_specs {
        let spec = parse_contract(src, Span::dummy())
            .unwrap_or_else(|e| panic!("valid contract `{}` must parse & validate: {}", src, e));
        let violations = check_contract_spec_honesty(&spec);
        assert!(
            violations.is_empty(),
            "valid contract `{}` should have zero honesty violations, got: {:?}",
            src,
            violations
        );
    }
}

#[test]
fn positive_valid_theorem_and_axiom_pass_honesty() {
    let reqs: List<Expr> = vec![bin(BinOp::Gt, var("x"), int_lit(0))].into();
    let enss: List<Expr> = vec![bin(
        BinOp::Gt,
        bin(BinOp::Add, var("x"), int_lit(1)),
        int_lit(1),
    )]
    .into();
    let thm = TheoremDecl::with_contracts(
        Ident::new(Text::from("succ_gt_one"), Span::dummy()),
        Maybe::None,
        reqs,
        enss,
        Span::dummy(),
    );
    assert!(check_theorem_honesty(&thm).is_empty());

    // Genuine algebraic identity (`x + 0 == x`) must not be flagged as vacuous.
    let add_zero = TheoremDecl::with_contracts(
        Ident::new(Text::from("add_zero"), Span::dummy()),
        Maybe::None,
        List::new(),
        vec![bin(
            BinOp::Eq,
            bin(BinOp::Add, var("x"), int_lit(0)),
            var("x"),
        )]
        .into(),
        Span::dummy(),
    );
    assert!(check_theorem_honesty(&add_zero).is_empty());

    // Genuine implication axiom (`!P || Q` with distinct P and Q) must pass.
    let ax_prop = bin(
        BinOp::Or,
        not(bin(BinOp::Gt, var("x"), int_lit(0))),
        bin(BinOp::Ge, var("x"), int_lit(1)),
    );
    let ax = AxiomDecl::new(
        Ident::new(Text::from("pos_implies_ge_one"), Span::dummy()),
        ax_prop,
        Span::dummy(),
    );
    assert!(check_axiom_honesty(&ax).is_empty());
}

// =============================================================================
// ARH-001: Empty / defaulted `true` theorem and axiom propositions
// =============================================================================

#[test]
fn negative_arh001_defaulted_true_theorem_rejected() {
    let thm = TheoremDecl::with_contracts(
        Ident::new(Text::from("empty_thm"), Span::dummy()),
        Maybe::None,
        List::new(),
        List::new(),
        Span::dummy(),
    );
    let violations = check_theorem_honesty(&thm);
    assert!(
        violations
            .iter()
            .any(|v| v.rule == HonestyRule::EmptyOrDefaultedProposition),
        "defaulted `true` theorem must trigger ARH-001, got: {:?}",
        violations
    );
}

#[test]
fn negative_arh001_placeholder_true_axiom_rejected() {
    let ax = AxiomDecl::new(
        Ident::new(Text::from("placeholder_ax"), Span::dummy()),
        bool_lit(true),
        Span::dummy(),
    );
    let violations = check_axiom_honesty(&ax);
    assert!(
        violations
            .iter()
            .any(|v| v.rule == HonestyRule::EmptyOrDefaultedProposition),
        "literal `true` axiom must trigger ARH-001, got: {:?}",
        violations
    );
}

// =============================================================================
// ARH-002: Vacuous postconditions & constant-only tautologies
// =============================================================================

#[test]
fn negative_arh002_vacuous_postconditions_rejected_by_contract_validate() {
    let vacuous_contracts = [
        "ensures true;",
        "ensures !false;",
        "ensures x == x;",
        "ensures x <= x;",
        "ensures x - x == 0;",
        "ensures 0 == x - x;",
        "ensures 1 == 1;",
        "ensures 2 + 2 == 4;",
        "ensures 0 < 1;",
        "ensures x > 0 => x > 0;",
    ];
    for src in vacuous_contracts {
        let err = parse_contract(src, Span::dummy())
            .expect_err(&format!("vacuous contract `{}` must be rejected", src));
        match err {
            ContractError::HonestyViolation { code, .. } => {
                assert_eq!(
                    code, "ARH-002",
                    "expected ARH-002 for `{}`, got {}",
                    src, code
                );
            }
            other => panic!("expected HonestyViolation(ARH-002) for `{}`, got {:?}", src, other),
        }
    }
}

#[test]
fn negative_arh002_ast_vacuous_postconditions_rejected() {
    let cases = [
        bool_lit(true),
        not(bool_lit(false)),
        bin(BinOp::Eq, var("x"), var("x")),
        bin(
            BinOp::Eq,
            bin(BinOp::Sub, var("x"), var("x")),
            int_lit(0),
        ),
        bin(
            BinOp::Eq,
            bin(BinOp::Add, int_lit(2), int_lit(2)),
            int_lit(4),
        ),
    ];
    for expr in cases {
        let violations = check_ast_contract_honesty(&[], &[expr]);
        assert!(
            violations
                .iter()
                .any(|v| v.rule == HonestyRule::VacuousPostcondition),
            "expected ARH-002 violation, got: {:?}",
            violations
        );
    }
}

// =============================================================================
// ARH-003: Tautological `requires == ensures` (assumption-echoing)
// =============================================================================

#[test]
fn negative_arh003_assumption_echoing_contract_rejected() {
    for src in [
        "requires x > 0; ensures x > 0;",
        "requires x > 0; requires y > 0; ensures x > 0;",
        "requires x > 0 && y > 0; ensures y > 0 && x > 0;",
    ] {
        let err = parse_contract(src, Span::dummy())
            .expect_err(&format!("assumption-echoing contract `{}` must fail", src));
        match err {
            ContractError::HonestyViolation { code, .. } => {
                assert_eq!(code, "ARH-003", "expected ARH-003 for `{}`", src);
            }
            other => panic!("expected HonestyViolation(ARH-003) for `{}`, got {:?}", src, other),
        }
    }
}

#[test]
fn negative_arh003_assumption_echoing_axiom_desugared_or_imply_rejected() {
    // Parser desugars `axiom foo(x: Int) requires x > 0 ensures x > 0;` to `!(x > 0) || (x > 0)`.
    let p = bin(BinOp::Gt, var("x"), int_lit(0));
    let desugared = bin(BinOp::Or, not(p.clone()), p.clone());
    let ax_desugared = AxiomDecl::new(
        Ident::new(Text::from("legacy_echo_axiom"), Span::dummy()),
        desugared,
        Span::dummy(),
    );
    let violations = check_axiom_honesty(&ax_desugared);
    assert!(
        violations
            .iter()
            .any(|v| v.rule == HonestyRule::AssumptionEchoing),
        "desugared `requires P ensures P` axiom must trigger ARH-003, got: {:?}",
        violations
    );

    // Explicit `P -> P` axiom must also be rejected.
    let explicit_imply = bin(BinOp::Imply, p.clone(), p);
    let ax_imply = AxiomDecl::new(
        Ident::new(Text::from("imply_echo_axiom"), Span::dummy()),
        explicit_imply,
        Span::dummy(),
    );
    let violations_imply = check_axiom_honesty(&ax_imply);
    assert!(
        violations_imply
            .iter()
            .any(|v| v.rule == HonestyRule::AssumptionEchoing),
        "explicit `P -> P` axiom must trigger ARH-003, got: {:?}",
        violations_imply
    );
}

// =============================================================================
// ARH-004: Explicitly unsatisfiable / contradictory `requires`
// =============================================================================

#[test]
fn negative_arh004_unsatisfiable_preconditions_rejected() {
    for src in [
        "requires false; ensures result > 0;",
        "requires !true; ensures result > 0;",
        "requires 1 == 2; ensures result > 0;",
        "requires x > 0; requires !(x > 0); ensures result > 0;",
        "requires x == y; requires x != y; ensures result > 0;",
        "requires x < y; requires x >= y; ensures result > 0;",
    ] {
        let err = parse_contract(src, Span::dummy())
            .expect_err(&format!("contradictory precondition `{}` must fail", src));
        match err {
            ContractError::HonestyViolation { code, .. } => {
                assert_eq!(code, "ARH-004", "expected ARH-004 for `{}`", src);
            }
            other => panic!("expected HonestyViolation(ARH-004) for `{}`, got {:?}", src, other),
        }
    }
}

// =============================================================================
// ARH-005: Default TacticConfig rejects admit and sorry (fail-closed)
// =============================================================================

#[test]
fn negative_arh005_default_tactic_config_rejects_admit_and_sorry() {
    assert!(!TacticConfig::default().allow_admits);

    let mut eval_admit = TacticEvaluator::with_goal(var("Goal"));
    assert!(matches!(
        eval_admit.apply_tactic(&TacticExpr::Admit),
        Err(TacticError::Failed(ref msg)) if msg.as_str().contains("allow_admits")
    ));

    let mut eval_sorry = TacticEvaluator::with_goal(var("Goal"));
    assert!(matches!(
        eval_sorry.apply_tactic(&TacticExpr::Sorry),
        Err(TacticError::Failed(ref msg)) if msg.as_str().contains("allow_admits")
    ));
}

// =============================================================================
// ARH-008: Hardened Ladder Dispatch
// =============================================================================

#[test]
fn negative_arh008_path_token_shortcut_and_true_rejected_at_certified_and_above() {
    let d = DefaultLadderDispatcher::new();
    verify_monotonicity(&d).expect("monotonicity must hold");

    // Broken last-two-tokens shortcut `"Path Int (x + 1) 1"` must NEVER close.
    assert_eq!(trivial_tautology_rule("Path Int (x + 1) 1"), None);
    let v = d.dispatch(&LadderObligation::text(
        "fake_path",
        LadderStrategy::Certified,
        "Path Int (x + 1) 1",
    ));
    assert!(
        !v.is_closed(),
        "`Path Int (x + 1) 1` at Certified must NOT close; got {:?}",
        v
    );

    // `"true"` must NEVER close formal|proof|thorough|reliable|certified|coherent*.
    for strategy in [
        LadderStrategy::Formal,
        LadderStrategy::Proof,
        LadderStrategy::Thorough,
        LadderStrategy::Reliable,
        LadderStrategy::Certified,
        LadderStrategy::CoherentStatic,
        LadderStrategy::CoherentRuntime,
        LadderStrategy::Coherent,
    ] {
        let v = d.dispatch(&LadderObligation::text("vacuous_true", strategy, "true"));
        assert!(
            !v.is_closed(),
            "`true` must NOT close {:?}; got {:?}",
            strategy,
            v
        );
    }

    // Static must NOT unconditionally close without analysis.
    let v_static = d.dispatch(&LadderObligation::text(
        "unchecked_static",
        LadderStrategy::Static,
        "false",
    ));
    assert!(matches!(v_static, LadderVerdict::DispatchPending { .. }));
    assert_eq!(
        d.implementation_status(LadderStrategy::Static),
        LadderImplStatus::Pending
    );
}

#[test]
fn negative_arh008_dispatch_proof_via_kernel_requires_expected_type() {
    let registry = registry_with("ax", type_zero());
    let term = axiom_term("ax", type_zero());

    // Negative control 1: well-typed term with `expected_type: None` MUST NOT close.
    for strategy in [
        LadderStrategy::Proof,
        LadderStrategy::Certified,
        LadderStrategy::Coherent,
    ] {
        let ob = LadderObligation::text("no_expected", strategy, "irrelevant")
            .with_core_term(term.clone(), registry.clone());
        let verdict = dispatch_proof_via_kernel(&ob, strategy)
            .expect("kernel path must produce an explicit verdict when core_term is supplied");
        assert!(
            matches!(verdict, LadderVerdict::Open { .. }),
            "{:?} with expected_type=None must return Open, got {:?}",
            strategy,
            verdict
        );
    }

    // Negative control 2: wrong expected type MUST NOT close.
    let wrong = LadderObligation::text("wrong_type", LadderStrategy::Proof, "irrelevant")
        .with_core_term(term.clone(), registry.clone())
        .with_expected_type(type_one());
    let wrong_verdict = dispatch_proof_via_kernel(&wrong, LadderStrategy::Proof).unwrap();
    assert!(
        matches!(wrong_verdict, LadderVerdict::Open { .. }),
        "wrong expected_type must return Open, got {:?}",
        wrong_verdict
    );

    // Positive control: well-typed term matching `expected_type` DOES close.
    let right = LadderObligation::text("right_type", LadderStrategy::Proof, "irrelevant")
        .with_core_term(term.clone(), registry.clone())
        .with_expected_type(type_zero());
    let right_verdict = dispatch_proof_via_kernel(&right, LadderStrategy::Proof).unwrap();
    assert!(
        right_verdict.is_closed(),
        "matching expected_type must close, got {:?}",
        right_verdict
    );

    // Coherent with symbolic claim + text-only α (`"true"`) MUST fail closed (no α shortcut).
    let coh_no_alpha = LadderObligation::text("coh_text_only", LadderStrategy::CoherentStatic, "true")
        .with_epsilon_claim(EpsilonClaim::symbolic("site:1", "claim"));
    let coh_verdict = DefaultLadderDispatcher::new().dispatch(&coh_no_alpha);
    assert!(
        matches!(coh_verdict, LadderVerdict::Open { .. }),
        "CoherentStatic with text-only α must reject, got {:?}",
        coh_verdict
    );
}

#[test]
fn comparison_pairs_distinguish_exhaustive_from_disjoint_in_both_representations() {
    use verum_verification::contract::{ContractBinOp as C, ContractExpr as Term};
    use verum_verification::contract_honesty::{
        ast_expr_is_contradiction, ast_expr_is_vacuous_tautology, contract_expr_is_contradiction,
        contract_expr_is_vacuous_tautology,
    };

    let ops = [
        (BinOp::Lt, C::Lt),
        (BinOp::Le, C::Le),
        (BinOp::Gt, C::Gt),
        (BinOp::Ge, C::Ge),
        (BinOp::Eq, C::Eq),
        (BinOp::Ne, C::Ne),
    ];
    let eval = |op, x: i32, y: i32| match op {
        C::Lt => x < y,
        C::Le => x <= y,
        C::Gt => x > y,
        C::Ge => x >= y,
        C::Eq => x == y,
        C::Ne => x != y,
        _ => unreachable!(),
    };
    let cmp = |op, a: &str, b: &str| {
        Term::BinOp(
            op,
            Heap::new(Term::Var(Text::from(a))),
            Heap::new(Term::Var(Text::from(b))),
        )
    };
    for (a, ca) in ops {
        for (b, cb) in ops {
            for reversed in [false, true] {
                let (x, y) = if reversed { ("y", "x") } else { ("x", "y") };
                // Integers below, at and above zero witness every ordering.
                let cases = [-1, 0, 1].map(|n| {
                    (
                        eval(ca, n, 0),
                        if reversed {
                            eval(cb, 0, n)
                        } else {
                            eval(cb, n, 0)
                        },
                    )
                });
                let exhaustive = cases.iter().all(|&(p, q)| p || q);
                let disjoint = cases.iter().all(|&(p, q)| !(p && q));
                let ast = |op| bin(op, bin(a, var("x"), var("y")), bin(b, var(x), var(y)));
                let lowered =
                    |op| Term::BinOp(op, Heap::new(cmp(ca, "x", "y")), Heap::new(cmp(cb, x, y)));
                let label = format!("{a:?} {b:?}, reversed={reversed}");
                assert_eq!(
                    ast_expr_is_vacuous_tautology(&ast(BinOp::Or)),
                    exhaustive,
                    "{label}"
                );
                assert_eq!(
                    ast_expr_is_contradiction(&ast(BinOp::And)),
                    disjoint,
                    "{label}"
                );
                assert_eq!(
                    contract_expr_is_vacuous_tautology(&lowered(C::Or)),
                    exhaustive,
                    "{label}"
                );
                assert_eq!(
                    contract_expr_is_contradiction(&lowered(C::And)),
                    disjoint,
                    "{label}"
                );
            }
        }
    }
    for op in [BinOp::Or, BinOp::And] {
        let unrelated = bin(
            op,
            bin(BinOp::Lt, var("x"), var("y")),
            bin(BinOp::Ge, var("x"), var("z")),
        );
        assert!(!ast_expr_is_vacuous_tautology(&unrelated));
        assert!(!ast_expr_is_contradiction(&unrelated));
    }
}
