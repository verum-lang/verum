//! Phase 2 Wave 2 verification hardening regression suite.
//!
//! Pins both positive controls and semantic negative controls across:
//! 1. Protocol axiom obligations (`T0989`) — parsed via `verum_fast_parser` and
//!    checked both directly (`verify_module_protocol_axioms`) and end-to-end
//!    through `SmtVerificationPass`.
//! 2. `TacticEvaluator` soundness fixes (`apply_exact`, `apply_let`, `TryElse`).
//! 3. Contract & proof-body honesty (`ARH-001..005a..d`).
//! 4. Statement-bound `verum_proof` (`verum-native/1`) dual-kernel bridge
//!    (substitution + NbE consensus).

use std::collections::BTreeMap;

use verum_ast::decl::{
    AxiomDecl, CalculationChain, CalculationStep, CalcRelation, ProofBody, ProofCase, ProofMethod,
    ProofStep, ProofStepKind, ProofStructure, TacticExpr, TheoremDecl,
};
use verum_ast::expr::{BinOp, Block, ConditionKind, Expr, ExprKind, IfCondition, UnOp};
use verum_ast::literal::Literal;
use verum_ast::pattern::Pattern;
use verum_ast::span::Span;
use verum_ast::ty::Path;
use verum_ast::Ident;
use verum_common::{FileId, Heap, List, Maybe, Text};
use verum_fast_parser::FastParser;
use verum_kernel::proof_checker::{Certificate, Term};
use verum_verification::contract::{ContractError, parse_contract};
use verum_verification::contract_honesty::{
    HonestyRule, ProofBodyHonestyRule, check_ast_contract_honesty, check_axiom_honesty,
    check_proof_body_honesty, check_theorem_proof_honesty,
};
use verum_verification::context::VerificationContext;
use verum_verification::kernel_recheck::{KernelRecheck, NativeCertificateError};
use verum_verification::ladder_dispatch::{
    DefaultLadderDispatcher, EpsilonClaim, LadderDispatcher, LadderObligation, LadderStrategy,
    LadderVerdict,
};
use verum_verification::passes::{SmtVerificationPass, VerificationPass};
use verum_verification::protocol_axioms::{ProtocolAxiomStatus, verify_module_protocol_axioms};
use verum_verification::tactic_evaluation::{Hypothesis, TacticEvaluator};

fn parse_module(src: &str) -> verum_ast::Module {
    FastParser::new()
        .parse_module_str(src, FileId::new(0))
        .unwrap_or_else(|errs| panic!("failed to parse Verum fixture:\n{}\nerrors: {:?}", src, errs))
}

fn var(name: &str) -> Expr {
    Expr::path(Path::single(Ident::new(Text::from(name), Span::dummy())))
}

fn int_lit(n: i128) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal::int(n, Span::dummy())),
        Span::dummy(),
    )
}

fn bool_lit(b: bool) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal::bool(b, Span::dummy())),
        Span::dummy(),
    )
}

fn text_lit(s: &str) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal::string(Text::from(s), Span::dummy())),
        Span::dummy(),
    )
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

// =============================================================================
// 1. Protocol Axiom Obligations (T0989) — Positive & Negative Control Pairs
// =============================================================================

#[test]
fn t0989_negative_protocol_axiom_ensures_false_is_refuted_by_smt_pass() {
    let src = r#"
        type Mergeable is protocol {
            fn merge(&self, other: Int) -> Int;
            axiom merge_is_associative(a: Int, b: Int) -> Bool
                ensures false;
        };

        type Sum is { total: Int };

        implement Mergeable for Sum {
            fn merge(&self, other: Int) -> Int { self.total + other }
        }
    "#;
    let module = parse_module(src);

    // Direct protocol-axiom verifier MUST refute `ensures false`.
    let report = verify_module_protocol_axioms(&module, 5000, false);
    assert_eq!(report.outcomes.len(), 1);
    assert!(!report.is_fully_verified());
    assert!(
        matches!(report.outcomes[0].status, ProtocolAxiomStatus::Refuted { .. }),
        "protocol axiom `ensures false` MUST be refuted, got: {:?}",
        report.outcomes[0].status
    );

    // End-to-end SmtVerificationPass MUST fail closed (`result.success == false`).
    let mut pass = SmtVerificationPass::new().with_timeout(5000);
    let mut ctx = VerificationContext::new();
    let res = pass.run(&module, &mut ctx).expect("SMT pass must run cleanly");
    assert!(
        !res.success,
        "SmtVerificationPass MUST fail when a protocol axiom `ensures false` is violated"
    );
    assert_eq!(pass.stats().failed, 1);
    assert_eq!(pass.protocol_axiom_outcomes().len(), 1);
}

#[test]
fn t0989_monoid_pair_conforming_passes_and_violating_fails() {
    let conforming_src = r#"
        type Monoid is protocol {
            fn empty() -> Self;
            fn combine(a: Self, b: Self) -> Self;
            axiom left_identity(a: Self) ensures combine(empty(), a) == a;
        };

        type Sum is { v: Int };

        implement Monoid for Sum {
            fn empty() -> Sum { Sum { v: 0 } }
            fn combine(a: Sum, b: Sum) -> Sum { Sum { v: a.v + b.v } }
            proof left_identity by auto;
        }
    "#;
    let conforming_mod = parse_module(conforming_src);
    let ok_report = verify_module_protocol_axioms(&conforming_mod, 5000, false);
    assert_eq!(ok_report.outcomes.len(), 1);
    assert!(
        ok_report.is_fully_verified(),
        "conforming Monoid impl (`empty = 0`) MUST pass, got: {:?}",
        ok_report.outcomes
    );

    let mut pass_ok = SmtVerificationPass::new().with_timeout(5000);
    let mut ctx_ok = VerificationContext::new();
    let res_ok = pass_ok.run(&conforming_mod, &mut ctx_ok).unwrap();
    assert!(res_ok.success, "conforming Monoid must succeed in SmtVerificationPass");
    assert_eq!(res_ok.functions_verified, 0, "an axiom is not a method");
    assert_eq!(pass_ok.skipped_functions().len(), 2);
    assert_eq!(pass_ok.stats().proven, 1);
    assert_eq!(pass_ok.stats().failed, 0);

    // Semantic negative control: `empty = 1` violates `combine(empty(), a) == a`.
    let violating_src = r#"
        type Monoid is protocol {
            fn empty() -> Self;
            fn combine(a: Self, b: Self) -> Self;
            axiom left_identity(a: Self) ensures combine(empty(), a) == a;
        };

        type Sum is { v: Int };

        implement Monoid for Sum {
            fn empty() -> Sum { Sum { v: 1 } }
            fn combine(a: Sum, b: Sum) -> Sum { Sum { v: a.v + b.v } }
            proof left_identity by auto;
        }
    "#;
    let violating_mod = parse_module(violating_src);
    let bad_report = verify_module_protocol_axioms(&violating_mod, 5000, false);
    assert_eq!(bad_report.outcomes.len(), 1);
    assert!(
        matches!(bad_report.outcomes[0].status, ProtocolAxiomStatus::Refuted { .. }),
        "violating Monoid impl (`empty = 1`) MUST be refuted, got: {:?}",
        bad_report.outcomes[0].status
    );

    let mut pass_bad = SmtVerificationPass::new().with_timeout(5000);
    let mut ctx_bad = VerificationContext::new();
    let res_bad = pass_bad.run(&violating_mod, &mut ctx_bad).unwrap();
    assert!(!res_bad.success, "violating Monoid must fail in SmtVerificationPass");
    assert_eq!(res_bad.functions_verified, 0);
    assert_eq!(pass_bad.skipped_functions().len(), 2);
    assert_eq!(pass_bad.stats().failed, 1);
}

#[test]
fn t0989_group_associativity_pair_add_passes_and_sub_fails() {
    let add_src = r#"
        type Semigroup is protocol {
            fn mul(a: Int, b: Int) -> Int;
            axiom assoc(a: Int, b: Int, c: Int)
                ensures Self.mul(Self.mul(a, b), c) == Self.mul(a, Self.mul(b, c));
        };

        type AddInt is { dummy: Int };

        implement Semigroup for AddInt {
            fn mul(a: Int, b: Int) -> Int { a + b }
            proof assoc by ring;
        }
    "#;
    let add_report = verify_module_protocol_axioms(&parse_module(add_src), 5000, false);
    assert!(
        add_report.is_fully_verified(),
        "addition is associative and MUST discharge: {:?}",
        add_report.outcomes
    );

    let sub_src = r#"
        type Semigroup is protocol {
            fn mul(a: Int, b: Int) -> Int;
            axiom assoc(a: Int, b: Int, c: Int)
                ensures Self.mul(Self.mul(a, b), c) == Self.mul(a, Self.mul(b, c));
        };

        type SubInt is { dummy: Int };

        implement Semigroup for SubInt {
            fn mul(a: Int, b: Int) -> Int { a - b }
            proof assoc by ring;
        }
    "#;
    let sub_report = verify_module_protocol_axioms(&parse_module(sub_src), 5000, false);
    assert!(
        !sub_report.is_fully_verified(),
        "subtraction is NOT associative and MUST be refuted: {:?}",
        sub_report.outcomes
    );
    assert!(matches!(
        sub_report.outcomes[0].status,
        ProtocolAxiomStatus::Refuted { .. }
    ));
}

#[test]
fn t0989_negative_unknown_proof_clause_and_admit_are_rejected() {
    let unknown_src = r#"
        type Monoid is protocol {
            fn empty() -> Self;
            fn combine(a: Self, b: Self) -> Self;
            axiom left_identity(a: Self) ensures combine(empty(), a) == a;
        };

        type Sum is { v: Int };

        implement Monoid for Sum {
            fn empty() -> Sum { Sum { v: 0 } }
            fn combine(a: Sum, b: Sum) -> Sum { Sum { v: a.v + b.v } }
            proof no_such_axiom_at_all by auto;
        }
    "#;
    let report = verify_module_protocol_axioms(&parse_module(unknown_src), 5000, false);
    assert!(!report.is_fully_verified());
    assert!(
        report
            .outcomes
            .iter()
            .any(|o| o.axiom_name.as_str() == "no_such_axiom_at_all"
                && o.status == ProtocolAxiomStatus::UnknownProofClause),
        "unknown `proof` clause MUST be flagged, got: {:?}",
        report.outcomes
    );

    // Semantic negative control: `proof left_identity by admit;` rejected when allow_admits=false.
    let admit_src = r#"
        type BadLaw is protocol {
            axiom impossible() ensures false;
        };

        type Dummy is { x: Int };

        implement BadLaw for Dummy {
            proof impossible by admit;
        }
    "#;
    let admit_report = verify_module_protocol_axioms(&parse_module(admit_src), 5000, false);
    assert!(!admit_report.is_fully_verified());
    assert!(
        matches!(
            admit_report.outcomes[0].status,
            ProtocolAxiomStatus::DisallowedAdmit { .. }
        ),
        "`proof impossible by admit;` must be rejected under fail-closed default, got: {:?}",
        admit_report.outcomes[0].status
    );
}

// =============================================================================
// 2. TacticEvaluator Soundness (`apply_exact`, `apply_let`, `TryElse`)
// =============================================================================

#[test]
fn tactic_exact_rejects_false_and_unproven_verbatim_goals() {
    // Negative control 1: `exact false` MUST NOT prove `false`.
    let mut ev_false = TacticEvaluator::with_goal(bool_lit(false));
    assert!(
        ev_false
            .apply_tactic(&TacticExpr::Exact(Heap::new(bool_lit(false))))
            .is_err(),
        "`exact false` must never close goal `false`"
    );

    // Negative control 2: `exact (0 == 1)` MUST NOT prove `0 == 1`.
    let zero_eq_one = bin(BinOp::Eq, int_lit(0), int_lit(1));
    let mut ev_neq = TacticEvaluator::with_goal(zero_eq_one.clone());
    assert!(
        ev_neq
            .apply_tactic(&TacticExpr::Exact(Heap::new(zero_eq_one)))
            .is_err(),
        "`exact (0 == 1)` must never close goal `0 == 1`"
    );

    // Negative control 3: `exact (x > 0)` without hypothesis MUST NOT close `x > 0`.
    let x_gt_0 = bin(BinOp::Gt, var("x"), int_lit(0));
    let mut ev_unhyp = TacticEvaluator::with_goal(x_gt_0.clone());
    assert!(
        ev_unhyp
            .apply_tactic(&TacticExpr::Exact(Heap::new(x_gt_0.clone())))
            .is_err(),
        "`exact (x > 0)` without matching hypothesis must be rejected"
    );

    // Positive control 1: `exact (x > 0)` WITH hypothesis `h: x > 0` DOES close.
    let mut ev_hyp = TacticEvaluator::with_goal(x_gt_0.clone());
    ev_hyp
        .state_mut()
        .current_goal_mut()
        .unwrap()
        .add_hypothesis(Hypothesis::new(Text::from("h"), x_gt_0.clone()));
    assert!(
        ev_hyp
            .apply_tactic(&TacticExpr::Exact(Heap::new(x_gt_0)))
            .is_ok()
    );

    // Positive control 2: `exact true` on `true` and `exact (5 == 5)` on `5 == 5` close.
    let mut ev_true = TacticEvaluator::with_goal(bool_lit(true));
    assert!(
        ev_true
            .apply_tactic(&TacticExpr::Exact(Heap::new(bool_lit(true))))
            .is_ok()
    );
    let five_eq_five = bin(BinOp::Eq, int_lit(5), int_lit(5));
    let mut ev_refl = TacticEvaluator::with_goal(five_eq_five.clone());
    assert!(
        ev_refl
            .apply_tactic(&TacticExpr::Exact(Heap::new(five_eq_five)))
            .is_ok()
    );
}

#[test]
fn tactic_let_cannot_inject_false_or_constrain_goal_vars() {
    // Negative control 1: `let h = false; assumption` MUST NOT prove `false`.
    let mut ev = TacticEvaluator::with_goal(bool_lit(false));
    ev.apply_tactic(&TacticExpr::Let {
        name: Ident::new(Text::from("h"), Span::dummy()),
        ty: Maybe::None,
        value: Heap::new(bool_lit(false)),
    })
    .expect("fresh local definition `let h = false` introduces `h == false`");
    assert!(
        ev.apply_tactic(&TacticExpr::Assumption).is_err(),
        "`let h = false; assumption` must NOT prove `false`"
    );
    assert!(
        ev.apply_tactic(&TacticExpr::Auto {
            with_hints: List::new(),
        })
        .is_err(),
        "`let h = false; auto` must NOT prove `false`"
    );

    // Negative control 2: self-referential `let k = k + 1` MUST be rejected.
    let mut ev_self = TacticEvaluator::with_goal(bin(BinOp::Eq, int_lit(0), int_lit(1)));
    assert!(
        ev_self
            .apply_tactic(&TacticExpr::Let {
                name: Ident::new(Text::from("k"), Span::dummy()),
                ty: Maybe::None,
                value: Heap::new(bin(BinOp::Add, var("k"), int_lit(1))),
            })
            .is_err(),
        "self-referential `let k = k + 1` must be rejected"
    );

    // Negative control 3: constraining goal variable `x` via `let x = 5` MUST be rejected.
    let mut ev_shadow = TacticEvaluator::with_goal(bin(BinOp::Gt, var("x"), int_lit(0)));
    assert!(
        ev_shadow
            .apply_tactic(&TacticExpr::Let {
                name: Ident::new(Text::from("x"), Span::dummy()),
                ty: Maybe::None,
                value: Heap::new(int_lit(5)),
            })
            .is_err(),
        "`let x = 5` must NOT constrain existing goal variable `x`"
    );

    // Positive control: fresh `let c = 2 + 2` records `c == 2 + 2` cleanly.
    let mut ev_ok = TacticEvaluator::with_goal(bin(BinOp::Eq, var("x"), var("x")));
    assert!(
        ev_ok
            .apply_tactic(&TacticExpr::Let {
                name: Ident::new(Text::from("c"), Span::dummy()),
                ty: Maybe::None,
                value: Heap::new(bin(BinOp::Add, int_lit(2), int_lit(2))),
            })
            .is_ok()
    );
    assert!(ev_ok.apply_tactic(&TacticExpr::Reflexivity).is_ok());
}

#[test]
fn tactic_try_else_runs_fallback_and_propagates_fallback_failure() {
    // Positive control: body fails -> fallback (`refl`) runs and closes `5 == 5`.
    let mut ev = TacticEvaluator::with_goal(bin(BinOp::Eq, int_lit(5), int_lit(5)));
    let try_else = TacticExpr::TryElse {
        body: Heap::new(TacticExpr::Fail {
            message: Heap::new(text_lit("boom")),
        }),
        fallback: Heap::new(TacticExpr::Reflexivity),
    };
    assert!(
        ev.apply_tactic(&try_else).is_ok(),
        "TryElse must run fallback when body fails"
    );
    assert!(ev.state().is_complete(), "fallback `refl` must close goal");

    // Negative control: both body and fallback fail -> TryElse MUST return Err.
    let mut ev_fail = TacticEvaluator::with_goal(bin(BinOp::Eq, int_lit(0), int_lit(1)));
    let both_fail = TacticExpr::TryElse {
        body: Heap::new(TacticExpr::Reflexivity),
        fallback: Heap::new(TacticExpr::Fail {
            message: Heap::new(text_lit("fallback failed")),
        }),
    };
    assert!(
        ev_fail.apply_tactic(&both_fail).is_err(),
        "TryElse must return Err when both body and fallback fail"
    );
}

// =============================================================================
// 3. Contract & Proof-Body Honesty (ARH-001..005a..d)
// =============================================================================

#[test]
fn contract_honesty_catches_reversed_or_implication_disjunction_weakening_and_const_if() {
    // Negative control 1: reversed `E || !R` assumption-echoing axiom.
    let x_gt_0 = bin(BinOp::Gt, var("x"), int_lit(0));
    let y_gt_0 = bin(BinOp::Gt, var("y"), int_lit(0));
    let rev_echo = bin(BinOp::Or, x_gt_0.clone(), not(bin(BinOp::And, x_gt_0.clone(), y_gt_0.clone())));
    let ax = AxiomDecl::new(
        Ident::new(Text::from("rev_echo"), Span::dummy()),
        rev_echo,
        Span::dummy(),
    );
    assert!(
        check_axiom_honesty(&ax)
            .iter()
            .any(|v| v.rule == HonestyRule::AssumptionEchoing),
        "reversed `E || !R` assumption-echoing axiom must fire ARH-003"
    );

    // Negative control 2: disjunction weakening `requires x > 0; ensures x > 0 || result == 999;`.
    let ast_weak = check_ast_contract_honesty(
        &[x_gt_0.clone()],
        &[bin(
            BinOp::Or,
            x_gt_0.clone(),
            bin(BinOp::Eq, var("result"), int_lit(999)),
        )],
    );
    assert!(
        ast_weak
            .iter()
            .any(|v| v.rule == HonestyRule::AssumptionEchoing),
        "AST disjunction weakening `requires P; ensures P || Q;` must fire ARH-003"
    );
    let err = parse_contract("requires x > 0; ensures x > 0 || result == 999;", Span::dummy())
        .expect_err("Contract DSL disjunction weakening must fail");
    assert!(matches!(
        err,
        ContractError::HonestyViolation { code, .. } if code == "ARH-003"
    ));

    // Positive control: `requires x > 0; ensures (x > 0 || y > 0) && result > x;` is substantive.
    assert!(
        parse_contract(
            "requires x > 0; ensures (x > 0 || y > 0) && result > x;",
            Span::dummy()
        )
        .is_ok()
    );

    // Negative control 3: constant-branch conditional `if c { true } else { true }`.
    let const_if_true = Expr::new(
        ExprKind::If {
            condition: Heap::new(IfCondition {
                conditions: vec![ConditionKind::Expr(var("c"))].into(),
                span: Span::dummy(),
            }),
            then_branch: Block {
                stmts: List::new(),
                expr: Maybe::Some(Heap::new(bool_lit(true))),
                span: Span::dummy(),
            },
            else_branch: Maybe::Some(Heap::new(bool_lit(true))),
        },
        Span::dummy(),
    );
    assert!(
        check_ast_contract_honesty(&[], &[const_if_true])
            .iter()
            .any(|v| v.rule == HonestyRule::VacuousPostcondition),
        "`if c {{ true }} else {{ true }}` must fire ARH-002"
    );
}

#[test]
fn proof_body_honesty_rejects_empty_proofs_missing_proofs_vacuous_terms_and_nested_admits() {
    // Negative control 1: Missing proof body.
    let missing_thm = TheoremDecl::with_contracts(
        Ident::new(Text::from("unproved"), Span::dummy()),
        Maybe::None,
        List::new(),
        vec![bin(BinOp::Gt, var("x"), int_lit(0))].into(),
        Span::dummy(),
    );
    assert!(
        check_theorem_proof_honesty(&missing_thm)
            .iter()
            .any(|v| v.rule == ProofBodyHonestyRule::MissingProofBody)
    );

    // Negative control 2: Empty `proof {}` structured block.
    let empty_struct = ProofBody::Structured(ProofStructure {
        steps: List::new(),
        conclusion: Maybe::None,
        span: Span::dummy(),
    });
    assert!(
        check_proof_body_honesty(&empty_struct)
            .iter()
            .any(|v| v.rule == ProofBodyHonestyRule::EmptyProofBlock)
    );

    // Negative control 3: Empty `Seq([])` and empty `ByMethod::Cases`.
    assert!(
        check_proof_body_honesty(&ProofBody::Tactic(TacticExpr::Seq(List::new())))
            .iter()
            .any(|v| v.rule == ProofBodyHonestyRule::EmptyProofBlock)
    );
    assert!(
        check_proof_body_honesty(&ProofBody::ByMethod(ProofMethod::Cases {
            on: Heap::new(var("b")),
            cases: List::new(),
        }))
        .iter()
        .any(|v| v.rule == ProofBodyHonestyRule::EmptyProofBlock)
    );

    // Negative control 4: Nested `admit`/`sorry` inside `Try`, `Calc`, and `Cases`.
    let nested_admit = ProofBody::Tactic(TacticExpr::Try(Heap::new(TacticExpr::Admit)));
    assert!(
        check_proof_body_honesty(&nested_admit)
            .iter()
            .any(|v| v.rule == ProofBodyHonestyRule::SilentAdmitOrSorry)
    );
    let calc_sorry = ProofBody::Structured(ProofStructure {
        steps: vec![ProofStep {
            kind: ProofStepKind::Calc(CalculationChain {
                start: Heap::new(var("a")),
                steps: vec![CalculationStep {
                    relation: CalcRelation::Eq,
                    target: Heap::new(var("b")),
                    justification: TacticExpr::Sorry,
                    span: Span::dummy(),
                }]
                .into(),
                span: Span::dummy(),
            }),
            span: Span::dummy(),
        }]
        .into(),
        conclusion: Maybe::None,
        span: Span::dummy(),
    });
    assert!(
        check_proof_body_honesty(&calc_sorry)
            .iter()
            .any(|v| v.rule == ProofBodyHonestyRule::SilentAdmitOrSorry)
    );

    // Negative control 5: Bare boolean literal `ProofBody::Term(true)`.
    assert!(
        check_proof_body_honesty(&ProofBody::Term(Heap::new(bool_lit(true))))
            .iter()
            .any(|v| v.rule == ProofBodyHonestyRule::VacuousProofTerm)
    );

    // Positive control 1: Non-empty structured proof without admits.
    let good_struct = ProofBody::Structured(ProofStructure {
        steps: vec![ProofStep {
            kind: ProofStepKind::Have {
                name: Ident::new(Text::from("h"), Span::dummy()),
                proposition: Heap::new(bin(BinOp::Eq, var("x"), var("x"))),
                justification: TacticExpr::Reflexivity,
            },
            span: Span::dummy(),
        }]
        .into(),
        conclusion: Maybe::Some(TacticExpr::Assumption),
        span: Span::dummy(),
    });
    assert!(check_proof_body_honesty(&good_struct).is_empty());

    // Positive control 2: Case analysis with non-empty branches.
    let good_cases = ProofBody::ByMethod(ProofMethod::Cases {
        on: Heap::new(var("b")),
        cases: vec![ProofCase {
            pattern: Pattern::wildcard(Span::dummy()),
            condition: Maybe::None,
            proof: vec![ProofStep {
                kind: ProofStepKind::Tactic(TacticExpr::Auto {
                    with_hints: List::new(),
                }),
                span: Span::dummy(),
            }]
            .into(),
            span: Span::dummy(),
        }]
        .into(),
    });
    assert!(check_proof_body_honesty(&good_cases).is_empty());
}

// =============================================================================
// 4. Statement-Bound `verum_proof` (`verum-native/1`) Dual-Kernel Bridge
// =============================================================================

#[test]
fn native_certificate_dual_kernel_bridge_accepts_valid_and_rejects_substitution_or_ill_typed() {
    // Polymorphic identity: `λ(A: U0). λ(x: A). x : Π(A: U0). Π(x: A). A`.
    let id_type = Term::Pi(
        Box::new(Term::universe(0)),
        Box::new(Term::Pi(Box::new(Term::Var(0)), Box::new(Term::Var(1)))),
    );
    let id_term = Term::Lam(
        Box::new(Term::universe(0)),
        Box::new(Term::Lam(Box::new(Term::Var(0)), Box::new(Term::Var(0)))),
    );
    let valid_cert = Certificate {
        term: id_term.clone(),
        claimed_type: id_type.clone(),
        metadata: BTreeMap::new(),
    };

    // Positive control 1: direct dual substitution+NbE replay passes.
    assert!(KernelRecheck::verify_native_certificate_dual(&id_type, &valid_cert).is_ok());

    // Positive control 2: `Certified` & `CoherentStatic` ladder dispatch close with dual kernel.
    let dispatcher = DefaultLadderDispatcher::new();
    let certified_ob = LadderObligation::text("poly_id", LadderStrategy::Certified, "poly_id")
        .with_native_certificate(id_type.clone(), valid_cert.clone());
    let verdict = dispatcher.dispatch(&certified_ob);
    assert!(
        matches!(
            verdict,
            LadderVerdict::Closed {
                strategy: LadderStrategy::Certified,
                ref witness,
                ..
            } if witness.as_str().contains("verum-native/1")
        ),
        "valid native certificate must close Certified via dual kernel, got: {:?}",
        verdict
    );

    let coherent_ob =
        LadderObligation::text("poly_id_coh", LadderStrategy::CoherentStatic, "poly_id")
            .with_native_certificate(id_type.clone(), valid_cert.clone())
            .with_epsilon_claim(EpsilonClaim::symbolic("site:1", "identity preserves value"));
    assert!(dispatcher.dispatch(&coherent_ob).is_closed());

    // Semantic negative control 1: statement-substitution attack — submit valid
    // `id` certificate as proof of a DIFFERENT statement `Π(A: U0). Π(B: U0). A -> B`.
    let different_stmt = Term::Pi(
        Box::new(Term::universe(0)),
        Box::new(Term::Pi(
            Box::new(Term::universe(0)),
            Box::new(Term::Pi(Box::new(Term::Var(1)), Box::new(Term::Var(1)))),
        )),
    );
    assert_eq!(
        KernelRecheck::verify_native_certificate_dual(&different_stmt, &valid_cert),
        Err(NativeCertificateError::StatementMismatch)
    );
    let subst_attack_ob =
        LadderObligation::text("subst_attack", LadderStrategy::Certified, "false_claim")
            .with_native_certificate(different_stmt, valid_cert);
    assert!(
        matches!(dispatcher.dispatch(&subst_attack_ob), LadderVerdict::Open { .. }),
        "statement-substitution attack must be rejected at Certified"
    );

    // Semantic negative control 2: ill-typed proof term `λ(A: U0). λ(x: A). A`
    // claiming `Π(A: U0). Π(x: A). A`.
    let ill_typed_cert = Certificate {
        term: Term::Lam(
            Box::new(Term::universe(0)),
            Box::new(Term::Lam(Box::new(Term::Var(0)), Box::new(Term::Var(1)))),
        ),
        claimed_type: id_type.clone(),
        metadata: BTreeMap::new(),
    };
    assert!(matches!(
        KernelRecheck::verify_native_certificate_dual(&id_type, &ill_typed_cert),
        Err(NativeCertificateError::SubstitutionKernelRejected { .. })
    ));
    let bad_term_ob =
        LadderObligation::text("ill_typed", LadderStrategy::Certified, "ill_typed")
            .with_native_certificate(id_type, ill_typed_cert);
    assert!(
        matches!(dispatcher.dispatch(&bad_term_ob), LadderVerdict::Open { .. }),
        "ill-typed native certificate must be rejected at Certified"
    );
}
