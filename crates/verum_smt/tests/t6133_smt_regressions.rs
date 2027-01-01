#![cfg(test)]

//! T6133 regression suite (pure AST builders, zero parser dep):
//! - Reflection block isolation (S2): poisoned entry dropped while healthy siblings survive
//! - `Translator`: CBGR `*x` transparency & `Result.Ok`/`Result.Err` + `.is_ok()` positive + negative
//! - `extract_lemma_structure` peeling `(!P) || Q` via `instantiate_lemma` (S6)
//! - Cubical/HoTT path-groupoid & De Morgan normalizer (positive + negative controls)

use verum_ast::expr::{BinOp, Block, ClosureParam, ConditionKind, Expr, ExprKind, IfCondition, UnOp};
use verum_ast::literal::Literal;
use verum_ast::pattern::{Pattern, PatternKind};
use verum_ast::span::Span;
use verum_ast::ty::{GenericArg, Ident, Path, Type, TypeKind};
use verum_common::{Heap, List, Maybe, Text};
use verum_smt::context::Context;
use verum_smt::cubical_tactic::{CubicalTacticOutcome, execute_cubical_tactic};
use verum_smt::proof_search::{HintsDatabase, LemmaHint, ProofGoal, ProofSearchEngine};
use verum_smt::refinement_reflection::{ReflectedFunction, RefinementReflectionRegistry};
use verum_smt::translate::Translator;

fn sp() -> Span {
    Span::default()
}

fn expr(kind: ExprKind) -> Expr {
    Expr::new(kind, sp())
}

fn var(name: &str) -> Expr {
    expr(ExprKind::Path(Path::single(Ident::new(name, sp()))))
}

fn int_lit(v: i128) -> Expr {
    expr(ExprKind::Literal(Literal::int(v, sp())))
}

fn call(name: &str, args: Vec<Expr>) -> Expr {
    expr(ExprKind::Call {
        func: Heap::new(var(name)),
        type_args: List::new(),
        args: args.into_iter().collect(),
    })
}

fn call_ty(name: &str, ty_name: &str, args: Vec<Expr>) -> Expr {
    let ty = Type::new(TypeKind::Path(Path::single(Ident::new(ty_name, sp()))), sp());
    expr(ExprKind::Call {
        func: Heap::new(var(name)),
        type_args: List::from_iter([GenericArg::Type(ty)]),
        args: args.into_iter().collect(),
    })
}

fn mcall(recv: Expr, method: &str, args: Vec<Expr>) -> Expr {
    expr(ExprKind::MethodCall {
        receiver: Heap::new(recv),
        method: Ident::new(method, sp()),
        type_args: List::new(),
        args: args.into_iter().collect(),
    })
}

fn field(recv: Expr, name: &str) -> Expr {
    expr(ExprKind::Field {
        expr: Heap::new(recv),
        field: Ident::new(name, sp()),
    })
}

fn bin(op: BinOp, l: Expr, r: Expr) -> Expr {
    expr(ExprKind::Binary {
        op,
        left: Heap::new(l),
        right: Heap::new(r),
    })
}

fn un(op: UnOp, inner: Expr) -> Expr {
    expr(ExprKind::Unary {
        op,
        expr: Heap::new(inner),
    })
}

fn closure1(param_name: Option<&str>, body: Expr) -> Expr {
    let pattern = match param_name {
        Some(n) => Pattern::new(
            PatternKind::Ident {
                by_ref: false,
                mutable: false,
                name: Ident::new(n, sp()),
                subpattern: Maybe::None,
            },
            sp(),
        ),
        None => Pattern::new(PatternKind::Wildcard, sp()),
    };
    expr(ExprKind::Closure {
        async_: false,
        move_: false,
        params: List::from_iter([ClosureParam {
            pattern,
            ty: Maybe::None,
            span: sp(),
        }]),
        contexts: List::new(),
        return_type: Maybe::None,
        body: Heap::new(body),
    })
}

#[test]
fn t6133_reflection_isolates_poison_entry_without_dropping_healthy_siblings() {
    let mut registry = RefinementReflectionRegistry::new();
    registry
        .register(ReflectedFunction {
            name: Text::from("double_it"),
            parameters: List::from_iter([Text::from("x")]),
            requires_smtlib: List::new(),
            body_smtlib: Text::from("(+ x x)"),
            return_sort: Text::from("Int"),
            parameter_sorts: List::from_iter([Text::from("Int")]),
            aux_decls: List::new(),
        })
        .expect("register double_it");
    // Ill-sorted entry: parameter `v: Verum!BadSort` returned as `Int`.
    registry
        .register(ReflectedFunction {
            name: Text::from("poisoned"),
            parameters: List::from_iter([Text::from("v")]),
            requires_smtlib: List::new(),
            body_smtlib: Text::from("v"),
            return_sort: Text::from("Int"),
            parameter_sorts: List::from_iter([Text::from("Verum!BadSort")]),
            aux_decls: List::from_iter([Text::from("(declare-sort Verum!BadSort 0)")]),
        })
        .expect("register poisoned");

    let block = registry.to_smtlib_block();
    assert!(
        block.as_str().contains("double_it"),
        "healthy reflection `double_it` must survive poisoned sibling: {block}"
    );
    assert!(
        !block.as_str().contains("poisoned"),
        "ill-sorted entry `poisoned` must be dropped: {block}"
    );
    let solver = z3::Solver::new();
    assert!(
        solver.load_smtlib2(block.as_str()).is_ok(),
        "isolated SMT-LIB block must load cleanly in Z3"
    );
}

#[test]
fn t6133_translate_deref_and_result_is_ok_positive_and_negative() {
    let ctx = Context::new();
    let mut translator = Translator::new(&ctx);
    let x_var = z3::ast::Int::new_const("x");
    translator.bind(Text::from("x"), z3::ast::Dynamic::from_ast(&x_var));

    // CBGR `*x` transparency
    let deref_z3 = translator
        .translate_expr(&un(UnOp::Deref, var("x")))
        .expect("translate *x");
    assert_eq!(deref_z3.as_int().unwrap().to_string(), x_var.to_string());

    // `if x < 0 { Result.Err(x) } else { Result.Ok(()) }`
    let body_expr = expr(ExprKind::If {
        condition: Heap::new(IfCondition {
            conditions: [ConditionKind::Expr(bin(BinOp::Lt, var("x"), int_lit(0)))]
                .into_iter()
                .collect(),
            span: sp(),
        }),
        then_branch: Block {
            stmts: List::new(),
            expr: Maybe::Some(Heap::new(mcall(var("Result"), "Err", vec![var("x")]))),
            span: sp(),
        },
        else_branch: Maybe::Some(Heap::new(mcall(
            var("Result"),
            "Ok",
            vec![expr(ExprKind::Tuple(List::new()))],
        ))),
    });
    use z3::ast::Ast;
    let body_z3 = translator.translate_expr(&body_expr).expect("translate body");
    let result_var = z3::ast::Dynamic::new_const("result", &body_z3.get_sort());
    translator.bind(Text::from("result"), result_var.clone());

    let ok_ensures = bin(
        BinOp::Imply,
        mcall(var("result"), "is_ok", vec![]),
        bin(BinOp::Ge, var("x"), int_lit(0)),
    );
    let bad_ensures = bin(
        BinOp::Imply,
        mcall(var("result"), "is_ok", vec![]),
        bin(BinOp::Gt, var("x"), int_lit(0)),
    );
    let ok_z3 = translator.translate_expr(&ok_ensures).expect("ok").as_bool().unwrap();
    let bad_z3 = translator.translate_expr(&bad_ensures).expect("bad").as_bool().unwrap();
    let axioms = translator.drain_stdlib_axioms();

    let solver = ctx.solver().expect("solver");
    solver.assert(&result_var.eq(&body_z3));
    for ax in &axioms {
        solver.assert(ax);
    }
    solver.push();
    solver.assert(&ok_z3.not());
    assert_eq!(solver.check(), z3::SatResult::Unsat, "result.is_ok() => x >= 0 must prove");
    let _ = solver.pop(1);

    // Negative control: x = 0 yields Result.Ok(()) violating x > 0.
    solver.assert(&bad_z3.not());
    assert_eq!(solver.check(), z3::SatResult::Sat, "result.is_ok() => x > 0 must fail at x = 0");
}

#[test]
fn t6133_cubical_tactic_proves_cubical_and_hott_laws_and_rejects_false_goals() {
    let valid_goals: Vec<(&str, Expr)> = vec![
        ("transport_refl", bin(BinOp::Eq, call("transport", vec![call("refl", vec![var("A")]), var("x")]), var("x"))),
        ("sym3_refl", bin(BinOp::Eq, call("sym", vec![var("x"), var("x"), call("refl", vec![var("x")])]), call("refl", vec![var("x")]))),
        ("transport_ua_forward", bin(BinOp::Eq, call("transport", vec![call("ua", vec![var("e")]), var("x")]), mcall(var("e"), "forward", vec![var("x")]))),
        ("transport_sym_ua_inverse", bin(BinOp::Eq, call("transport", vec![call("sym", vec![var("A"), var("B"), call("ua", vec![var("e")])]), var("y")]), mcall(field(var("e"), "proof"), "inverse", vec![var("y")]))),
        ("ua_equiv_id", bin(BinOp::Eq, call("ua", vec![call_ty("equiv_id", "A", vec![])]), call("refl", vec![var("A")]))),
        ("rev_involutive", bin(BinOp::Eq, call("rev", vec![call("rev", vec![var("i")])]), var("i"))),
        ("de_morgan_meet", bin(BinOp::Eq, call("rev", vec![call("meet", vec![var("i"), var("j")])]), call("join", vec![call("rev", vec![var("i")]), call("rev", vec![var("j")])]))),
        ("de_morgan_join", bin(BinOp::Eq, call("rev", vec![call("join", vec![var("i"), var("j")])]), call("meet", vec![call("rev", vec![var("i")]), call("rev", vec![var("j")])]))),
        ("hcomp_const_i0", bin(BinOp::Eq, call("hcomp", vec![var("i0"), closure1(Some("_i"), var("base")), var("base")]), var("base"))),
        ("trans_eq_concat", bin(BinOp::Eq, call("trans", vec![var("a"), var("b"), var("c"), var("p"), var("q")]), call("concat", vec![var("a"), var("b"), var("c"), var("p"), var("q")]))),
        ("transport_const", bin(BinOp::Eq, call("transport", vec![call("ap", vec![closure1(None, var("B")), var("a1"), var("a2"), var("p")]), var("b")]), var("b"))),
        ("path_left_id", bin(BinOp::Eq, call("trans", vec![var("a"), var("a"), var("b"), call("refl", vec![var("a")]), var("p")]), var("p"))),
        ("path_right_id", bin(BinOp::Eq, call("trans", vec![var("a"), var("b"), var("b"), var("p"), call("refl", vec![var("b")])]), var("p"))),
        ("path_left_inv", bin(BinOp::Eq, call("trans", vec![var("b"), var("a"), var("b"), call("sym", vec![var("a"), var("b"), var("p")]), var("p")]), call("refl", vec![var("b")]))),
        ("path_right_inv", bin(BinOp::Eq, call("trans", vec![var("a"), var("b"), var("a"), var("p"), call("sym", vec![var("a"), var("b"), var("p")])]), call("refl", vec![var("a")]))),
        ("path_assoc", bin(BinOp::Eq,
            call("trans", vec![var("a"), var("c"), var("d"), call("trans", vec![var("a"), var("b"), var("c"), var("p"), var("q")]), var("r")]),
            call("trans", vec![var("a"), var("b"), var("d"), var("p"), call("trans", vec![var("b"), var("c"), var("d"), var("q"), var("r")])]),
        )),
        ("path_sym_sym", bin(BinOp::Eq, call("sym", vec![var("b"), var("a"), call("sym", vec![var("a"), var("b"), var("p")])]), var("p"))),
        ("ap_id", bin(BinOp::Eq, call("ap", vec![closure1(Some("x"), var("x")), var("a"), var("b"), var("p")]), var("p"))),
        ("ap_compose", bin(BinOp::Eq,
            call("ap", vec![closure1(Some("x"), call("g", vec![call("f", vec![var("x")])])), var("a"), var("b"), var("p")]),
            call("ap", vec![var("g"), call("f", vec![var("a")]), call("f", vec![var("b")]), call("ap", vec![var("f"), var("a"), var("b"), var("p")])]),
        )),
        ("ap_sym", bin(BinOp::Eq,
            call("ap", vec![var("f"), var("b"), var("a"), call("sym", vec![var("a"), var("b"), var("p")])]),
            call("sym", vec![call("f", vec![var("a")]), call("f", vec![var("b")]), call("ap", vec![var("f"), var("a"), var("b"), var("p")])]),
        )),
        ("ap_concat", bin(BinOp::Eq,
            call("ap", vec![var("f"), var("a"), var("c"), call("trans", vec![var("a"), var("b"), var("c"), var("p"), var("q")])]),
            call("trans", vec![
                call("f", vec![var("a")]), call("f", vec![var("b")]), call("f", vec![var("c")]),
                call("ap", vec![var("f"), var("a"), var("b"), var("p")]),
                call("ap", vec![var("f"), var("b"), var("c"), var("q")]),
            ]),
        )),
        ("transport_concat", bin(BinOp::Eq,
            call("transport", vec![call("ap", vec![var("B"), var("a"), var("c"), call("trans", vec![var("a"), var("b"), var("c"), var("p"), var("q")])]), var("x")]),
            call("transport", vec![
                call("ap", vec![var("B"), var("b"), var("c"), var("q")]),
                call("transport", vec![call("ap", vec![var("B"), var("a"), var("b"), var("p")]), var("x")]),
            ]),
        )),
    ];
    for (label, g) in valid_goals {
        let outcome = execute_cubical_tactic(&ProofGoal::new(g));
        assert!(
            matches!(outcome, CubicalTacticOutcome::Proved { .. }),
            "expected cubical tactic to prove `{label}`, got {outcome:?}"
        );
    }

    // Negative controls: false path/De Morgan claims MUST NOT prove.
    let false_goals: Vec<(&str, Expr)> = vec![
        ("noncomm_trans", bin(BinOp::Eq, call("trans", vec![var("a"), var("b"), var("c"), var("p"), var("q")]), call("trans", vec![var("a"), var("b"), var("c"), var("q"), var("p")]))),
        ("sym_is_id", bin(BinOp::Eq, call("sym", vec![var("a"), var("b"), var("p")]), var("p"))),
        ("mismatched_inv", bin(BinOp::Eq, call("trans", vec![var("b"), var("a"), var("b"), call("sym", vec![var("a"), var("b"), var("p")]), var("q")]), call("refl", vec![var("b")]))),
        ("bad_de_morgan", bin(BinOp::Eq, call("rev", vec![call("meet", vec![var("i"), var("j")])]), call("meet", vec![call("rev", vec![var("i")]), call("rev", vec![var("j")])]))),
        ("wrong_ua_dir", bin(BinOp::Eq, call("transport", vec![call("ua", vec![var("e")]), var("x")]), mcall(field(var("e"), "proof"), "inverse", vec![var("x")]))),
        ("wrong_ua_type", bin(BinOp::Eq, call("ua", vec![call_ty("equiv_id", "A", vec![])]), call("refl", vec![var("B")]))),
    ];
    for (label, g) in false_goals {
        let outcome = execute_cubical_tactic(&ProofGoal::new(g));
        assert!(
            !matches!(outcome, CubicalTacticOutcome::Proved { .. }),
            "negative control `{label}` MUST NOT prove, got {outcome:?}"
        );
    }
}

#[test]
fn t6133_instantiate_lemma_peels_negated_disjunction_implication() {
    let mut hints = HintsDatabase::new();
    let lemma_expr = bin(BinOp::Or, un(UnOp::Not, call("p", vec![var("x")])), call("q", vec![var("x")]));
    hints.register_lemma(
        Text::from("or_implication"),
        LemmaHint {
            name: Text::from("or_implication"),
            params: List::from_iter([Text::from("x")]),
            priority: 500,
            lemma: Heap::new(lemma_expr),
        },
    );
    let engine = ProofSearchEngine::with_hints(hints);
    let (premises, conclusion) = engine
        .instantiate_lemma(&Text::from("or_implication"), &List::from_iter([var("a")]))
        .expect("lemma must instantiate");
    assert_eq!(premises.len(), 1, "(!p(x)) || q(x) must peel into 1 premise");
    assert_eq!(verum_ast::pretty::format_expr(&premises[0]).as_str(), "p(a)");
    assert_eq!(verum_ast::pretty::format_expr(&conclusion).as_str(), "q(a)");
}

#[test]
fn t6136_instantiate_lemma_substitutes_method_calls_fields_and_tuple_indices() {
    let mut hints = HintsDatabase::new();
    let lemma_expr = bin(
        BinOp::Imply,
        mcall(var("m"), "is_local", vec![]),
        bin(
            BinOp::And,
            mcall(var("m"), "is_global", vec![]),
            bin(BinOp::Ge, field(var("m"), "depth"), Expr::new(ExprKind::TupleIndex {
                expr: Heap::new(var("m")),
                index: 0,
            }, sp())),
        ),
    );
    hints.register_lemma(
        Text::from("msfs_local_global"),
        LemmaHint {
            name: Text::from("msfs_local_global"),
            params: List::from_iter([Text::from("m")]),
            priority: 500,
            lemma: Heap::new(lemma_expr),
        },
    );
    let engine = ProofSearchEngine::with_hints(hints);
    let (premises, conclusion) = engine
        .instantiate_lemma(&Text::from("msfs_local_global"), &List::from_iter([var("w")]))
        .expect("binder-free MethodCall/Field/TupleIndex must substitute cleanly");
    assert_eq!(premises.len(), 1);
    assert_eq!(
        verum_ast::pretty::format_expr(&premises[0]).as_str(),
        "w.is_local()"
    );
    assert!(
        verum_ast::pretty::format_expr(&conclusion).contains("w.is_global()")
            && verum_ast::pretty::format_expr(&conclusion).contains("w.depth"),
        "expected substituted receiver `w`, got {}",
        verum_ast::pretty::format_expr(&conclusion)
    );
}

#[test]
fn t6136_result_and_maybe_sorts_unify_across_create_var_and_ctors() {
    use z3::ast::Ast;
    let ctx = Context::new();
    let translator = Translator::new(&ctx);
    let result_ty = verum_ast::ty::Type::new(
        verum_ast::ty::TypeKind::Generic {
            base: Heap::new(verum_ast::ty::Type::new(
                verum_ast::ty::TypeKind::Path(Path::from_ident(Ident::new("Result", sp()))),
                sp(),
            )),
            args: List::new(),
        },
        sp(),
    );
    let maybe_ty = verum_ast::ty::Type::new(
        verum_ast::ty::TypeKind::Generic {
            base: Heap::new(verum_ast::ty::Type::new(
                verum_ast::ty::TypeKind::Path(Path::from_ident(Ident::new("Maybe", sp()))),
                sp(),
            )),
            args: List::new(),
        },
        sp(),
    );
    let res_var = translator.create_var("result", &result_ty).expect("Result var");
    let ok_val = translator
        .translate_expr(&mcall(var("Result"), "Ok", vec![int_lit(1)]))
        .expect("Result.Ok");
    assert_eq!(
        res_var.get_sort(),
        ok_val.get_sort(),
        "Result<T, E> variable and Result.Ok(...) must share Verum!Result sort"
    );

    let maybe_var = translator.create_var("mres", &maybe_ty).expect("Maybe var");
    let some_val = translator
        .translate_expr(&mcall(var("Maybe"), "Some", vec![int_lit(1)]))
        .expect("Maybe.Some");
    let none_val = translator
        .translate_expr(&field(var("Maybe"), "None"))
        .expect("Maybe.None");
    assert_eq!(maybe_var.get_sort(), some_val.get_sort());
    assert_eq!(maybe_var.get_sort(), none_val.get_sort());
}

#[test]
fn t6138_conjunctive_assumption_and_maybe_match_with_negative_control() {
    use verum_ast::PathSegment;
    use verum_ast::pattern::{MatchArm, Pattern, PatternKind, VariantPatternData};
    use verum_smt::proof_search::ProofTactic;

    // 1. Conjunction elimination in `try_assumption`: `(A && B) && C |- B`,
    //    while unrelated `D` must NOT be discharged.
    let conj_hyp = bin(
        BinOp::And,
        bin(
            BinOp::And,
            mcall(var("w"), "step_a", vec![]),
            mcall(var("w"), "step_b", vec![]),
        ),
        mcall(var("w"), "step_c", vec![]),
    );
    let mut engine = ProofSearchEngine::new();
    let ok_goal = ProofGoal::with_hypotheses(
        mcall(var("w"), "step_b", vec![]),
        List::from_iter([conj_hyp.clone()]),
    );
    let sub = engine
        .execute_tactic(&ProofTactic::Assumption, &ok_goal)
        .expect("conjunct of hypothesis must discharge by Assumption");
    assert!(sub.is_empty());

    let bad_goal = ProofGoal::with_hypotheses(
        mcall(var("w"), "step_d", vec![]),
        List::from_iter([conj_hyp]),
    );
    assert!(
        engine.execute_tactic(&ProofTactic::Assumption, &bad_goal).is_err(),
        "negative control: unrelated goal must NOT discharge by Assumption"
    );

    // 2. Exhaustive Maybe.Some(edges) / Maybe.None match proves `result >= 0`
    //    via length_edges >= 0, while `result > 0` fails on the None branch.
    let ctx = Context::new();
    let translator = Translator::new(&ctx);
    let some_pat = Pattern::new(
        PatternKind::Variant {
            path: Path::new(
                List::from_iter([
                    PathSegment::Name(Ident::new("Maybe", sp())),
                    PathSegment::Name(Ident::new("Some", sp())),
                ]),
                sp(),
            ),
            data: Maybe::Some(VariantPatternData::Tuple(List::from_iter([Pattern::ident(
                Ident::new("edges", sp()),
                false,
                sp(),
            )]))),
        },
        sp(),
    );
    let none_pat = Pattern::new(
        PatternKind::Variant {
            path: Path::new(
                List::from_iter([
                    PathSegment::Name(Ident::new("Maybe", sp())),
                    PathSegment::Name(Ident::new("None", sp())),
                ]),
                sp(),
            ),
            data: Maybe::None,
        },
        sp(),
    );
    let match_expr = Expr::new(
        ExprKind::Match {
            expr: Heap::new(mcall(var("self"), "out_edges_ref", vec![var("v")])),
            arms: List::from_iter([
                MatchArm {
                    pattern: some_pat,
                    guard: Maybe::None,
                    body: Heap::new(mcall(var("edges"), "len", vec![])),
                    with_clause: Maybe::None,
                    attributes: List::new(),
                    span: sp(),
                },
                MatchArm {
                    pattern: none_pat,
                    guard: Maybe::None,
                    body: Heap::new(int_lit(0)),
                    with_clause: Maybe::None,
                    attributes: List::new(),
                    span: sp(),
                },
            ]),
        },
        sp(),
    );
    let match_z3 = translator
        .translate_expr(&match_expr)
        .expect("Maybe match must translate")
        .as_int()
        .expect("Maybe match returns Int");
    let solver = ctx.solver().expect("solver");
    for ax in translator.drain_stdlib_axioms() {
        solver.assert(&ax);
    }
    solver.push();
    solver.assert(&match_z3.lt(&z3::ast::Int::from_i64(0)));
    assert_eq!(
        solver.check(),
        z3::SatResult::Unsat,
        "Maybe.Some(edges) => edges.len() | None => 0 must be >= 0"
    );
    solver.pop(1).expect("pop");

    solver.push();
    solver.assert(&match_z3.le(&z3::ast::Int::from_i64(0)));
    assert_eq!(
        solver.check(),
        z3::SatResult::Sat,
        "negative control: Maybe.None => 0 must refute result > 0"
    );
    solver.pop(1).expect("pop");
}
