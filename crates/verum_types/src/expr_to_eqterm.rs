//! Structured lowering from `verum_ast::Expr` to `EqTerm`.
//!
//! `EqTerm` is the term language understood by the equality-type and
//! cubical normalizer. Many AST expression shapes have direct
//! counterparts:
//!
//! | `ExprKind` | `EqTerm` |
//! |----------------------------|---------------------------------------|
//! | `Path(p)` (single ident) | `Var(name)` |
//! | `Path(p)` (multi-segment) | `Var(joined-by-dot)` |
//! | `Literal(Int(n))` | `Const(EqConst::Int(n))` |
//! | `Literal(Bool(b))` | `Const(EqConst::Bool(b))` |
//! | `Literal(Text(s))` | `Const(EqConst::Named(s))` |
//! | `Literal(_)` (other) | `Const(EqConst::Named("<lit>"))` |
//! | `Call { func, args }` | `App { func, args }` |
//! | `Lambda { params, body }` | `Lambda { param: first, body }` |
//!  (curried for multi-param)
//! | other | `Var("<expr>")` opaque fallback |
//!
//! The fallback is always safe: opaque `EqTerm::Var` values compare
//! syntactically, matching the conservative behaviour the type checker
//! has used historically for non-canonical equality terms.

use verum_common::{List, Text};

use verum_ast::expr::{Expr, ExprKind};
use verum_ast::literal::{Literal, LiteralKind};
use verum_ast::ty::Path;

use crate::ty::{EqConst, EqTerm};

/// Lower an AST expression into an `EqTerm` for use in dependent
/// types and the cubical normalizer using a bounded iterative traversal.
pub fn expr_to_eq_term(expr: &Expr) -> EqTerm {
    expr_to_eq_term_bounded(expr, 1024)
}

/// Lower an AST expression into an `EqTerm` with an explicit node budget.
pub fn expr_to_eq_term_bounded(expr: &Expr, max_nodes: usize) -> EqTerm {

    enum Work<'a> {
        Visit(&'a Expr),
        FinishApp {
            arg_count: usize,
        },
        FinishNamedApp {
            head: Text,
            arg_count: usize,
        },
        FinishClosure {
            params: List<Text>,
        },
        FinishRange {
            has_start: bool,
            has_end: bool,
        },
    }

    let mut stack: List<Work<'_>> = List::new();
    let mut values: List<EqTerm> = List::new();
    let mut visited = 0usize;
    stack.push(Work::Visit(expr));

    while let Some(step) = stack.pop() {
        match step {
            Work::Visit(node) => {
                visited += 1;
                if visited > max_nodes {
                    values.push(opaque_var(node, "budget"));
                    continue;
                }
                match &node.kind {
                    ExprKind::Literal(lit) => values.push(literal_to_eq_term(lit)),
                    ExprKind::Path(p) => values.push(path_to_eq_term(p)),
                    ExprKind::Paren(inner) => stack.push(Work::Visit(inner)),
                    ExprKind::Call { func, args, .. } => {
                        stack.push(Work::FinishApp {
                            arg_count: args.len(),
                        });
                        for arg in args.iter().rev() {
                            stack.push(Work::Visit(arg));
                        }
                        stack.push(Work::Visit(func));
                    }
                    ExprKind::Closure { params, body, .. } => {
                        let names: List<Text> = params
                            .iter()
                            .map(|p| pattern_binder_name(&p.pattern))
                            .collect();
                        stack.push(Work::FinishClosure { params: names });
                        stack.push(Work::Visit(body));
                    }
                    ExprKind::Binary { op, left, right } => {
                        stack.push(Work::FinishNamedApp {
                            head: Text::from(format!("op:binary:{op:?}")),
                            arg_count: 2,
                        });
                        stack.push(Work::Visit(right));
                        stack.push(Work::Visit(left));
                    }
                    ExprKind::Unary {
                        op: verum_ast::expr::UnOp::Ref
                            | verum_ast::expr::UnOp::RefChecked
                            | verum_ast::expr::UnOp::RefUnsafe,
                        expr: inner,
                    } => stack.push(Work::Visit(inner)),
                    ExprKind::Unary { op, expr: inner } => {
                        stack.push(Work::FinishNamedApp {
                            head: Text::from(format!("op:unary:{op:?}")),
                            arg_count: 1,
                        });
                        stack.push(Work::Visit(inner));
                    }
                    ExprKind::MethodCall {
                        receiver,
                        method,
                        args,
                        ..
                    } => {
                        stack.push(Work::FinishNamedApp {
                            head: Text::from(format!("method:{}", method.name)),
                            arg_count: 1 + args.len(),
                        });
                        for arg in args.iter().rev() {
                            stack.push(Work::Visit(arg));
                        }
                        stack.push(Work::Visit(receiver));
                    }
                    ExprKind::Field { expr: obj, field } => {
                        stack.push(Work::FinishNamedApp {
                            head: Text::from(format!("field:{}", field.name)),
                            arg_count: 1,
                        });
                        stack.push(Work::Visit(obj));
                    }
                    ExprKind::TupleIndex { expr: obj, index } => {
                        stack.push(Work::FinishNamedApp {
                            head: Text::from(format!("tuple_index:{index}")),
                            arg_count: 1,
                        });
                        stack.push(Work::Visit(obj));
                    }
                    ExprKind::Tuple(elems) => {
                        stack.push(Work::FinishNamedApp {
                            head: Text::from("tuple"),
                            arg_count: elems.len(),
                        });
                        for elem in elems.iter().rev() {
                            stack.push(Work::Visit(elem));
                        }
                    }
                    ExprKind::Array(verum_ast::expr::ArrayExpr::List(elems)) => {
                        stack.push(Work::FinishNamedApp {
                            head: Text::from("array"),
                            arg_count: elems.len(),
                        });
                        for elem in elems.iter().rev() {
                            stack.push(Work::Visit(elem));
                        }
                    }
                    ExprKind::Index { expr: obj, index } => {
                        stack.push(Work::FinishNamedApp {
                            head: Text::from("index"),
                            arg_count: 2,
                        });
                        stack.push(Work::Visit(index));
                        stack.push(Work::Visit(obj));
                    }
                    ExprKind::Range { start, end, .. } => {
                        let has_start = matches!(start, verum_common::Maybe::Some(_));
                        let has_end = matches!(end, verum_common::Maybe::Some(_));
                        stack.push(Work::FinishRange { has_start, has_end });
                        if let verum_common::Maybe::Some(e) = end {
                            stack.push(Work::Visit(e));
                        }
                        if let verum_common::Maybe::Some(e) = start {
                            stack.push(Work::Visit(e));
                        }
                    }
                    ExprKind::Block(block) => {
                        if block.stmts.is_empty()
                            && let verum_common::Maybe::Some(tail) = &block.expr
                        {
                            stack.push(Work::Visit(tail));
                        } else {
                            values.push(opaque_var(node, "block"));
                        }
                    }
                    _ => values.push(opaque_var(node, "expr")),
                }
            }
            Work::FinishApp { arg_count } => {
                let mut args = List::with_capacity(arg_count);
                for _ in 0..arg_count {
                    args.push(values.pop().unwrap_or_else(|| EqTerm::Var("_".into())));
                }
                args.reverse();
                let func = values.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                values.push(EqTerm::App {
                    func: Box::new(func),
                    args,
                });
            }
            Work::FinishNamedApp { head, arg_count } => {
                let mut args = List::with_capacity(arg_count);
                for _ in 0..arg_count {
                    args.push(values.pop().unwrap_or_else(|| EqTerm::Var("_".into())));
                }
                args.reverse();
                values.push(EqTerm::App {
                    func: Box::new(EqTerm::Var(head)),
                    args,
                });
            }
            Work::FinishClosure { params } => {
                let mut acc = values.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                for param in params.into_iter().rev() {
                    acc = EqTerm::Lambda {
                        param,
                        body: Box::new(acc),
                    };
                }
                values.push(acc);
            }
            Work::FinishRange { has_start, has_end } => {
                let rhs = if has_end {
                    values.pop().unwrap_or_else(|| EqTerm::Var(Text::from("⊤")))
                } else {
                    EqTerm::Var(Text::from("⊤"))
                };
                let lhs = if has_start {
                    values.pop().unwrap_or_else(|| EqTerm::Var(Text::from("⊥")))
                } else {
                    EqTerm::Var(Text::from("⊥"))
                };
                values.push(EqTerm::App {
                    func: Box::new(EqTerm::Var(Text::from("range"))),
                    args: List::from_iter([lhs, rhs]),
                });
            }
        }
    }

    values.pop().unwrap_or_else(|| opaque_var(expr, "empty"))
}

/// Returns true when `term` contains a free occurrence of `target` (bounded).
pub fn eq_term_mentions_var(root: &EqTerm, target: &Text) -> bool {
    const MAX_NODES: usize = 256;
    let mut stack: List<&EqTerm> = List::from_single(root);
    let mut visited = 0usize;
    while let Some(node) = stack.pop() {
        visited += 1;
        if visited > MAX_NODES {
            return true;
        }
        match node {
            EqTerm::Var(name) if name == target => return true,
            EqTerm::App { func, args } => {
                for a in args.iter().rev() {
                    stack.push(a);
                }
                stack.push(func);
            }
            EqTerm::Lambda { param, body } => {
                if param != target {
                    stack.push(body);
                }
            }
            EqTerm::Proj { pair, .. } | EqTerm::Refl(pair) => stack.push(pair),
            EqTerm::J { proof, motive, base } => {
                stack.push(base);
                stack.push(motive);
                stack.push(proof);
            }
            EqTerm::Var(_) | EqTerm::Const(_) | EqTerm::Type(_) | EqTerm::Param { .. } => {}
        }
    }
    false
}

/// Returns true when an `EqTerm` was produced by the opaque fallback for an
/// unsupported expression shape (`block_...`, `expr_...`, `budget_...`).
pub fn is_opaque_eq_term(term: &EqTerm) -> bool {
    matches!(
        term,
        EqTerm::Var(name)
            if name.as_str().starts_with("block_")
                || name.as_str().starts_with("expr_")
                || name.as_str().starts_with("budget_")
                || name.as_str().starts_with("empty_")
    )
}

/// Apply an `EqTerm` function to a single argument, performing bounded
/// iterative beta-reduction and Σ/HoTT projection reduction.
pub fn beta_apply_eq_term(func: &EqTerm, arg: &EqTerm) -> EqTerm {
    simplify_eq_app(func.clone(), List::from_iter([arg.clone()]))
}

/// Simplify an `EqTerm::App { func, args }` node using bounded beta-reduction,
/// homotopy-fiber projection ι-reduction, and the HoTT `ap(f, a, a, refl(a))`
/// beta law.
pub fn simplify_eq_app(func: EqTerm, args: List<EqTerm>) -> EqTerm {
    // Single-step beta reduction: (λparam. body)(arg) => body[param := arg]
    if let EqTerm::Lambda { param, body } = &func
        && args.len() == 1
    {
        return subst_eq_term_iterative(body, param, &args[0]);
    }
    // Homotopy-fiber Σ-projection ι-reduction:
    // `fiber(f, b, point, path).point ≡ point`, `fiber(f, b, point, path).path ≡ path`.
    if args.len() == 1
        && let EqTerm::Var(field_op) = &func
        && let EqTerm::App {
            func: inner_fn,
            args: inner_args,
        } = &args[0]
        && matches!(inner_fn.as_ref(), EqTerm::Var(name) if name.as_str() == "fiber")
        && inner_args.len() == 4
    {
        match field_op.as_str() {
            "field:point" => return inner_args[2].clone(),
            "field:path" => return inner_args[3].clone(),
            _ => {}
        }
    }
    // HoTT beta-rule: ap(f, a, a, refl(a)) => refl(f(a))
    if matches!(&func, EqTerm::Var(name) if name.as_str() == "ap")
        && args.len() == 4
        && let Some(refl_inner) = match &args[3] {
            EqTerm::Refl(inner) => Some(inner.as_ref()),
            EqTerm::App {
                func: rf,
                args: rargs,
            } if matches!(rf.as_ref(), EqTerm::Var(n) if n.as_str() == "refl")
                && rargs.len() == 1 =>
            {
                Some(&rargs[0])
            }
            _ => None,
        }
        && crate::unify::Unifier::eq_terms_equal(&args[1], &args[2])
        && crate::unify::Unifier::eq_terms_equal(&args[1], refl_inner)
    {
        let applied = beta_apply_eq_term(&args[0], refl_inner);
        return EqTerm::App {
            func: Box::new(EqTerm::Var(Text::from("refl"))),
            args: List::from_single(applied),
        };
    }
    EqTerm::App {
        func: Box::new(func),
        args,
    }
}

fn subst_eq_term_iterative(root: &EqTerm, target: &Text, replacement: &EqTerm) -> EqTerm {
    const MAX_SUBST_NODES: usize = 2048;

    enum Step<'a> {
        Visit(&'a EqTerm),
        RebuildApp { arg_count: usize },
        RebuildLambda { param: Text },
        RebuildProj { component: crate::ty::ProjComponent },
        RebuildRefl,
        RebuildJ,
    }

    let mut stack: List<Step<'_>> = List::new();
    let mut out: List<EqTerm> = List::new();
    let mut visited = 0usize;
    stack.push(Step::Visit(root));

    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(node) => {
                visited += 1;
                if visited > MAX_SUBST_NODES {
                    out.push(node.clone());
                    continue;
                }
                match node {
                    EqTerm::Var(name) => {
                        if name == target {
                            out.push(replacement.clone());
                        } else {
                            out.push(node.clone());
                        }
                    }
                    EqTerm::Const(_) | EqTerm::Type(_) | EqTerm::Param { .. } => {
                        out.push(node.clone())
                    }
                    EqTerm::App { func, args } => {
                        stack.push(Step::RebuildApp {
                            arg_count: args.len(),
                        });
                        for a in args.iter().rev() {
                            stack.push(Step::Visit(a));
                        }
                        stack.push(Step::Visit(func));
                    }
                    EqTerm::Lambda { param, body } => {
                        if param == target {
                            // Shadowed binder: keep subtree untouched.
                            out.push(node.clone());
                        } else {
                            stack.push(Step::RebuildLambda {
                                param: param.clone(),
                            });
                            stack.push(Step::Visit(body));
                        }
                    }
                    EqTerm::Proj { pair, component } => {
                        stack.push(Step::RebuildProj {
                            component: *component,
                        });
                        stack.push(Step::Visit(pair));
                    }
                    EqTerm::Refl(inner) => {
                        stack.push(Step::RebuildRefl);
                        stack.push(Step::Visit(inner));
                    }
                    EqTerm::J {
                        proof,
                        motive,
                        base,
                    } => {
                        stack.push(Step::RebuildJ);
                        stack.push(Step::Visit(base));
                        stack.push(Step::Visit(motive));
                        stack.push(Step::Visit(proof));
                    }
                }
            }
            Step::RebuildApp { arg_count } => {
                let mut args = List::with_capacity(arg_count);
                for _ in 0..arg_count {
                    args.push(out.pop().unwrap_or_else(|| EqTerm::Var("_".into())));
                }
                args.reverse();
                let func = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                out.push(simplify_eq_app(func, args));
            }
            Step::RebuildLambda { param } => {
                let body = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                out.push(EqTerm::Lambda {
                    param,
                    body: Box::new(body),
                });
            }
            Step::RebuildProj { component } => {
                let pair = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                out.push(EqTerm::Proj {
                    pair: Box::new(pair),
                    component,
                });
            }
            Step::RebuildRefl => {
                let inner = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                out.push(EqTerm::Refl(Box::new(inner)));
            }
            Step::RebuildJ => {
                let base = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                let motive = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                let proof = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                out.push(EqTerm::J {
                    proof: Box::new(proof),
                    motive: Box::new(motive),
                    base: Box::new(base),
                });
            }
        }
    }

    out.pop().unwrap_or_else(|| root.clone())
}

fn literal_to_eq_term(lit: &Literal) -> EqTerm {
    match &lit.kind {
        LiteralKind::Int(n) => {
            if let Ok(v) = i64::try_from(n.value) {
                EqTerm::Const(EqConst::Int(v))
            } else {
                EqTerm::Const(EqConst::Named(Text::from(format!("{}", n.value))))
            }
        }
        LiteralKind::Bool(b) => EqTerm::Const(EqConst::Bool(*b)),
        LiteralKind::Float(f) => EqTerm::Const(EqConst::Named(Text::from(format!(
            "float:{:016x}",
            f.value.to_bits()
        )))),
        LiteralKind::Text(s) => {
            use verum_ast::literal::StringLit;
            let raw = match s {
                StringLit::Regular(t) | StringLit::MultiLine(t) => t.clone(),
            };
            EqTerm::Const(EqConst::Named(raw))
        }
        LiteralKind::Char(c) => EqTerm::Const(EqConst::Named(Text::from(c.to_string()))),
        _ => EqTerm::Const(EqConst::Named(Text::from(format!(
            "<lit#{:?}@{}..{}:{}>",
            std::mem::discriminant(&lit.kind),
            lit.span.start,
            lit.span.end,
            lit.span.file_id.raw()
        )))),
    }
}

fn path_to_eq_term(p: &Path) -> EqTerm {
    use verum_ast::ty::PathSegment;
    let mut buf = String::new();
    for (i, seg) in p.segments.iter().enumerate() {
        if i > 0 {
            buf.push('.');
        }
        match seg {
            PathSegment::Name(ident) => buf.push_str(ident.name.as_str()),
            PathSegment::SelfValue => buf.push_str("self"),
            _ => buf.push_str("<seg>"),
        }
    }
    EqTerm::Var(Text::from(buf))
}

fn pattern_binder_name(pat: &verum_ast::pattern::Pattern) -> Text {
    use verum_ast::pattern::PatternKind;
    match &pat.kind {
        PatternKind::Ident { name, .. } => name.name.clone(),
        _ => Text::from("_"),
    }
}

fn opaque_var(expr: &Expr, tag: &str) -> EqTerm {
    // Include source span identity so two distinct non-lowered expressions of
    // the same AST variant NEVER collide into an equal EqTerm (T2248).
    let kind_tag = std::mem::discriminant(&expr.kind);
    EqTerm::Var(Text::from(format!(
        "<{}#{:?}@{}..{}:{}>",
        tag,
        kind_tag,
        expr.span.start,
        expr.span.end,
        expr.span.file_id.raw()
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use verum_ast::span::Span;
    use verum_ast::ty::Ident;

    fn span() -> Span {
        Span::default()
    }

    fn ident(name: &str) -> Ident {
        Ident::new(name, span())
    }

    fn path_expr(name: &str) -> Expr {
        Expr {
            kind: ExprKind::Path(Path::single(ident(name))),
            span: span(),
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        }
    }

    fn int_expr(n: i128) -> Expr {
        Expr {
            kind: ExprKind::Literal(Literal::int(n, span())),
            span: span(),
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        }
    }

    #[test]
    fn path_lowers_to_var() {
        let term = expr_to_eq_term(&path_expr("zero"));
        assert!(matches!(term, EqTerm::Var(ref v) if v.as_str() == "zero"));
    }

    #[test]
    fn int_literal_lowers_to_const() {
        let term = expr_to_eq_term(&int_expr(42));
        assert!(matches!(term, EqTerm::Const(EqConst::Int(42))));
    }

    #[test]
    fn bool_literal_lowers_to_const() {
        let lit = Literal::new(LiteralKind::Bool(true), span());
        let e = Expr {
            kind: ExprKind::Literal(lit),
            span: span(),
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        };
        let term = expr_to_eq_term(&e);
        assert!(matches!(term, EqTerm::Const(EqConst::Bool(true))));
    }

    #[test]
    fn call_lowers_to_app() {
        let call = Expr {
            kind: ExprKind::Call {
                func: verum_common::Heap::new(path_expr("f")),
                type_args: List::new(),
                args: List::from_iter([path_expr("x"), path_expr("y")]),
            },
            span: span(),
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        };
        let term = expr_to_eq_term(&call);
        match term {
            EqTerm::App { func, args } => {
                assert!(matches!(*func, EqTerm::Var(_)));
                assert_eq!(args.len(), 2);
            }
            _ => panic!("expected App, got {:?}", term),
        }
    }

    #[test]
    fn round_trips_through_cubical_bridge() {
        // `transport(refl(A), x)` → translate via expr→eqterm,
        // then through the cubical bridge — should reduce to `x`.
        let refl_call = Expr {
            kind: ExprKind::Call {
                func: verum_common::Heap::new(path_expr("refl")),
                type_args: List::new(),
                args: List::from_iter([path_expr("A")]),
            },
            span: span(),
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        };
        let transport = Expr {
            kind: ExprKind::Call {
                func: verum_common::Heap::new(path_expr("transport")),
                type_args: List::new(),
                args: List::from_iter([refl_call, path_expr("x")]),
            },
            span: span(),
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        };
        let just_x = path_expr("x");

        // The bridge maps `refl` Apps into `Refl` cubical terms only
        // when the EqTerm shape is `Refl`. Our App-based lowering goes
        // through the `App { "refl", [A] }` opaque-fallback — which the
        // cubical_bridge recognises and reduces to Refl.
        let lhs_eq = expr_to_eq_term(&transport);
        let rhs_eq = expr_to_eq_term(&just_x);
        assert!(crate::cubical_bridge::definitionally_equal_cubical(
            &lhs_eq, &rhs_eq
        ));
    }

    #[test]
    fn paren_unwraps() {
        let inner = path_expr("y");
        let paren = Expr {
            kind: ExprKind::Paren(verum_common::Heap::new(inner.clone())),
            span: span(),
            ref_kind: None,
            check_eliminated: false,
            resolved_call_target: None,
        };
        assert_eq!(expr_to_eq_term(&paren), expr_to_eq_term(&inner));
    }
}
