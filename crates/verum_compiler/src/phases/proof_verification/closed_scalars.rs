//! Exact ground comparisons against declared scalar literals.
//! No arithmetic over Real is used to stand in for floating-point arithmetic.
use super::{Context, ProofGoal, Refutation, SolverStop, TheoremDecl};
use verum_ast::{
    BinOp, Expr, ExprKind, ItemKind, LiteralKind, Module, TypeKind, UnOp, decl::ConstDecl,
};
use verum_common::{List, Maybe, Text};
use verum_verification::SmtExpr;
use z3::{
    SatResult,
    ast::{Bool, Real},
};

fn fixed_int_bounds(ty: &verum_ast::Type) -> Option<(i128, i128)> {
    match &ty.kind {
        TypeKind::Int => Some((i64::MIN as i128, i64::MAX as i128)),
        TypeKind::Path(path) => match path.as_ident()?.as_str() {
            "Byte" | "UInt8" | "U8" => Some((0, u8::MAX as i128)),
            "UInt16" | "U16" => Some((0, u16::MAX as i128)),
            "UInt32" | "U32" => Some((0, u32::MAX as i128)),
            // Representable within signed 64-bit `SmtExpr::IntConst(i64)` without truncation.
            "UInt64" | "U64" | "USize" => Some((0, i64::MAX as i128)),
            "Int8" | "I8" => Some((i8::MIN as i128, i8::MAX as i128)),
            "Int16" | "I16" => Some((i16::MIN as i128, i16::MAX as i128)),
            "Int32" | "I32" => Some((i32::MIN as i128, i32::MAX as i128)),
            "Int64" | "I64" | "ISize" => Some((i64::MIN as i128, i64::MAX as i128)),
            _ => None,
        },
        _ => None,
    }
}

/// Evaluate a pure closed integer constant expression (literals + bounded
/// arithmetic/shift/bitwise ops with no identifiers or calls) in exact i128.
fn const_eval_int(expr: &Expr, depth: usize) -> Option<i128> {
    if depth >= 16 {
        return None;
    }
    let next = depth + 1;
    match &expr.kind {
        ExprKind::Paren(inner) => const_eval_int(inner, next),
        ExprKind::Literal(lit) => match &lit.kind {
            LiteralKind::Int(i) => Some(i.value),
            _ => None,
        },
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => const_eval_int(inner, next)?.checked_neg(),
        ExprKind::Binary { op, left, right } => {
            let l = const_eval_int(left, next)?;
            let r = const_eval_int(right, next)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Shl => {
                    let shift = u32::try_from(r).ok()?;
                    if shift >= 63 || l < 0 {
                        return None;
                    }
                    l.checked_shl(shift)
                }
                BinOp::Shr => {
                    let shift = u32::try_from(r).ok()?;
                    if shift >= 63 {
                        return None;
                    }
                    l.checked_shr(shift)
                }
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                BinOp::BitXor => Some(l ^ r),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) fn scalar(decl: &ConstDecl) -> Maybe<SmtExpr> {
    if !decl.generics.is_empty() {
        return None;
    }
    let mut inner: &Expr = &decl.value;
    while let ExprKind::Paren(e) = &inner.kind {
        inner = e;
    }
    // Unwrap an explicit cast whose target type matches `decl.ty` (e.g. `0x00 as Byte`),
    // preserving exact target bounds checking below.
    let unwrapped_cast = match &inner.kind {
        ExprKind::Cast { expr, ty } if fixed_int_bounds(ty) == fixed_int_bounds(&decl.ty) => {
            let mut e = expr.as_ref();
            while let ExprKind::Paren(p) = &e.kind {
                e = p;
            }
            e
        }
        _ => inner,
    };
    if let Some((lo, hi)) = fixed_int_bounds(&decl.ty)
        && let Some(value) = const_eval_int(unwrapped_cast, 0)
        && value >= lo
        && value <= hi
    {
        return Some(SmtExpr::IntConst(i64::try_from(value).ok()?));
    }
    let (neg, expr) = match &unwrapped_cast.kind {
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => (true, &**expr),
        _ => (false, unwrapped_cast),
    };
    let ExprKind::Literal(lit) = &expr.kind else {
        return None;
    };
    match (&decl.ty.kind, &lit.kind) {
        (TypeKind::Bool, LiteralKind::Bool(b)) if !neg => Some(SmtExpr::BoolConst(*b)),
        (TypeKind::Float, LiteralKind::Float(f)) if f.value.is_finite() && f.suffix.is_none() => {
            Some(SmtExpr::RealConst(if neg { -f.value } else { f.value }))
        }
        _ => None,
    }
}

// Only directly declared, uniquely resolved, non-generic Float literals can
// enter this proof. A comparison against a computed approximation, a parameter,
// a mounted declaration, or a rounded arithmetic expression needs another rule.
fn operand(expr: &Expr, module: &Module, inputs: &mut List<Text>) -> Maybe<Real> {
    let value = match &expr.kind {
        ExprKind::Path(path) => {
            let name = path.as_ident()?.as_str();
            let mut matching = module.items.iter().filter_map(|item| match &item.kind {
                ItemKind::Const(decl) if decl.name.as_str() == name => Some((item, decl)),
                _ => None,
            });
            let (item, decl) = matching.next()?;
            if matching.next().is_some() || !item.attributes.is_empty() {
                return None;
            }
            let SmtExpr::RealConst(x) = scalar(decl)? else {
                return None;
            };
            let binding = Text::from(format!("{name} = {x}"));
            if !inputs.contains(&binding) {
                inputs.push(binding)
            }
            x
        }
        ExprKind::Literal(lit) => {
            let LiteralKind::Float(f) = &lit.kind else {
                return None;
            };
            if f.suffix.is_some() {
                return None;
            }
            f.value
        }
        _ => return None,
    };
    verum_smt::translate::exact_real(value).ok()
}

pub(super) fn check(
    context: &Context,
    stats: &Context,
    theorem: &TheoremDecl,
    goal: &ProofGoal,
    module: &Module,
) -> Maybe<Result<(), Refutation>> {
    if !theorem.params.is_empty()
        || !theorem.generics.is_empty()
        || !theorem.requires.is_empty()
        || !goal.hypotheses.is_empty()
        || theorem.return_type.is_some()
        || theorem.generic_where_clause.is_some()
        || theorem.meta_where_clause.is_some()
        || &goal.goal != theorem.proposition.as_ref()
        || !matches!(theorem.ensures.as_slice(), [only] if only == theorem.proposition.as_ref())
    {
        return None;
    }
    let mut inputs = List::new();
    let mut pending = List::new();
    let mut comparisons = List::new();
    pending.push(&goal.goal);
    while let Some(expr) = pending.pop() {
        let ExprKind::Binary { op, left, right } = &expr.kind else {
            return None;
        };
        if *op == BinOp::And {
            pending.push(right);
            pending.push(left);
            continue;
        }
        if comparisons.len() >= 128 {
            return None;
        }
        let lhs = operand(left, module, &mut inputs)?;
        let rhs = operand(right, module, &mut inputs)?;
        comparisons.push(match op {
            BinOp::Lt => lhs.lt(&rhs),
            BinOp::Le => lhs.le(&rhs),
            BinOp::Gt => lhs.gt(&rhs),
            BinOp::Ge => lhs.ge(&rhs),
            BinOp::Eq => lhs.eq(&rhs),
            BinOp::Ne => lhs.eq(&rhs).not(),
            _ => return None,
        });
    }
    if inputs.is_empty() || comparisons.is_empty() {
        return None;
    }
    let solver = match context.solver() {
        Ok(solver) => solver,
        Err(error) => {
            return Some(Err(Refutation::Stopped(SolverStop::Unknown(
                format!("Z3 parameters: {error}").into(),
            ))));
        }
    };
    solver.assert(Bool::and(comparisons.as_slice()).not());
    Some(
        match stats.check_theory(&solver, verum_smt::routing_stats::TheoryClass::LinearReal) {
            SatResult::Unsat => Ok(()),
            SatResult::Sat => Err(Refutation::Counterexample(
                format!(
                    "declared values violate the comparison ({})",
                    inputs.join(", ")
                )
                .into(),
            )),
            SatResult::Unknown => Err(Refutation::Stopped(SolverStop::from_z3(
                solver.get_reason_unknown().as_deref(),
            ))),
        },
    )
}
