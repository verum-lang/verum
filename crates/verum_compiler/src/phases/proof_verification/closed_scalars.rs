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

pub(crate) fn scalar(decl: &ConstDecl) -> Maybe<SmtExpr> {
    if !decl.generics.is_empty() {
        return None;
    }
    let (neg, expr) = match &decl.value.kind {
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => (true, &**expr),
        _ => (false, &decl.value),
    };
    let ExprKind::Literal(lit) = &expr.kind else {
        return None;
    };
    match (&decl.ty.kind, &lit.kind) {
        (TypeKind::Bool, LiteralKind::Bool(b)) if !neg => Some(SmtExpr::BoolConst(*b)),
        (TypeKind::Int, LiteralKind::Int(i)) if i.suffix.is_none() => {
            let value = if neg { i.value.checked_neg()? } else { i.value };
            Some(SmtExpr::IntConst(i64::try_from(value).ok()?))
        }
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
