use super::{MAX_SOURCE_CALL_STEPS, direct_intrinsic_body, has_explicit_source_semantics};
use crate::infer::{TypeChecker, write_places::unparen};
use crate::ty::Type;
use verum_ast::{
    Expr, ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, Pattern, PatternKind, StmtKind,
    UnOp,
};
use verum_common::{List, Text};
use verum_vbc::intrinsics::registry::{CodegenStrategy, InlineSequenceId};

fn immutable_name(pattern: &Pattern) -> Option<&Text> {
    match &pattern.kind {
        PatternKind::Ident {
            name,
            mutable: false,
            by_ref: false,
            subpattern: None,
        } => Some(&name.name),
        _ => None,
    }
}

/// A checked argument or guard may perform work, but must not return an
/// alternate result from the enclosing function or introduce a binding.
fn ordinary_expression(root: &Expr, remaining: &mut usize) -> bool {
    let mut pending = List::new();
    pending.push(root);
    while let Some(expr) = pending.pop() {
        if pending.len() >= *remaining {
            return false;
        }
        *remaining -= 1;
        match &expr.kind {
            ExprKind::Literal(_) | ExprKind::Path(_) => {}
            ExprKind::Paren(inner)
            | ExprKind::Unary { expr: inner, .. }
            | ExprKind::Cast { expr: inner, .. } => pending.push(inner),
            ExprKind::Binary { left, right, .. } => {
                pending.push(left);
                pending.push(right);
            }
            ExprKind::Call {
                func,
                args,
                type_args,
            } if type_args.is_empty() => {
                if args.len() >= remaining.saturating_sub(pending.len()) {
                    return false;
                }
                pending.push(func);
                pending.extend(args.iter());
            }
            ExprKind::MethodCall {
                receiver,
                args,
                type_args,
                ..
            } if type_args.is_empty() => {
                if args.len() >= remaining.saturating_sub(pending.len()) {
                    return false;
                }
                pending.push(receiver);
                pending.extend(args.iter());
            }
            _ => return false,
        }
    }
    true
}

fn direct_split(function: &FunctionDecl) -> bool {
    let mut remaining = MAX_SOURCE_CALL_STEPS;
    has_explicit_source_semantics(function)
        && direct_intrinsic_body(function).is_some_and(|(op, args)| {
            op.name == "slice_split_at_mut"
                && matches!(
                    op.strategy,
                    CodegenStrategy::InlineSequence(InlineSequenceId::SliceSplitAt)
                )
                && args
                    .iter()
                    .all(|arg| ordinary_expression(arg, &mut remaining))
        })
}

impl TypeChecker {
    /// Certify the selected producer, including a checked wrapper whose only
    /// normal return is the selected split. A tuple signature cannot certify
    /// any relationship between the result places on its own.
    fn selected_slice_split(&self, value: &Expr) -> Option<()> {
        let value = unparen(value);
        if !matches!(
            value.kind,
            ExprKind::Call { .. } | ExprKind::MethodCall { .. }
        ) {
            return None;
        }
        let (owner, function) = self.type_registry.callable_declaration(value.span)?;
        if direct_split(function) {
            return Some(());
        }
        if !has_explicit_source_semantics(function) {
            return None;
        }
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let tail = match function.body.as_ref()? {
            FunctionBody::Expr(expr) => expr,
            FunctionBody::Block(block) => {
                if !block.stmts.iter().all(|stmt| stmt.attributes.is_empty()
                    && matches!(&stmt.kind, StmtKind::Expr { expr, .. } if ordinary_expression(expr, &mut remaining)))
                {
                    return None;
                }
                block.expr.as_deref()?
            }
        };
        let tail = unparen(tail);
        let ExprKind::Call {
            func,
            args,
            type_args,
        } = &tail.kind
        else {
            return None;
        };
        if !type_args.is_empty()
            || args.len() != 2
            || !args
                .iter()
                .all(|arg| ordinary_expression(arg, &mut remaining))
        {
            return None;
        }
        let ExprKind::Path(path) = &unparen(func).kind else {
            return None;
        };
        let name = &path.as_ident()?.name;
        if let Some((_, leaf)) = self.type_registry.callable_declaration(tail.span) {
            return direct_split(leaf).then_some(());
        }
        // Without typed sites, resolve an unshadowed lexical function mount in
        // the producing declaration's own module. A callable argument is opaque.
        for param in &function.params {
            if let FunctionParamKind::Regular { pattern, .. } = &param.kind
                && immutable_name(pattern)? == name
            {
                return None;
            }
        }
        let (_, leaf) = self.source_function_for_properties(owner, name)?;
        direct_split(leaf.declaration()).then_some(())
    }

    pub(in crate::infer) fn record_split_slice_bindings(
        &mut self,
        pattern: &Pattern,
        value: &Expr,
        ty: &Type,
    ) {
        let PatternKind::Tuple(items) = &pattern.kind else {
            return;
        };
        let [left, right] = items.as_slice() else {
            return;
        };
        let (Some(left), Some(right)) = (immutable_name(left), immutable_name(right)) else {
            return;
        };
        let Type::Tuple(types) = ty else { return };
        let [a, b] = types.as_slice() else { return };
        if a == b
            && matches!(a, Type::Reference { mutable: true, inner } if matches!(inner.as_ref(), Type::Slice { .. }))
            && self.selected_slice_split(value).is_some()
        {
            self.ctx.env.pair_split_slices(left, right);
        }
    }

    /// Only the immediate element storage lies in the certified half. A
    /// pointer stored in that element may still point anywhere.
    pub(in crate::infer) fn split_slice_operand(
        &mut self,
        arg: &Expr,
        formal: Option<&Type>,
        observed: Option<&Type>,
    ) -> Option<(u64, u64)> {
        let arg = unparen(arg);
        let place = match &arg.kind {
            ExprKind::Path(_) => arg,
            ExprKind::Unary {
                op: UnOp::Ref | UnOp::RefMut | UnOp::RefChecked | UnOp::RefCheckedMut,
                expr,
            } => {
                let element = unparen(expr);
                let ExprKind::Index { expr: base, .. } = &element.kind else {
                    return None;
                };
                if self.deref_adjustments.contains_key(&element.span) {
                    return None;
                }
                base
            }
            _ => return None,
        };
        let ExprKind::Path(path) = &unparen(place).kind else {
            return None;
        };
        let half = self.ctx.env.split_slice_identity(&path.as_ident()?.name)?;
        (!self.deref_adjustments.contains_key(&arg.span)
            && self.types_equivalent(observed?, &self.unifier.apply(formal?)))
        .then_some(half)
    }
}
