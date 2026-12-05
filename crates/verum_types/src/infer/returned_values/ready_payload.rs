use super::retained_factory::own_field;
use super::{TypeChecker, is_empty_source_variant, unparen};
use crate::infer::callable_properties::{MAX_SOURCE_CALL_STEPS, has_explicit_source_semantics};
use crate::ty::Type;
use verum_ast::{
    BinOp, Expr, ExprKind, FunctionBody, FunctionParamKind, PatternKind, StmtKind, UnOp,
};
use verum_common::{Shared, Text};

fn binding(expr: &Expr) -> Option<&Text> {
    let ExprKind::Path(path) = &unparen(expr).kind else {
        return None;
    };
    Some(&path.as_ident()?.name)
}

pub(super) fn exchanged_field<'a>(
    checker: &TypeChecker,
    call: &'a Expr,
) -> Option<(&'a Text, &'a Expr)> {
    let ExprKind::Call { args, .. } = &unparen(call).kind else {
        return None;
    };
    let (destination, Some(incoming)) = checker.exchange_parameters(call.span)? else {
        return None;
    };
    if args.len() != 2 || checker.deref_adjustments.contains_key(&call.span) {
        return None;
    }
    let slot = args.get(destination)?;
    let ExprKind::Unary {
        op: UnOp::RefMut,
        expr: field,
    } = &unparen(slot).kind
    else {
        return None;
    };
    if checker.deref_adjustments.contains_key(&slot.span) {
        return None;
    }
    Some((own_field(checker, field)?, args.get(incoming)?))
}

impl TypeChecker {
    /// The selected method temporarily takes a field, gives the old value to
    /// an ordinary function by value, and distributes its two owned results.
    /// The function receives no address of the polling frame or its Context.
    /// Its own source check still has to reject a loan of its local storage.
    pub(in crate::infer) fn selected_ready_receiver_payload(
        &mut self,
        call: &Expr,
        subject: &Type,
        output: &Type,
    ) -> bool {
        self.detached_state_transfer(call, subject, output)
            .is_some()
    }

    fn detached_state_transfer(
        &mut self,
        call: &Expr,
        subject: &Type,
        output: &Type,
    ) -> Option<()> {
        let (_, declaration) = self.type_registry.callable_declaration(call.span)?;
        let [receiver] = declaration.params.as_slice() else {
            return None;
        };
        if !matches!(receiver.kind, FunctionParamKind::SelfRefMut)
            || !declaration.generics.is_empty()
            || !has_explicit_source_semantics(declaration)
        {
            return None;
        }
        let Type::Reference {
            mutable: true,
            inner,
        } = self.type_registry.declared_receiver(call.span)?
        else {
            return None;
        };
        if self.conversion_nominal_head(inner)?.0 != self.conversion_nominal_head(subject)?.0 {
            return None;
        }
        let Type::Function {
            params,
            return_type,
            contexts,
            ..
        } = self.type_registry.lookup_call_target(call.span)?
        else {
            return None;
        };
        if !params.is_empty()
            || contexts.as_ref().is_some_and(|scope| !scope.is_empty())
            || self.conversion_nominal_head(return_type)?.0
                != self.conversion_nominal_head(output)?.0
        {
            return None;
        }
        let FunctionBody::Block(body) = declaration.body.as_ref()? else {
            return None;
        };
        let [split, restore] = body.stmts.as_slice() else {
            return None;
        };
        let result = body.expr.as_deref()?;
        let result_binding = binding(result)?;
        let StmtKind::Let {
            pattern,
            ty: None,
            value: Some(step),
        } = &split.kind
        else {
            return None;
        };
        let PatternKind::Record {
            fields,
            rest: false,
            ..
        } = &pattern.kind
        else {
            return None;
        };
        let [first, second] = fields.as_slice() else {
            return None;
        };
        if first.name.name == second.name.name
            || first.pattern.is_some()
            || second.pattern.is_some()
            || !split.attributes.is_empty()
            || !restore.attributes.is_empty()
        {
            return None;
        }
        let graph = Shared::new(parking_lot::RwLock::new(
            self.module_registry.read().clone(),
        ));
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let checker = self.checked_projection_owner(call.span, &graph, &mut remaining, false)?;
        let (slot, saved) = match &restore.kind {
            StmtKind::Let {
                pattern,
                ty: None,
                value: Some(exchange),
            } => {
                let PatternKind::Ident {
                    name,
                    by_ref: false,
                    subpattern: None,
                    ..
                } = &pattern.kind
                else {
                    return None;
                };
                if name.name == first.name.name || name.name == second.name.name {
                    return None;
                }
                exchanged_field(&checker, exchange)?
            }
            StmtKind::Expr { expr: store, .. } => {
                let ExprKind::Binary {
                    op: BinOp::Assign,
                    left,
                    right,
                } = &unparen(store).kind
                else {
                    return None;
                };
                (own_field(&checker, left)?, &**right)
            }
            _ => return None,
        };
        let saved = binding(saved)?;
        if !((&first.name.name == saved && &second.name.name == result_binding)
            || (&second.name.name == saved && &first.name.name == result_binding))
            || saved == result_binding
        {
            return None;
        }

        let state = self.resolve_to_record_type(subject)?;
        if state.len() != 1 || !state.contains_key(slot) {
            return None;
        }
        let ExprKind::Call { func, args, .. } = &unparen(step).kind else {
            return None;
        };
        if !matches!(unparen(func).kind, ExprKind::Path(_)) {
            return None;
        }
        let [exchange] = args.as_slice() else {
            return None;
        };
        let (taken, empty) = exchanged_field(&checker, exchange)?;
        if taken != slot {
            return None;
        }
        let Type::Function {
            params,
            return_type: progress,
            contexts,
            ..
        } = checker.type_registry.explicit_input_target(step.span)?
        else {
            return None;
        };
        let [previous] = params.as_slice() else {
            return None;
        };
        if checker.is_reference_type(previous)
            || contexts.as_ref().is_some_and(|scope| !scope.is_empty())
            || !is_empty_source_variant(&checker, empty, previous)
        {
            return None;
        }
        let fields = checker.resolve_to_record_type(progress)?;
        let restored = checker
            .unifier
            .try_apply(fields.get(saved)?, step.span)
            .ok()?;
        let previous = checker.unifier.try_apply(previous, step.span).ok()?;
        let carried = checker
            .unifier
            .try_apply(fields.get(result_binding)?, result.span)
            .ok()?;
        let returned = checker
            .unifier
            .try_apply(checker.type_registry.lookup_expr(result.span)?, result.span)
            .ok()?;
        if fields.len() != 2
            || !checker.types_equivalent(&restored, &previous)
            || !checker.types_equivalent(&carried, &returned)
        {
            return None;
        }

        checker
            .selected_free_body_is_checked(step.span, &graph, &mut remaining)
            .then_some(())
    }
}
