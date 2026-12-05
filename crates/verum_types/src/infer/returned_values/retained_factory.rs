use super::{ReceiverProjection, TypeChecker, unparen, variant_constructor};
use crate::infer::callable_properties::{MAX_SOURCE_CALL_STEPS, has_explicit_source_semantics};
use crate::ty::Type;
use verum_ast::{
    Expr, ExprKind, FunctionBody, FunctionParamKind, LiteralKind, PathSegment, PatternKind, Span,
};
use verum_common::{List, Map, Shared, Text};

pub(super) fn own_field<'a>(checker: &TypeChecker, expr: &'a Expr) -> Option<&'a Text> {
    let ExprKind::Field {
        expr: receiver,
        field,
    } = &unparen(expr).kind
    else {
        return None;
    };
    let ExprKind::Path(path) = &unparen(receiver).kind else {
        return None;
    };
    if !matches!(path.segments.as_slice(), [PathSegment::SelfValue])
        || checker.deref_adjustments.contains_key(&receiver.span)
        || checker.deref_adjustments.contains_key(&expr.span)
    {
        return None;
    }
    Some(&field.name)
}

impl TypeChecker {
    /// A synchronous constructor can move its arguments into a new record
    /// and retain an owning handle from its shared receiver. The handle can
    /// carry the receiver's stored loans without borrowing the receiver slot.
    pub(in crate::infer) fn constructs_from_retained_receiver(
        &self,
        site: Span,
        args: &[Expr],
    ) -> Option<Type> {
        if args.is_empty() || self.source_type_registration.checking_callable_evidence {
            return None;
        }
        let (_, method) = self.type_registry.callable_declaration(site)?;
        if !has_explicit_source_semantics(method)
            || !matches!(method.params.first()?.kind, FunctionParamKind::SelfRef)
        {
            return None;
        }
        let FunctionBody::Block(block) = method.body.as_ref()? else {
            return None;
        };
        let result = block.expr.as_deref()?;
        if !block.stmts.is_empty()
            || !matches!(unparen(result).kind, ExprKind::Record { base: None, .. })
        {
            return None;
        }
        let Type::Reference {
            mutable: false,
            inner,
        } = self.type_registry.declared_receiver(site)?
        else {
            return None;
        };
        let Type::Function {
            params, contexts, ..
        } = self.type_registry.lookup_call_target(site)?
        else {
            return None;
        };
        if args.len() != params.len()
            || method.params.len() != params.len() + 1
            || contexts.as_ref().is_some_and(|scope| !scope.is_empty())
        {
            return None;
        }
        let mut inputs = Map::new();
        for (index, ((input, actual), declared)) in params
            .iter()
            .zip(args)
            .zip(method.params.iter().skip(1))
            .enumerate()
        {
            if self.deref_adjustments.contains_key(&actual.span)
                || !self.types_equivalent(
                    &self.unifier.apply(input),
                    &self.observed_operand_type(actual)?,
                )
            {
                return None;
            }
            let FunctionParamKind::Regular {
                pattern,
                default_value: None,
                ..
            } = &declared.kind
            else {
                return None;
            };
            let PatternKind::Ident {
                name,
                by_ref: false,
                subpattern: None,
                ..
            } = &pattern.kind
            else {
                return None;
            };
            if inputs.insert(name.name.clone(), index).is_some() {
                return None;
            }
        }
        let graph = Shared::new(parking_lot::RwLock::new(
            self.module_registry.read().clone(),
        ));
        let mut budget = MAX_SOURCE_CALL_STEPS;
        let mut checker = self.checked_projection_owner(site, &graph, &mut budget, false)?;
        let mut work = List::from_single((result, false));
        let mut retained = false;
        let mut moved = List::from_iter(inputs.values().map(|_| false));
        let mut move_input = |name: &Text| {
            let used = moved.get_mut(*inputs.get(name)?)?;
            (!std::mem::replace(used, true)).then_some(())
        };
        while let Some((expression, closed)) = work.pop() {
            budget = budget.checked_sub(1)?;
            if work.len() > budget || checker.deref_adjustments.contains_key(&expression.span) {
                return None;
            }
            let value = unparen(expression);
            match &value.kind {
                ExprKind::Literal(literal)
                    if matches!(
                        literal.kind,
                        LiteralKind::Bool(_)
                            | LiteralKind::Int(_)
                            | LiteralKind::Float(_)
                            | LiteralKind::Char(_)
                            | LiteralKind::Text(_)
                    ) => {}
                ExprKind::Path(path) if !closed => move_input(&path.as_ident()?.name)?,
                ExprKind::Record {
                    fields, base: None, ..
                } => {
                    let record = checker
                        .resolve_to_record_type(checker.type_registry.lookup_expr(value.span)?)?;
                    if fields.len() > budget || fields.len() != record.len() {
                        return None;
                    }
                    for field in fields {
                        if !field.attributes.is_empty()
                            || !record.contains_key(&field.name.name)
                            || checker.deref_adjustments.contains_key(&field.span)
                            || checker.deref_adjustments.contains_key(&field.name.span)
                        {
                            return None;
                        }
                        if let Some(value) = &field.value {
                            work.push((value, closed));
                        } else if closed {
                            return None;
                        } else {
                            move_input(&field.name.name)?;
                        }
                    }
                }
                ExprKind::MethodCall {
                    receiver,
                    method,
                    args,
                    type_args,
                } if type_args.is_empty() => {
                    if args.len() > budget {
                        return None;
                    }
                    if checker
                        .type_registry
                        .callable_declaration(value.span)
                        .is_none()
                        && variant_constructor(
                            &checker,
                            receiver,
                            &method.name,
                            args.len(),
                            &inputs,
                        )
                        .is_some()
                    {
                        work.extend(args.iter().map(|arg| (arg, closed)));
                    } else if !closed
                        && args.is_empty()
                        && own_field(&checker, receiver).is_some()
                        && checker
                            .forwarded_receiver_field(value.span, ReceiverProjection::RetainedValue)
                            .is_some_and(|fields| fields.is_empty())
                    {
                        retained = true;
                    } else {
                        // A selected static constructor receives only closed,
                        // owned operands. Its code has no address in this frame.
                        let ExprKind::Path(path) = &unparen(receiver).kind else {
                            return None;
                        };
                        let name = &path.as_ident()?.name;
                        if inputs.contains_key(name)
                            || checker.ctx.env.is_bound_value(name)
                            || checker
                                .type_registry
                                .declared_receiver(value.span)
                                .is_some()
                        {
                            return None;
                        }
                        let (_, declaration) =
                            checker.type_registry.callable_declaration(value.span)?;
                        let Type::Function {
                            params, contexts, ..
                        } = checker.type_registry.explicit_input_target(value.span)?
                        else {
                            return None;
                        };
                        if !has_explicit_source_semantics(declaration)
                            || params.len() != args.len()
                            || params.iter().any(|ty| checker.is_reference_type(ty))
                            || contexts.as_ref().is_some_and(|scope| !scope.is_empty())
                        {
                            return None;
                        }
                        checker.checked_projection_owner(value.span, &graph, &mut budget, false)?;
                        work.extend(args.iter().map(|arg| (arg, true)));
                    }
                }
                _ => return None,
            }
        }
        (retained && moved.iter().all(|used| *used)).then(|| self.unifier.apply(inner))
    }
}
