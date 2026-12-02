//! Deferred checks for selected protocol results returned by an owning closure.
use super::{MAX_SOURCE_CALL_STEPS, TypeChecker, forwarded_parameter_index};
use crate::context::{ReturnedValue, ReturnedValueNode};
use crate::core_metadata::ReceiverKind;
use crate::type_registry::BoundMember;
use crate::{Type, TypeError};
use verum_ast::{ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, PatternKind, Span};
use verum_common::{List, Set, Shared, Text};

/// Identify calls whose result becomes the return value of a move closure
/// over a named input. Syntax locates candidates. The selected method and the
/// diagnosed escaping loan are independently checked in the declaring scope.
pub(super) fn captured_result_calls(function: &FunctionDecl) -> List<(usize, Span)> {
    let value = match function.body.as_ref() {
        Some(FunctionBody::Block(block)) if block.stmts.is_empty() => block.expr.as_deref(),
        Some(FunctionBody::Expr(value)) => Some(value),
        _ => None,
    };
    let Some(value) = value else {
        return List::new();
    };
    let mut pending = List::from_single((value, None));
    let mut calls = List::new();
    let mut remaining = MAX_SOURCE_CALL_STEPS;
    while let Some((value, closure)) = pending.pop() {
        let Some(next) = remaining.checked_sub(1) else {
            return List::new();
        };
        remaining = next;
        if pending.len() > remaining {
            return List::new();
        }
        match &value.kind {
            ExprKind::Block(block) if block.stmts.is_empty() => {
                if let Some(tail) = block.expr.as_deref() {
                    pending.push((tail, closure));
                }
            }
            ExprKind::Paren(inner) => pending.push((inner.as_ref(), closure)),
            ExprKind::Tuple(items) if items.len() <= remaining => {
                pending.extend(items.iter().map(|item| (item, closure)));
            }
            ExprKind::Record {
                fields, base: None, ..
            } if fields.len() <= remaining => {
                pending.extend(
                    fields
                        .iter()
                        .filter_map(|field| field.value.as_ref())
                        .map(|field| (field, closure)),
                );
            }
            ExprKind::Closure {
                move_: true,
                async_: false,
                contexts,
                params,
                body,
                ..
            } if closure.is_none() && contexts.is_empty() => {
                pending.push((body.as_ref(), Some(params.as_slice())));
            }
            ExprKind::MethodCall {
                receiver,
                args,
                type_args,
                ..
            } if args.is_empty() && type_args.is_empty() => {
                let Some(parameters) = closure else { continue };
                let Some(next) =
                    remaining.checked_sub(function.params.len().saturating_add(parameters.len()))
                else {
                    return List::new();
                };
                remaining = next;
                let Some(index) = forwarded_parameter_index(function, receiver) else {
                    continue;
                };
                let FunctionParamKind::Regular { pattern, ty, .. } = &function.params[index].kind
                else {
                    continue;
                };
                let PatternKind::Ident { name, .. } = &pattern.kind else {
                    continue;
                };
                if !matches!(ty.kind, verum_ast::TypeKind::Path(_)) {
                    continue;
                }
                if parameters
                    .iter()
                    .all(|parameter| match &parameter.pattern.kind {
                        PatternKind::Ident {
                            name: inner,
                            subpattern: None,
                            ..
                        } => inner.name != name.name,
                        PatternKind::Wildcard => true,
                        _ => false,
                    })
                {
                    calls.push((index, value.span));
                }
            }
            _ => {}
        }
    }
    calls
}

/// Only an address of an inline receiver field in the returned aggregate
/// proves a loan of the receiver slot here. Reading a reference field copies
/// its stored loan. An unrelated local in the derivation is not a return.
fn returns_receiver_field_address(
    checker: &TypeChecker,
    body: &ReturnedValue,
    receiver: &Type,
    span: Span,
) -> bool {
    if !body.writes.is_empty() {
        return false;
    }
    let receiver = Type::Reference {
        mutable: false,
        inner: Box::new(receiver.clone()),
    };
    let mut pending = List::from_single(body.result);
    let mut visited = Set::new();
    while let Some(index) = pending.pop() {
        if !visited.insert(index) {
            continue;
        }
        match body.nodes.get(index) {
            Some(ReturnedValueNode::BorrowedField {
                input,
                fields,
                mutable: false,
            }) if matches!(body.nodes.get(*input), Some(ReturnedValueNode::Receiver))
                && checker
                    .borrowed_input_field_type(&receiver, false, fields, span)
                    .is_some() =>
            {
                return true;
            }
            Some(ReturnedValueNode::Record { fields, .. }) => {
                pending.extend(fields.iter().map(|(_, input)| *input));
            }
            Some(ReturnedValueNode::Variant { fields, .. } | ReturnedValueNode::Tuple(fields)) => {
                pending.extend(fields.iter().copied());
            }
            Some(ReturnedValueNode::Choice { arms, .. }) => pending.extend(arms.iter().copied()),
            _ => {}
        }
    }
    false
}

impl TypeChecker {
    pub(crate) fn returns_captured_protocol_call(function: &FunctionDecl) -> bool {
        !captured_result_calls(function).is_empty()
    }

    /// When a generic declaration diagnoses a return from closure storage,
    /// verify that exact selected member on the caller's concrete input.
    pub(super) fn check_captured_receiver_results(
        &self,
        declaration: &FunctionDecl,
        arguments: &[Type],
        calls: &[(usize, Span)],
        checker: &mut TypeChecker,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
        remaining: &mut usize,
        site: Span,
    ) -> crate::Result<()> {
        let errors = checker
            .check_function(declaration)
            .err()
            .into_iter()
            .chain(checker.take_deferred_errors())
            .collect::<List<_>>();
        for &(index, span) in calls {
            let Some(BoundMember {
                receiver,
                protocol,
                name,
                arguments: protocol_args,
                kind,
                ..
            }) = checker.type_registry.bound_member(span)
            else {
                continue;
            };
            if *kind != ReceiverKind::SelfRef || !protocol_args.is_empty() {
                continue;
            }
            let FunctionParamKind::Regular { pattern, .. } = &declaration.params[index].kind else {
                continue;
            };
            let PatternKind::Ident { name: input, .. } = &pattern.kind else {
                continue;
            };
            if !errors
                .iter()
                .chain(checker.diagnostic_sources())
                .any(|error| {
                    matches!(error, TypeError::DanglingReference {var, ref_span, ..}
                if var == &input.name && *ref_span == span)
                })
            {
                continue;
            }
            let Some(formal) = checker
                .type_registry
                .lookup_var(declaration.params[index].span, &input.name)
            else {
                continue;
            };
            if !matches!(formal, Type::Var(_)) || !checker.types_equivalent(formal, receiver) {
                continue;
            }
            let Some(actual) = arguments.get(index) else {
                continue;
            };
            if !self.carries_stored_loan(actual) {
                continue;
            }
            if let Some(body) =
                self.checked_shared_method_result(actual, protocol, name, graph, remaining)
                && returns_receiver_field_address(self, &body, actual, site)
            {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: format!("result of {protocol}.{name} for {actual} borrows captured receiver `{}`, which does not live long enough", input.name).into(),
                    span: site,
                });
            }
        }
        Ok(())
    }

    pub(in crate::infer) fn checked_shared_method_result(
        &self,
        actual: &Type,
        protocol: &Text,
        name: &Text,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
        remaining: &mut usize,
    ) -> Option<Shared<ReturnedValue>> {
        let (owner, block, index) = {
            let protocols = self.protocol_checker.read();
            let (implementation, _) = protocols.find_impl_for_instantiation(
                actual,
                &Self::text_to_path(protocol),
                &[],
            )?;
            protocols.method_source_for_implementation(implementation, name)?
        };
        let module = self.callable_source_module(&owner)?;
        *remaining =
            remaining.checked_sub(module.module().items.len().checked_add(block.items.len())?)?;
        let verum_ast::decl::ImplItemKind::Function(method) = &block.items.get(index)?.kind else {
            return None;
        };
        if !method.generics.is_empty()
            || method.params.len() != 1
            || !matches!(method.params[0].kind, FunctionParamKind::SelfRef)
        {
            return None;
        }
        let mut checker = self.prepare_callable_evidence(&owner, module.module(), graph)?;
        checker.check_selected_impl_member(&block, method).ok()?;
        if !checker.take_deferred_errors().is_empty()
            || !checker.diagnostic_sources().is_empty()
            || checker.diagnostics().iter().any(|error| error.is_error())
        {
            return None;
        }
        crate::infer::returned_values::returned_value(&checker, method)
    }
}
