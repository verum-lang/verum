//! A consuming default can return a loan already held by its input. When the
//! body returns the result of a borrowed sibling, its selected implementation
//! must establish that distinction before the default can be inherited.
use super::{MAX_SOURCE_CALL_STEPS, TypeChecker};
use crate::infer::protocol_methods::ProtocolMethodReceiver;
use crate::{Type, TypeError, core_metadata::ReceiverKind, ty::RecordReceiver};
use verum_ast::{
    Expr, ExprKind, PathSegment, Span,
    ty::{ConsumedResultCondition, ConsumedResultSubject},
};
use verum_common::{List, Set, Shared, Text};

#[path = "consumed_projection_results.rs"]
mod projected;

enum ReceiverRequirement {
    Check { enclosing: Text, condition: ConsumedResultCondition },
    Finish((ConsumedResultSubject, Text, Text)),
}

impl TypeChecker {
    /// Only the lexical receiver of this very consuming default can defer one
    /// of its member requirements to the implementation selected by its caller.
    fn conditional_self_receiver(
        &mut self,
        receiver: &Expr,
        selected: &crate::type_registry::BoundMember,
    ) -> Option<Span> {
        self.lexical_consumed_receiver(
            receiver,
            selected,
            self.source_type_registration.consumed_default_scope?,
        )
    }

    fn lexical_consumed_receiver(
        &mut self,
        receiver: &Expr,
        selected: &crate::type_registry::BoundMember,
        scope: (Span, Span),
    ) -> Option<Span> {
        let (function, output) = scope;
        if self.current_function_return_span != Some(output)
            || self.closure_return_depth().is_some()
        {
            return None;
        }
        let ExprKind::Path(path) = &receiver.kind else {
            return None;
        };
        if !matches!(path.segments.as_slice(), [PathSegment::SelfValue])
            && !path.as_ident().is_some_and(|name| name.as_str() == "self")
        {
            return None;
        }
        let Type::Var(binder) = self.current_self_type.as_ref()? else {
            return None;
        };
        if !self.unifier.is_rigid(*binder)
            || !self.types_equivalent(&selected.receiver, &Type::Var(*binder))
            || !selected.arguments.is_empty()
        {
            return None;
        }
        Some(function)
    }

    /// Even a scalar-returning member can leave a borrowed field changed
    /// when the consuming default returns the receiver on another branch.
    pub(in crate::infer) fn retain_mutating_consumed_receiver(
        &mut self,
        receiver: &Expr,
        member: &crate::type_registry::BoundMember,
        result: &Type,
        borrowed_inputs: bool,
    ) {
        let Some(scope) = self.source_type_registration.consumed_mutation_scope else {
            return;
        };
        if borrowed_inputs && member.kind == ReceiverKind::SelfMut
            && self.lexical_consumed_receiver(receiver, member, scope).is_some()
        {
            // A conservative first pass can report the local operand at the
            // receiver write, before it observes the result of this same call.
            self.source_type_registration.consumed_receiver_reborrows.insert(receiver.span);
        }
        if member.kind != ReceiverKind::SelfMut || self.carries_stored_loan(result)
        {
            return;
        }
        if let Some(function) = self.lexical_consumed_receiver(receiver, member, scope) {
            self.type_registry.retain_consumed_result_condition(
                function,
                ConsumedResultCondition {
                    subject: ConsumedResultSubject::Receiver,
                    protocol: member.protocol.clone(),
                    method: member.name.clone(),
                },
            );
        }
    }

    pub(in crate::infer) fn consumed_receiver_payload(
        &mut self,
        receiver: &Expr,
        selected: &crate::type_registry::BoundMember,
    ) -> Option<List<RecordReceiver>> {
        if !selected.kind.meta().is_borrowed {
            return None;
        }
        let function = self.conditional_self_receiver(receiver, selected)?;
        let condition = ConsumedResultCondition {
            subject: ConsumedResultSubject::Receiver,
            protocol: selected.protocol.clone(),
            method: selected.name.clone(),
        };
        let origins = self.lexical_self_payload(receiver)?;
        self.type_registry
            .retain_consumed_result_condition(function, condition);
        Some(origins)
    }

    pub(in crate::infer) fn lexical_self_payload(&mut self, receiver: &Expr) -> Option<List<RecordReceiver>> {
        let ExprKind::Path(path) = &receiver.kind else { return None };
        if !matches!(path.segments.as_slice(), [PathSegment::SelfValue])
            && !path.as_ident().is_some_and(|name| name.as_str() == "self") { return None }
        let place = self.ctx.env.record_source("self", false)?;
        if !self.check_payload_origin_observation(&place, receiver.span) {
            return None;
        }
        let mut origins = self.ctx.env.reference_candidates("self");
        origins.retain(|origin| origin != &place);
        Some(origins)
    }

    /// There is no default body to specialize when a protocol came from an
    /// archive. Discharge its published conditions against this implementation.
    pub(in crate::infer) fn check_inherited_result_conditions(
        &mut self,
        receiver: &Type,
        protocol: &Text,
        name: &Text,
        conditions: Option<&[ConsumedResultCondition]>,
        site: Span,
    ) -> crate::Result<()> {
        let unavailable = |reason: &str| {
            TypeError::OtherWithCodeSpanned { code: "E312".into(),
            msg: format!("cannot establish that {protocol}.{name} for {receiver} returns without borrowing the consumed receiver ({reason})").into(), span: site }
        };
        let conditions = conditions.ok_or_else(|| unavailable("no checked declaration"))?;
        let graph = Shared::new(parking_lot::RwLock::new(
            self.module_registry.read().clone(),
        ));
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        if conditions.len() > remaining {
            return Err(unavailable("too many result requirements"));
        }
        let mut pending: List<_> = conditions
            .iter()
            .cloned()
            .map(|condition| ReceiverRequirement::Check { enclosing: protocol.clone(), condition })
            .collect();
        let mut active = Set::new();
        let mut completed = Set::new();
        while let Some(visit) = pending.pop() {
            let (enclosing, condition) = match visit {
                ReceiverRequirement::Check { enclosing, condition } => (enclosing, condition),
                ReceiverRequirement::Finish(key) => {
                    active.remove(&key);
                    completed.insert(key);
                    continue;
                }
            };
            remaining = remaining
                .checked_sub(1)
                .ok_or_else(|| unavailable("too many result requirements"))?;
            let projected;
            let receiver = match &condition.subject {
                ConsumedResultSubject::Receiver => receiver,
                ConsumedResultSubject::ReceiverProjection { owner, member } => {
                    projected = self.select_consumed_projection(receiver, &enclosing, owner, member, site)?;
                    &projected
                }
                _ => return Err(unavailable("the requirement names another receiver")),
            };
            let key = (condition.subject.clone(), condition.protocol.clone(), condition.method.clone());
            if completed.contains(&key) {
                continue;
            }
            if active.contains(&key) {
                return Err(unavailable("cyclic consuming method requirements"));
            }
            let bound =
                crate::protocol::ProtocolBound::simple(Self::text_to_path(&condition.protocol));
            self.load_protocol_bound_sources(
                receiver,
                std::slice::from_ref(&bound),
                &[],
                &Default::default(),
                site,
            )?;
            if self
                .protocol_checker
                .read()
                .find_impl_for_instantiation(receiver, &bound.protocol, &[])
                .is_none()
            {
                return Err(unavailable("the receiver has no selected implementation"));
            }
            let declarations = self.applied_protocol_methods_in_hierarchy(
                &condition.protocol,
                &[],
                ProtocolMethodReceiver::Call(receiver),
                &condition.method,
                site,
            )?;
            let [selected] = declarations.as_slice() else {
                return Err(unavailable("the required member is ambiguous"));
            };
            if selected.owner != condition.protocol || !selected.arguments.is_empty() {
                return Err(unavailable("the required protocol owner differs"));
            }
            let method = &selected.method;
            let Some(kind) = method.receiver_kind() else {
                return Err(unavailable("the required member has no receiver"));
            };
            let Type::Function {
                params,
                return_type,
                contexts,
                ..
            } = &method.ty
            else {
                return Err(unavailable("the required member has no function signature"));
            };
            if method.is_async
                || !method.context_requirements.is_empty()
                || contexts
                    .as_ref()
                    .is_some_and(|contexts| !contexts.is_empty())
                || method.scope.as_ref().is_none_or(|scope| {
                    scope.requires_unsafe
                        || scope.is_generator
                        || scope.is_variadic
                        || scope.extern_abi.is_some()
                })
            {
                return Err(unavailable(
                    "the required member is not a checked synchronous method",
                ));
            }
            if matches!(condition.subject, ConsumedResultSubject::ReceiverProjection { .. }) && !kind.meta().is_borrowed {
                return Err(unavailable("the projected member must borrow its receiver"));
            }
            if kind == ReceiverKind::SelfValue {
                if !method.has_default
                    || !method
                        .scope
                        .as_ref()
                        .is_some_and(|scope| scope.checks_consumed_result)
                {
                    return Err(unavailable(
                        "the consuming method has no checked default declaration",
                    ));
                }
                let implementation = {
                    let protocols = self.protocol_checker.read();
                    protocols
                        .find_impl_for_instantiation(receiver, &bound.protocol, &[])
                        .and_then(|(implementation, _)| {
                            protocols
                                .source_member_for_implementation(implementation, &condition.method)
                        })
                }
                .ok_or_else(|| unavailable("the consuming implementation is unresolved"))?;
                if let (owner, block, Some(index)) = &implementation {
                    let Some(verum_ast::decl::ImplItemKind::Function(selected)) =
                        block.items.get(*index).map(|item| &item.kind)
                    else {
                        return Err(unavailable("the consuming override has no source"));
                    };
                    if !self.check_consuming_parameter_body(owner, block, selected)? {
                        return Err(unavailable(
                            "the consuming override has no checked result origin",
                        ));
                    }
                    completed.insert(key);
                    continue;
                }
                let nested = if let Some(conditions) = method
                    .scope
                    .as_ref()
                    .and_then(|scope| scope.consumed_results.as_ref())
                {
                    conditions.clone()
                } else {
                    let protocol = self
                        .protocol_checker
                        .read()
                        .lookup_protocol(&bound.protocol)
                        .cloned()
                        .ok_or_else(|| {
                            unavailable("the consuming protocol declaration is missing")
                        })?;
                    let (owner, source, declaration) = self
                        .protocol_default_source(&protocol, &condition.method)
                        .ok_or_else(|| {
                            unavailable("the consuming method has no published conditions or body")
                        })?;
                    if let Some(known) = self
                        .type_registry
                        .consumed_result_conditions(declaration.span)
                    {
                        List::from(known)
                    } else {
                        let mut checker = self
                            .prepare_callable_evidence(&owner, source.source.module(), &graph)
                            .ok_or_else(|| {
                                unavailable(
                                    "cannot check the declaring module of the consuming method",
                                )
                            })?;
                        checker.check_selected_protocol_default(&protocol, &[], &declaration)?;
                        checker
                            .type_registry
                            .consumed_result_conditions(declaration.span)
                            .map(List::from)
                            .ok_or_else(|| {
                                unavailable(
                                    "the consuming method did not establish its result origins",
                                )
                            })?
                    }
                };
                if nested.len() > remaining.saturating_sub(pending.len()) {
                    return Err(unavailable("too many result requirements"));
                }
                active.insert(key.clone());
                pending.push(ReceiverRequirement::Finish(key));
                pending.extend(nested.into_iter().map(|next| ReceiverRequirement::Check {
                    enclosing: condition.protocol.clone(), condition: next,
                }));
                continue;
            }
            if !kind.meta().is_borrowed || !method.type_param_names.is_empty()
                || params.iter().any(|operand| !matches!(operand, Type::Reference { .. } | Type::CheckedReference { .. }))
            {
                return Err(unavailable(
                    "the required method has owned inputs or local type parameters",
                ));
            }
            let output =
                self.resolve_method_output_projections(return_type, receiver, &bound.protocol);
            // The default can subsequently consume this receiver. Its mutable
            // member must preserve the stored loans even when specialization
            // makes the member's own result a scalar.
            let checks_write = kind == ReceiverKind::SelfMut && self.carries_stored_loan(receiver);
            if params.is_empty() && !self.carries_stored_loan(&output)
                && (!checks_write || self.borrowed_member_preserves_slots(
                    receiver, &condition.protocol, &condition.method, site, &graph, &mut remaining,
                ).is_some())
            {
                completed.insert(key);
                continue;
            }
            let body = self.checked_borrowed_method_result(receiver, &condition.protocol, &condition.method,
                kind, params.len(), &graph, &mut remaining);
            let valid = body.as_ref().is_some_and(|body| self.borrowed_method_returns_payload(
                body, receiver, params, &output, kind == ReceiverKind::SelfMut, site));
            if !valid && (!params.is_empty() || self.borrowed_member_field_result(receiver, &condition.protocol,
                &condition.method, kind, &output, site, &mut remaining).is_none()) {
                return Err(unavailable("the selected borrowed member can return a loan of its storage"));
            }
            completed.insert(key);
        }
        Ok(())
    }

    /// An open selected default must pass its requirement to the caller. A
    /// method without a default is checked in each implementing declaration.
    pub(in crate::infer) fn check_bound_consuming_result(
        &mut self,
        member: &crate::type_registry::BoundMember,
        receiver: &Expr,
        span: Span,
        result: &Type,
        argument_count: usize,
    ) -> crate::Result<Option<List<RecordReceiver>>> {
        if member.kind != ReceiverKind::SelfValue
            || !member.arguments.is_empty()
        {
            return Ok(None);
        }
        let conditional = self.conditional_self_receiver(receiver, member);
        let body = {
            let protocols = self.protocol_checker.read();
            let Some(protocol) = protocols.get_protocol_definition(&member.protocol) else {
                return Ok(None);
            };
            let Some(method) = protocol.methods.get(&member.name) else {
                return Ok(None);
            };
            if (!method.has_default && self.delegated_field_parameter(&member.receiver, span).is_none())
                || !method.scope.as_ref().is_some_and(|scope| scope.checks_consumed_result)
                || method.is_async
                || !method.context_requirements.is_empty()
                || method.scope.as_ref().is_none_or(|scope| {
                    scope.requires_unsafe
                        || scope.is_generator
                        || scope.is_variadic
                        || scope.extern_abi.is_some()
                })
                || !protocol
                    .source_parameters
                    .as_ref()
                    .is_some_and(|parameters| parameters.is_empty())
                || !matches!(&method.ty, Type::Function{params,..} if params.len() == argument_count)
            {
                return Ok(None);
            }
            if !self.carries_stored_loan(result) && method.scope.as_ref().is_none_or(|scope| !scope.checked_receiver_borrows)
                && self.protocol_default_source(protocol, &member.name).is_none()
            {
                return Err(TypeError::OtherWithCodeSpanned { code: "E312".into(),
                    msg: format!("{}.{} lacks checked borrows for its consuming receiver", member.protocol, member.name).into(), span });
            }
            if let Some((function, parameter)) = self.delegated_field_parameter(&member.receiver, span)
                && !self.deref_adjustments.contains_key(&receiver.span)
                && let verum_ast::ExprKind::Field { expr: base, .. } = &super::write_places::unparen(receiver).kind
                && let Ok(arguments) = u16::try_from(argument_count)
            {
                drop(protocols);
                let Some(origins) = self.lexical_self_payload(super::write_places::unparen(base)) else {
                    return Err(TypeError::OtherWithCodeSpanned { code: "E312".into(),
                        msg: "cannot establish the payload of the consumed field".into(), span });
                };
                self.type_registry.retain_consumed_application(function, verum_ast::ty::ConsumedApplicationCondition {
                    receiver: List::from_single(verum_ast::ty::ConsumedApplicationPart::Parameter(parameter)),
                    protocol: member.protocol.clone(), method: member.name.clone(), arguments,
                });
                return Ok(Some(origins));
            }
            if let Some(function) = conditional {
                self.type_registry.retain_consumed_result_condition(function, ConsumedResultCondition {
                    subject: ConsumedResultSubject::Receiver,
                    protocol: member.protocol.clone(),
                    method: member.name.clone(),
                });
                drop(protocols);
                return Ok(self.lexical_self_payload(receiver));
            }
            match method
                .scope
                .as_ref()
                .and_then(|scope| scope.consumed_results.as_deref())
            {
                Some([]) => return Ok(None),
                Some(_) => None,
                None => self.protocol_default_source(protocol, &member.name),
            }
        };
        if let Some((owner, selected, declaration)) = body {
            if !verum_ast::source_signature::needs_checked_consumed_default(&declaration) {
                return Ok(None);
            }
            if self.source_type_registration.consume_discovery.is_some()
                && self.type_registry.consumed_result_conditions(declaration.span).is_none()
            {
                let Some(header) = self.selected_source_method_header(
                    &owner, &declaration, Some(&member.protocol), span,
                )? else {
                    // The surrounding discovery pass retries the caller after checking
                    // the default's body in its own declaring scope.
                    return Ok(None);
                };
                if verum_ast::source_signature::has_checked_consumed_receiver_borrows(&header)
                    && verum_ast::source_signature::checked_consumed_results(&header).is_some_and(<[_]>::is_empty)
                {
                    return Ok(None);
                }
            }
            if self
                .type_registry
                .consumed_result_conditions(declaration.span)
                .is_none()
                && !self.source_type_registration.checking_callable_evidence
            {
                // Recheck at most one selected default. A task checking source
                // evidence cannot recursively open another unverified module.
                let graph = Shared::new(parking_lot::RwLock::new(
                    self.module_registry.read().clone(),
                ));
                if let Some(mut checker) =
                    self.prepare_callable_evidence(&owner, selected.source.module(), &graph)
                {
                    let protocol = checker
                        .protocol_checker
                        .read()
                        .get_protocol_definition(&member.protocol)
                        .cloned();
                    if let Some(protocol) = protocol
                        && checker
                            .check_selected_protocol_default(&protocol, &[], &declaration)
                            .is_ok()
                        && let Some(conditions) = checker
                            .type_registry
                            .consumed_result_conditions(declaration.span)
                    {
                        for condition in conditions {
                            self.type_registry.retain_consumed_result_condition(
                                declaration.span,
                                condition.clone(),
                            );
                        }
                        self.type_registry
                            .complete_consumed_result_check(declaration.span, true);
                    }
                }
            }
            if self
                .type_registry
                .consumed_result_conditions(declaration.span)
                .is_some_and(<[_]>::is_empty)
            {
                return Ok(None);
            }
        }
        if let Type::Var(binder) = member.receiver
            && let Some(forwarder) = &self.source_type_registration.receiver_result_forwarder
            && !forwarder.shared_factory_argument
            && forwarder.call == span
            && let Some(parameter) = forwarder.parameters.get(&binder)
            && let Ok(arguments) = u16::try_from(argument_count)
        {
            self.type_registry.retain_consumed_result_condition(
                forwarder.function,
                ConsumedResultCondition {
                    subject: ConsumedResultSubject::parameter(*parameter, arguments),
                    protocol: member.protocol.clone(),
                    method: member.name.clone(),
                },
            );
            return Ok(None);
        }
        Err(TypeError::OtherWithCodeSpanned {
            code: "E312".into(),
            msg: format!(
                "cannot establish the result origin of {}.{} on the consumed receiver {}",
                member.protocol, member.name, member.receiver
            )
            .into(),
            span,
        })
    }
}
