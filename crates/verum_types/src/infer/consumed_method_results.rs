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
use verum_common::{List, Shared, Text};

impl TypeChecker {
    pub(in crate::infer) fn consumed_receiver_payload(
        &mut self,
        receiver: &Expr,
        selected: &crate::type_registry::BoundMember,
    ) -> Option<List<RecordReceiver>> {
        let (function, output) = self.source_type_registration.consumed_default_scope?;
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
            || !selected.kind.meta().is_borrowed
            || !selected.arguments.is_empty()
        {
            return None;
        }
        let condition = ConsumedResultCondition {
            subject: ConsumedResultSubject::Receiver,
            protocol: selected.protocol.clone(),
            method: selected.name.clone(),
        };
        let place = self.ctx.env.record_source("self", false)?;
        if !self.check_payload_origin_observation(&place, receiver.span) {
            return None;
        }
        let mut origins = self.ctx.env.reference_candidates("self");
        origins.retain(|origin| origin != &place);
        self.type_registry
            .retain_consumed_result_condition(function, condition);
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
        for condition in conditions {
            if condition.subject != ConsumedResultSubject::Receiver {
                return Err(unavailable("the requirement names another receiver"));
            }
            let bound =
                crate::protocol::ProtocolBound::simple(Self::text_to_path(&condition.protocol));
            self.load_source_bound_implementations(
                receiver,
                &bound,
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
            if !kind.meta().is_borrowed
                || method.is_async
                || !method.type_param_names.is_empty()
                || !method.context_requirements.is_empty()
                || !params.is_empty()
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
                return Err(unavailable("the required member is not a synchronous borrow without ordinary arguments"));
            }
            let output =
                self.resolve_method_output_projections(return_type, receiver, &bound.protocol);
            if !self.carries_stored_loan(&output) {
                continue;
            }
            let body = self
                .checked_borrowed_method_result(
                    receiver,
                    &condition.protocol,
                    &condition.method,
                    kind,
                    &graph,
                    &mut remaining,
                )
                .ok_or_else(|| unavailable("the selected borrowed member has no checked structural result"))?;
            if !self.borrowed_method_returns_payload(
                &body,
                receiver,
                &output,
                kind == ReceiverKind::SelfMut,
                site,
            ) {
                return Err(unavailable("the selected borrowed member can return a loan of its storage"));
            }
        }
        Ok(())
    }

    /// An open selected default must pass its requirement to the caller. A
    /// method without a default is checked in each implementing declaration.
    pub(in crate::infer) fn check_bound_consuming_result(
        &mut self,
        member: &crate::type_registry::BoundMember,
        span: Span,
        result: &Type,
        argument_count: usize,
    ) -> crate::Result<()> {
        if member.kind != ReceiverKind::SelfValue
            || !member.arguments.is_empty()
            || !self.carries_stored_loan(result)
        {
            return Ok(());
        }
        let body = {
            let protocols = self.protocol_checker.read();
            let Some(protocol) = protocols.get_protocol_definition(&member.protocol) else {
                return Ok(());
            };
            let Some(method) = protocol.methods.get(&member.name) else {
                return Ok(());
            };
            if !method.has_default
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
                return Ok(());
            }
            match method
                .scope
                .as_ref()
                .and_then(|scope| scope.consumed_results.as_deref())
            {
                Some([]) => return Ok(()),
                Some(_) => None,
                None => self.protocol_default_source(protocol, &member.name),
            }
        };
        if let Some((owner, selected, declaration)) = body {
            if !verum_ast::source_signature::needs_checked_consumed_default(&declaration) {
                return Ok(());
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
                return Ok(());
            }
        }
        if let Type::Var(binder) = member.receiver
            && let Some(forwarder) = &self.source_type_registration.receiver_result_forwarder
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
            return Ok(());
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
