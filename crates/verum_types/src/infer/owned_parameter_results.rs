//! A borrowed member of a by-value parameter may return an earlier loan
//! carried by that parameter. Its selected implementation must establish this
//! before a caller is allowed to outlive the parameter's storage.
use super::{TypeChecker, callable_properties::forwarded_parameter_index};
use crate::{
    Result, Type, TypeError,
    context::{ReceiverResultBinding, ReceiverResultRequirement, TypeScheme},
    core_metadata::ReceiverKind,
    ty::RecordReceiver,
    type_registry::BoundMember,
};
use verum_ast::{
    Expr, ExprKind, FunctionDecl, FunctionParamKind, PatternKind, Span, TypeKind,
    source_signature::{checked_borrowed_parameter_results, needs_checked_consumed_results},
    ty::{
        ConsumedResultCondition, ConsumedResultSubject, GenericParamKind, ReceiverResultCondition,
    },
};
use verum_common::{List, Text};

#[derive(Debug)]
pub(super) struct OwnedParameterResultSite {
    function: Span,
    call: Span,
    parameter: u16,
    binder: Text,
    input: Text,
    method: Text,
    pub(super) protocol: Option<Text>,
}

impl OwnedParameterResultSite {
    pub(super) fn for_function(function: &FunctionDecl) -> Option<Self> {
        if !needs_checked_consumed_results(function)
            || function.is_async || function.is_unsafe || function.is_generator || function.is_variadic
        {
            return None;
        }
        let call = TypeChecker::source_forwarding_expression(function)?;
        let ExprKind::MethodCall {
            receiver,
            method,
            args,
            type_args,
            ..
        } = &call.kind
        else {
            return None;
        };
        if !args.is_empty() || !type_args.is_empty() {
            return None;
        }
        let index = forwarded_parameter_index(function, receiver)?;
        let FunctionParamKind::Regular { pattern, ty, .. } = &function.params.get(index)?.kind
        else {
            return None;
        };
        let PatternKind::Ident { name: input, .. } = &pattern.kind else {
            return None;
        };
        let TypeKind::Path(path) = &ty.kind else {
            return None;
        };
        let binder = &path.as_ident()?.name;
        let parameter = function.generics.iter().position(|parameter|
            matches!(&parameter.kind, GenericParamKind::Type { name, .. } if &name.name == binder)
        )?;
        Some(Self {
            function: function.span,
            call: call.span,
            parameter: u16::try_from(parameter).ok()?,
            binder: binder.clone(),
            input: input.name.clone(),
            method: method.name.clone(),
            protocol: None,
        })
    }

    pub(super) fn matches(&self, requirement: &ReceiverResultRequirement) -> bool {
        requirement.binding == ReceiverResultBinding::BorrowedParameter(self.parameter)
            && requirement.method == self.method
    }
}

impl TypeChecker {
    pub(super) fn borrowed_parameter_requirements(
        &self,
        function: &FunctionDecl,
        scheme: &TypeScheme,
    ) -> Result<List<ReceiverResultRequirement>> {
        let candidate = (!self.in_impl_block)
            .then(|| OwnedParameterResultSite::for_function(function))
            .flatten();
        let mut selections = List::new();
        for condition in checked_borrowed_parameter_results(function)
            .into_iter()
            .chain(function.body.as_ref().map(|_| {
                self.type_registry
                    .inferred_borrowed_parameter_results(function.span)
            }))
            .flatten()
        {
            let entry = (
                condition.parameter,
                &condition.method,
                Some(&condition.protocol),
            );
            if !selections.contains(&entry) {
                selections.push(entry);
            }
        }
        if let Some(site) = &candidate
            && !selections
                .iter()
                .any(|(index, method, _)| *index == site.parameter && *method == &site.method)
        {
            selections.push((site.parameter, &site.method, None));
        }
        let mut requirements = List::new();
        for (index, method, declared_owner) in selections {
            let invalid = || TypeError::OtherWithCodeSpanned {
                code: "E312".into(),
                msg: format!(
                    "cannot select the declared borrowed member {method} of owned parameter {index}"
                )
                .into(),
                span: function.span,
            };
            let Some(GenericParamKind::Type { name, .. }) = function
                .generics
                .get(usize::from(index))
                .map(|parameter| &parameter.kind)
            else {
                return Err(invalid());
            };
            let Some(Type::Var(binder)) = self.ctx.lookup_type(name.name.as_str()) else {
                return Err(invalid());
            };
            let subject = Type::Var(*binder);
            let member = self.selected_result_method(scheme, *binder, method, declared_owner, function.span)?;
            let Some((protocol, _)) = member.filter(|(_, declaration)| {
                matches!(declaration.receiver_kind(), Some(ReceiverKind::SelfMut | ReceiverKind::SelfRef))
                    && declaration.type_param_names.is_empty() && !declaration.is_async
                    && declaration.context_requirements.is_empty()
                    && declaration.scope.as_ref().is_some_and(|scope| !scope.requires_unsafe
                        && !scope.is_generator && !scope.is_variadic && scope.extern_abi.is_none())
                    && matches!(&declaration.ty, Type::Function { params, contexts, return_type, .. }
                        if params.is_empty() && contexts.as_ref().is_none_or(|value| value.is_empty())
                            && self.carries_stored_loan(return_type.as_ref()))
            }) else {
                if declared_owner.is_some() { return Err(invalid()); }
                continue;
            };
            requirements.push(ReceiverResultRequirement {
                consuming_arguments: None,
                binding: ReceiverResultBinding::BorrowedParameter(index),
                subject,
                protocol,
                method: method.clone(),
                input_name: candidate.as_ref().map(|site| site.input.clone()),
            });
        }
        Ok(requirements)
    }

    pub(super) fn owned_parameter_payload(
        &mut self,
        receiver: &Expr,
        member: &BoundMember,
        call: Span,
    ) -> Option<List<RecordReceiver>> {
        let site = self
            .source_type_registration
            .owned_parameter_result_site
            .as_ref()?;
        let ExprKind::Path(path) = &receiver.kind else {
            return None;
        };
        let input = &path.as_ident()?.name;
        if site.call != call
            || site.input != *input
            || site.method != member.name
            || site.protocol.as_ref() != Some(&member.protocol)
            || !member.arguments.is_empty()
            || !matches!(member.kind, ReceiverKind::SelfMut | ReceiverKind::SelfRef)
            || self.closure_return_depth().is_some()
        {
            return None;
        }
        let Type::Var(binder) = self.ctx.lookup_type(site.binder.as_str())? else {
            return None;
        };
        let formal = &self.ctx.env.lookup(input)?.ty;
        if !self.unifier.is_rigid(*binder)
            || !self.types_equivalent(formal, &Type::Var(*binder))
            || !self.types_equivalent(formal, &member.receiver)
        {
            return None;
        }
        let function = site.function;
        let condition = ReceiverResultCondition {
            parameter: site.parameter,
            protocol: member.protocol.clone(),
            method: member.name.clone(),
        };
        let slot = self.ctx.env.record_source(input, false)?;
        if !self.check_payload_origin_observation(&slot, receiver.span) {
            return None;
        }
        let mut origins = self.ctx.env.reference_candidates(input);
        origins.retain(|origin| origin != &slot);
        self.type_registry
            .retain_borrowed_parameter_result(function, condition);
        Some(origins)
    }

    pub(super) fn prove_borrowed_parameter_result(
        &mut self,
        requirement: &ReceiverResultRequirement,
        subject: &Type,
        site: Span,
    ) -> Result<()> {
        if let Type::Var(variable) = subject
            && self.unifier.is_rigid(*variable)
            && let Some(forwarder) = &self.source_type_registration.receiver_result_forwarder
            && forwarder.owned_parameters.contains(variable)
            && (site == forwarder.call || site == forwarder.callee)
            && self
                .type_registry
                .callable_declaration(forwarder.callee)
                .or_else(|| self.type_registry.callable_declaration(forwarder.call))
                .is_some()
            && let Some(parameter) = forwarder.parameters.get(variable)
        {
            self.type_registry.retain_borrowed_parameter_result(
                forwarder.function,
                ReceiverResultCondition {
                    parameter: *parameter,
                    protocol: requirement.protocol.clone(),
                    method: requirement.method.clone(),
                },
            );
            return Ok(());
        }
        if self.protocol_dispatch_type_is_known(subject) {
            let condition = ConsumedResultCondition {
                subject: ConsumedResultSubject::Receiver,
                protocol: requirement.protocol.clone(),
                method: requirement.method.clone(),
            };
            return self.check_inherited_result_conditions(
                subject,
                &requirement.protocol,
                &requirement.method,
                Some(&[condition]),
                site,
            );
        }
        Err(TypeError::OtherWithCodeSpanned {
            code: "E312".into(),
            msg: format!(
                "cannot verify that {}.{} on owned {subject} returns an independent result",
                requirement.protocol, requirement.method
            )
            .into(),
            span: site,
        })
    }
}
