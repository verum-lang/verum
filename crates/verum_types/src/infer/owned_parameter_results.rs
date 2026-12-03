//! A borrowed member of a by-value parameter may return an earlier loan
//! carried by that parameter. Its selected implementation must establish this
//! before a caller is allowed to outlive the parameter's storage.
use super::{TypeChecker, callable_properties::{MAX_SOURCE_CALL_STEPS, forwarded_parameter_index}};
use crate::{
    Result, Type, TypeError,
    context::{ReceiverResultBinding, ReceiverResultRequirement, TypeScheme},
    core_metadata::ReceiverKind,
    ty::RecordReceiver,
    type_registry::BoundMember,
};
use verum_ast::{
    Expr, ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, PatternKind, Span, StmtKind, TypeKind,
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

/// Find the selected call whose value is transferred to the caller. A tuple
/// may transfer that result alongside the original inputs, in either order.
/// Other work in the body and repeated uses of the result require their own
/// derivation. The checked method and its concrete receiver are resolved below.
fn returned_parameter_method(function: &FunctionDecl) -> Option<&Expr> {
    let (tail, local) = match function.body.as_ref()? {
        FunctionBody::Expr(value) => (value, None),
        FunctionBody::Block(block) => {
            let local = match block.stmts.as_slice() {
                [] => None,
                [statement] if statement.attributes.is_empty() => {
                    let StmtKind::Let { pattern, value: Some(value), .. } = &statement.kind else {
                        return None;
                    };
                    let PatternKind::Ident { name, by_ref: false, mutable: false, subpattern: None } =
                        &pattern.kind else { return None };
                    Some((&name.name, value))
                }
                _ => return None,
            };
            (block.expr.as_deref()?, local)
        }
    };
    let tail = super::write_places::unparen(tail);
    let slots = match &tail.kind {
        ExprKind::Tuple(items) => items.as_slice(),
        _ => std::slice::from_ref(tail),
    };
    if slots.len().checked_mul(function.params.len().max(1))? > MAX_SOURCE_CALL_STEPS {
        return None;
    }
    let mut selected = None;
    for slot in slots {
        let value = super::write_places::unparen(slot);
        let result = match (&value.kind, local) {
            (ExprKind::MethodCall { .. }, None) => value,
            (ExprKind::Path(path), Some((binding, initializer)))
                if path.as_ident().is_some_and(|name| &name.name == binding) =>
            {
                super::write_places::unparen(initializer)
            }
            _ if forwarded_parameter_index(function, value).is_some() => continue,
            _ => return None,
        };
        if selected.replace(result).is_some() {
            return None;
        }
    }
    selected
}

impl OwnedParameterResultSite {
    pub(super) fn for_function(function: &FunctionDecl) -> Option<Self> {
        if !needs_checked_consumed_results(function)
            || function.is_async || function.is_unsafe || function.is_generator || function.is_variadic
        {
            return None;
        }
        let call = returned_parameter_method(function)?;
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
    pub(super) fn is_static_result_forwarder(function: &FunctionDecl) -> bool {
        if !needs_checked_consumed_results(function)
            || !super::callable_properties::has_explicit_source_semantics(function) {
            return false;
        }
        let Some(call) = Self::source_forwarding_expression(function) else { return false };
        matches!(&call.kind, ExprKind::Call { func, args, .. }
            if matches!(func.kind, ExprKind::Path(_)) && !args.is_empty()
            && args.len().checked_mul(function.params.len()).is_some_and(|steps| steps <= MAX_SOURCE_CALL_STEPS)
            && args.iter().all(|arg| forwarded_parameter_index(function, arg).is_some()))
    }

    /// Specialize the method's own type binder through its declared by-value
    /// input. Type arguments from the enclosing implementation occupy separate slots.
    pub(in crate::infer) fn check_static_input_results(
        &mut self, function: &FunctionDecl, arguments: &[Type], site: Span,
    ) -> Result<()> {
        use verum_ast::source_signature::checked_static_borrowed_parameter_results;
        use verum_common::Map;
        let invalid = || TypeError::OtherWithCodeSpanned {
            code: "E312".into(), span: site,
            msg: "the static borrowed-result condition lacks its declared by-value input".into(),
        };
        let conditions = checked_static_borrowed_parameter_results(function).ok_or_else(invalid)?;
        if conditions.is_empty() { return Ok(()); }
        if arguments.len() != function.params.len() { return Err(invalid()); }
        let binders: Map<_, _> = function.generics.iter().enumerate().filter_map(|(index, binder)| {
            let GenericParamKind::Type { name, .. } = &binder.kind else { return None };
            Some((name.as_str(), u16::try_from(index).ok()?))
        }).collect();
        let mut inputs: Map<u16, &Type> = Map::new();
        for (parameter, actual) in function.params.iter().zip(arguments) {
            let FunctionParamKind::Regular { ty, .. } = &parameter.kind else { continue };
            let TypeKind::Path(path) = &ty.kind else { continue };
            let Some(binder) = path.as_ident().and_then(|part| binders.get(&part.as_str())) else { continue };
            if let Some(previous) = inputs.insert(*binder, actual)
                && !self.types_equivalent(previous, actual) { return Err(invalid()); }
        }
        for condition in conditions {
            let subject = inputs.get(&condition.parameter).ok_or_else(invalid)?;
            let requirement = ReceiverResultRequirement {
                consuming_arguments: None,
                binding: ReceiverResultBinding::BorrowedParameter(condition.parameter),
                subject: (*subject).clone(),
                protocol: condition.protocol.clone(),
                method: condition.method.clone(),
                input_name: None,
            };
            self.prove_borrowed_parameter_result(&requirement, subject, site)?;
        }
        Ok(())
    }

    pub(super) fn borrowed_parameter_requirements(
        &self,
        function: &FunctionDecl,
        scheme: &TypeScheme,
    ) -> Result<List<ReceiverResultRequirement>> {
        let candidate = (!self.in_impl_block || self.in_inherent_impl)
            .then(|| OwnedParameterResultSite::for_function(function)).flatten();
        let mut selections = List::new();
        for condition in checked_borrowed_parameter_results(function)
            .or_else(|| verum_ast::source_signature::checked_static_borrowed_parameter_results(function))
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
        if self.conditional_projected_result(subject, &requirement.protocol, &requirement.method, site, None) {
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
