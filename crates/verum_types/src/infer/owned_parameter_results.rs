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
use verum_common::{List, Map, Set, Text};

/// A borrowed-member condition names a method-local type parameter and one
/// of its positive protocol bounds. A callable bound describes invocation.
fn mutable_input_binders(function: &FunctionDecl) -> Set<&str> {
    use verum_ast::ty::{TypeBound, TypeBoundKind, WherePredicateKind};
    let has_protocol = |bounds: &[TypeBound]| bounds.iter().any(|bound| {
        matches!(&bound.kind, TypeBoundKind::Protocol(_) | TypeBoundKind::GenericProtocol(_))
    });
    let constraints: Set<_> = function.generic_where_clause.iter()
        .flat_map(|clause| &clause.predicates)
        .filter_map(|predicate| {
            let WherePredicateKind::Type { ty, bounds } = &predicate.kind else { return None };
            let TypeKind::Path(path) = &ty.kind else { return None };
            has_protocol(bounds).then_some(path.as_ident()?.as_str())
        }).collect();
    let inputs: Set<_> = function.params.iter().filter_map(|parameter| {
        let FunctionParamKind::Regular { ty, .. } = &parameter.kind else { return None };
        let TypeKind::Path(path) = &ty.kind else { return None };
        path.as_ident().map(|name| name.as_str())
    }).collect();
    function.generics.iter().filter_map(|generic| {
        let GenericParamKind::Type { name, bounds, .. } = &generic.kind else { return None };
        (inputs.contains(&name.as_str())
            && (has_protocol(bounds) || constraints.contains(&name.as_str()))).then_some(name.as_str())
    }).collect()
}

pub(super) fn needs_mutable_input_check(function: &FunctionDecl) -> bool {
    verum_ast::source_signature::needs_checked_parameter_writes(function)
        && (function.body.is_none()
            || verum_ast::source_signature::checked_implementation_parameter_results(function)
                .is_some_and(|conditions| !conditions.is_empty())
            || !mutable_input_binders(function).is_empty())
}

/// A checked caller may itself require the selected operation of a method-level
/// type parameter. Only by-value formals in this declaration own such a precondition.
#[derive(Debug)]
pub(super) struct OwnedParameterScope {
    function: Span,
    parameters: Map<crate::ty::TypeVar, u16>,
}

/// An accumulator can keep successive results of the same selected operation.
/// The loop transfers only its matched item. Neither the cursor nor the
/// accumulator can be rebound or lent to the other by the loop body.
fn binding(expression: &Expr) -> Option<&Text> {
    let ExprKind::Path(path) = &super::write_places::unparen(expression).kind else { return None };
    path.as_ident().map(|name| &name.name)
}

fn accumulated_parameter_method<'a>(function: &FunctionDecl, block: &'a verum_ast::Block) -> Option<(&'a Expr, Span)> {
    let statement = |node: &'a verum_ast::Stmt| {
        let StmtKind::Expr { expr, .. } = &node.kind else { return None };
        node.attributes.is_empty().then_some(expr)
    };
    let (destination, repeated) = match block.stmts.as_slice() {
        [] if verum_ast::source_signature::needs_checked_parameter_writes(function) => ("self", block.expr.as_deref()?),
        [repeated] if verum_ast::source_signature::needs_checked_parameter_writes(function) => ("self", statement(repeated)?),
        [initializer, repeated] if initializer.attributes.is_empty() => {
            let StmtKind::Let { pattern, value: Some(_), .. } = &initializer.kind else { return None };
            let PatternKind::Ident { name, mutable: true, by_ref: false, subpattern: None } = &pattern.kind else { return None };
            if binding(block.expr.as_deref()?) != Some(&name.name) { return None; }
            (name.as_str(), statement(repeated)?)
        }
        _ => return None,
    };
    let ExprKind::While { condition, body, invariants, decreases, .. } = &repeated.kind else { return None };
    if !invariants.is_empty() || !decreases.is_empty() || body.expr.is_some() { return None; }
    let ExprKind::Is { expr: selected, pattern, negated: false } = &condition.kind else { return None };
    let PatternKind::Variant { data: Some(verum_ast::pattern::VariantPatternData::Tuple(parts)), .. } =
        &pattern.kind else { return None };
    let [item] = parts.as_slice() else { return None };
    let PatternKind::Ident { name, by_ref: false, subpattern: None, .. } = &item.kind else { return None };
    let [write] = body.stmts.as_slice() else { return None };
    if !write.attributes.is_empty() { return None; }
    let StmtKind::Expr { expr, .. } = &write.kind else { return None };
    let action = match &expr.kind { ExprKind::Try(call) => call.as_ref(), _ => expr };
    let ExprKind::MethodCall { receiver, args, .. } = &action.kind else { return None };
    let [value] = args.as_slice() else { return None };
    let direct = super::write_places::lexical_place_root(receiver) == Some(destination);
    if !direct || binding(value) != Some(&name.name) { return None; }
    Some((super::write_places::unparen(selected), action.span))
}

#[derive(Debug)]
pub(super) struct OwnedParameterResultSite {
    function: Span,
    call: Span,
    parameter: u16,
    binder: Text,
    input: Text,
    method: Text,
    pub(super) protocol: Option<Text>,
    store: Option<Span>,
    pending: Option<ReceiverResultCondition>,
}

/// Find the selected call whose value is transferred to the caller. A tuple
/// may transfer that result alongside the original inputs, in either order.
/// Other work in the body and repeated uses of the result require their own
/// derivation. The checked method and its concrete receiver are resolved below.
fn returned_parameter_method(function: &FunctionDecl) -> Option<(&Expr, Option<Span>)> {
    let (tail, local) = match function.body.as_ref()? {
        FunctionBody::Expr(value) => (value, None),
        FunctionBody::Block(block) => {
            if let Some((selected, store)) = accumulated_parameter_method(function, block) {
                return Some((selected, Some(store)));
            }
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
    selected.map(|read| (read, None))
}

impl OwnedParameterResultSite {
    pub(super) fn for_function(function: &FunctionDecl) -> Option<Self> {
        if !(needs_checked_consumed_results(function) || verum_ast::source_signature::needs_checked_parameter_writes(function))
            || function.is_async || function.is_unsafe || function.is_generator || function.is_variadic
        {
            return None;
        }
        let (call, store) = returned_parameter_method(function)?;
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
            store,
            pending: None,
        })
    }

    pub(super) fn matches(&self, requirement: &ReceiverResultRequirement) -> bool {
        requirement.binding == ReceiverResultBinding::BorrowedParameter(self.parameter)
            && requirement.method == self.method
    }
}

impl TypeChecker {
    pub(super) fn owned_parameter_scope(&self, function: &FunctionDecl) -> Option<OwnedParameterScope> {
        if !(needs_checked_consumed_results(function) || verum_ast::source_signature::needs_checked_parameter_writes(function))
            || function.is_async || function.is_unsafe || function.is_generator || function.is_variadic
        { return None; }
        let owned: Set<_> = if function.is_method() {
            mutable_input_binders(function)
        } else {
            function.params.iter().filter_map(|input| {
                let FunctionParamKind::Regular { ty, .. } = &input.kind else { return None };
                let TypeKind::Path(path) = &ty.kind else { return None };
                Some(path.as_ident()?.as_str())
            }).collect()
        };
        let parameters: Map<_, _> = function.generics.iter().enumerate().filter_map(|(index, binder)| {
            let GenericParamKind::Type { name, .. } = &binder.kind else { return None };
            if !owned.contains(&name.as_str()) { return None; }
            let Type::Var(variable) = self.ctx.lookup_type(name.as_str())? else { return None };
            Some((*variable, u16::try_from(index).ok()?))
        }).collect();
        (!parameters.is_empty()).then_some(OwnedParameterScope { function: function.span, parameters })
    }

    /// Only the selected implementation can discharge an accumulation which
    /// discards its input. Runtime-dispatched storage owns its operation
    /// independently of any empty source body.
    fn accumulator_discards_input(&self, span: Span) -> bool {
        let Some(Type::Reference { inner, .. }) = self.type_registry.declared_receiver(span) else {
            return false;
        };
        let Some((owner, _)) = self.conversion_nominal_head(inner) else { return false };
        if self.declared_runtime_storage_carrier(&owner).is_some() { return false; }
        let Some((_, function)) = self.type_registry.callable_declaration(span) else { return false };
        super::callable_properties::has_explicit_source_semantics(function)
            && matches!(&function.body, Some(FunctionBody::Block(body)) if body.stmts.is_empty() && body.expr.is_none())
    }

    pub(super) fn finish_accumulated_result(&mut self) {
        let Some(site) = self.source_type_registration.owned_parameter_result_site.as_mut() else { return };
        let Some((store, condition)) = site.store.zip(site.pending.take()) else { return };
        let function = site.function;
        if !self.accumulator_discards_input(store) {
            self.type_registry.retain_borrowed_parameter_result(function, condition);
        }
    }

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
        let conditions = checked_static_borrowed_parameter_results(function)
            .or_else(|| verum_ast::source_signature::checked_implementation_parameter_results(function))
            .ok_or_else(invalid)?;
        if conditions.is_empty() { return Ok(()); }
        let formals = function.params.as_slice().get(usize::from(function.is_method())..).ok_or_else(invalid)?;
        if arguments.len() != formals.len() { return Err(invalid()); }
        let binders: Map<_, _> = function.generics.iter().enumerate().filter_map(|(index, binder)| {
            let GenericParamKind::Type { name, .. } = &binder.kind else { return None };
            Some((name.as_str(), u16::try_from(index).ok()?))
        }).collect();
        let mut inputs: Map<u16, &Type> = Map::new();
        for (parameter, actual) in formals.iter().zip(arguments) {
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
        self.parameter_requirements(function, scheme, false)
    }

    pub(super) fn resolve_owned_parameter_site(&mut self, function: &FunctionDecl, scheme: &TypeScheme) -> Result<()> {
        let Some(site) = self.source_type_registration.owned_parameter_result_site.as_ref() else { return Ok(()) };
        let pending;
        let requirements = if site.store.is_some() {
            pending = self.parameter_requirements(function, scheme, true)?;
            &pending
        } else {
            &scheme.receiver_results
        };
        let protocol = requirements.iter().find(|condition| site.matches(condition))
            .map(|condition| condition.protocol.clone());
        self.source_type_registration.owned_parameter_result_site.as_mut().unwrap().protocol = protocol;
        Ok(())
    }

    fn parameter_requirements(
        &self, function: &FunctionDecl, scheme: &TypeScheme, selecting_store: bool,
    ) -> Result<List<ReceiverResultRequirement>> {
        let candidate = OwnedParameterResultSite::for_function(function);
        let mut selections = List::new();
        for condition in checked_borrowed_parameter_results(function)
            .or_else(|| verum_ast::source_signature::checked_static_borrowed_parameter_results(function))
            .or_else(|| verum_ast::source_signature::checked_implementation_parameter_results(function))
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
            && (site.store.is_none() || selecting_store)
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
        let accumulate = site.store.is_some();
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
        if accumulate {
            self.source_type_registration.owned_parameter_result_site.as_mut()?.pending = Some(condition);
        } else {
            self.type_registry.retain_borrowed_parameter_result(function, condition);
        }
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
            && self.closure_return_depth().is_none()
            && self.type_registry.callable_declaration(site).is_some()
            && let Some(scope) = &self.source_type_registration.owned_parameter_scope
            && let Some(parameter) = scope.parameters.get(variable)
        {
            self.type_registry.retain_borrowed_parameter_result(scope.function, ReceiverResultCondition {
                parameter: *parameter, protocol: requirement.protocol.clone(), method: requirement.method.clone(),
            });
            return Ok(());
        }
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
