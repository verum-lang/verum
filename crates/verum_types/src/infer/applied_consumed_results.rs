use super::TypeChecker;
use super::callable_properties::MAX_SOURCE_CALL_STEPS;
use crate::context::{ReceiverResultBinding, ReceiverResultRequirement};
use crate::core_metadata::ReceiverKind;
use crate::{Type, TypeError, TypeVar};
use verum_ast::ty::{ConsumedApplicationCondition, ConsumedApplicationPart, GenericParamKind};
use verum_ast::{FunctionDecl, Span};
use verum_common::{List, Map, Text};

#[derive(Debug)]
pub(super) struct AppliedConsumptionScope {
    pub function: Span,
    binders: Map<TypeVar, u16>,
    pub(super) delegated_call: Option<Span>,
}

fn invalid(span: Span, reason: &str) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E312".into(),
        msg: reason.into(),
        span,
    }
}

impl TypeChecker {
    /// A consuming implementation can delegate its entire result to the
    /// selected method of an owned field, passing on its ordinary operands.
    pub(crate) fn delegated_field_call(function: &FunctionDecl) -> Option<Span> {
        use super::callable_properties::forwarded_parameter_index;
        use super::write_places::unparen;
        use verum_ast::ExprKind;
        if !super::callable_properties::has_explicit_source_semantics(function)
            || !verum_ast::source_signature::can_delegate_receiver_result(function)
        {
            return None;
        }
        let value = unparen(Self::source_forwarding_expression(function)?);
        let ExprKind::MethodCall { receiver, args, type_args, .. } = &value.kind else { return None };
        let ExprKind::Field { expr: base, .. } = &unparen(receiver).kind else { return None };
        let ExprKind::Path(path) = &unparen(base).kind else { return None };
        if !matches!(path.segments.as_slice(), [verum_ast::ty::PathSegment::SelfValue])
            && !path.as_ident().is_some_and(|name| name.as_str() == "self")
        {
            return None;
        }
        (type_args.is_empty() && args.len().checked_add(1) == Some(function.params.len())
            && args.iter().enumerate().all(|(index, arg)| forwarded_parameter_index(function, arg) == Some(index + 1)))
            .then_some(value.span)
    }

    pub(super) fn delegated_field_parameter(&self, receiver: &Type, call: Span) -> Option<(Span, u16)> {
        let scope = self.source_type_registration.applied_consumption.as_ref()?;
        let Type::Var(binder) = receiver else { return None };
        if scope.delegated_call != Some(call) || !self.unifier.is_rigid(*binder) { return None; }
        Some((scope.function, *scope.binders.get(binder)?))
    }

    /// A receiver packet addresses the declaration, even when the method
    /// body sees an expanded alias with reordered or fixed arguments.
    pub(super) fn implementation_receiver_binders(
        block: &verum_ast::decl::ImplDecl,
        owner: &indexmap::IndexMap<Text, Type>,
    ) -> crate::Result<Option<Map<TypeVar, u16>>> {
        use verum_ast::decl::ImplKind;
        use verum_ast::ty::TypeKind;

        let ImplKind::Protocol { for_type, .. } = &block.kind else { return Ok(None) };
        let TypeKind::Generic { args, .. } = &for_type.kind else { return Ok(None) };
        let Some(slots) = verum_ast::source_signature::implementation_receiver_slots(block)
        else { return Ok(None) };

        let missing = || invalid(for_type.span, "invalid declared receiver parameter slot");
        let mut binders = Map::new();
        for index in slots {
            let argument = args.get(index)
                .and_then(|argument| argument.type_for_declared_slot())
                .ok_or_else(missing)?;
            let TypeKind::Path(path) = argument.kind else { return Err(missing()) };
            let name = &path.as_ident().ok_or_else(missing)?.name;
            let Some(Type::Var(variable)) = owner.get(name) else { return Err(missing()) };
            let slot = u16::try_from(index).map_err(|_| missing())?;
            if binders.insert(*variable, slot).is_some() {
                return Err(missing());
            }
        }
        Ok(Some(binders))
    }

    pub(in crate::infer) fn applied_consumption_scope(
        &self,
        function: &FunctionDecl,
    ) -> Option<AppliedConsumptionScope> {
        use verum_ast::source_signature::{needs_checked_consumed_results, needs_checked_slot_applications};
        if self.in_impl_block {
            let delegated_call = Self::delegated_field_call(function);
            let owner_has_type_vars = matches!(
                self.current_self_type.as_ref(),
                Some(Type::Named { args, .. } | Type::Generic { args, .. })
                    if args.iter().any(|arg| matches!(arg, Type::Var(_)))
            );
            if !owner_has_type_vars
                && !function.generics.is_empty()
                && !function.is_async
                && !function.is_generator
                && !function.is_unsafe
                && !function.is_variadic
                && function.extern_abi.is_none()
            {
                let mut binders = Map::new();
                for (index, parameter) in function.generics.iter().enumerate() {
                    if let GenericParamKind::Type { name, .. } = &parameter.kind {
                        let Type::Var(binder) = self.ctx.lookup_type(name.name.as_str())? else {
                            return None;
                        };
                        binders.insert(*binder, u16::try_from(index).ok()?);
                    }
                }
                if !binders.is_empty() {
                    return Some(AppliedConsumptionScope {
                        function: function.span,
                        binders,
                        delegated_call: None,
                    });
                }
            }
            if self.in_inherent_impl || (delegated_call.is_none() && (!function.generics.is_empty()
                || !function.params.first().is_some_and(|p| matches!(p.kind, verum_ast::FunctionParamKind::SelfRefMut)))) {
                return None;
            }
            if let Some(binders) = &self.source_type_registration.implementation_receiver_binders {
                return Some(AppliedConsumptionScope {
                    function: function.span,
                    binders: binders.clone(),
                    delegated_call,
                });
            }
            let (Type::Named { args, .. } | Type::Generic { args, .. }) = self.current_self_type.as_ref()? else {
                return None;
            };
            let mut binders = Map::new();
            for (index, argument) in args.iter().enumerate() {
                if let Type::Var(binder) = argument
                    && binders.insert(*binder, u16::try_from(index).ok()?).is_some() { return None; }
            }
            if binders.is_empty() { return None; }
            return Some(AppliedConsumptionScope { function: function.span, binders, delegated_call });
        }
        if !(needs_checked_consumed_results(function) || needs_checked_slot_applications(function)) {
            return None;
        }
        let mut binders = Map::new();
        for (index, parameter) in function.generics.iter().enumerate() {
            if let GenericParamKind::Type { name, .. } = &parameter.kind {
                let Type::Var(binder) = self.ctx.lookup_type(name.name.as_str())? else {
                    return None;
                };
                binders.insert(*binder, u16::try_from(index).ok()?);
            }
        }
        Some(AppliedConsumptionScope {
            function: function.span,
            binders,
            delegated_call: None,
        })
    }

    /// A declaration can select an implementation using a type supplied by its
    /// importer. Load the same instantiated prerequisites before checking that
    /// implementation in the declaring module. Selection is repeated there.
    pub(in crate::infer) fn load_selected_result_prerequisites(
        &self,
        checker: &mut TypeChecker,
        receiver: &Type,
        bound: &crate::protocol::ProtocolBound,
        site: Span,
    ) -> crate::Result<()> {
        enum Step {
            Check(Type, crate::protocol::ProtocolBound),
            Loaded(Type, crate::protocol::ProtocolBound),
        }
        let invalid = |message| invalid(site, message);
        let mut pending = List::from_single(Step::Check(receiver.clone(), bound.clone()));
        let mut active = List::new();
        let mut completed = List::new();
        let mut budget = MAX_SOURCE_CALL_STEPS;
        while let Some(step) = pending.pop() {
            budget = budget
                .checked_sub(1)
                .ok_or_else(|| invalid("too many applied receiver implementation prerequisites"))?;
            let (subject, constraint) = match step {
                Step::Check(subject, constraint) => (subject, constraint),
                Step::Loaded(subject, constraint) => {
                    active.pop();
                    checker.load_source_bound_implementations(
                        &subject,
                        &constraint,
                        &[],
                        &Default::default(),
                        site,
                    )?;
                    completed.push((subject, constraint));
                    continue;
                }
            };
            if completed
                .iter()
                .any(|(ty, known)| ty == &subject && known == &constraint)
            {
                continue;
            }
            if active
                .iter()
                .any(|(ty, known)| ty == &subject && known == &constraint)
            {
                return Err(invalid(
                    "cyclic applied receiver implementation prerequisites",
                ));
            }
            let registry = self.protocol_checker.read();
            let prerequisites = if constraint.is_negative {
                None
            } else {
                registry.find_impl_for_instantiation(
                    &subject,
                    &constraint.protocol,
                    &constraint.args,
                )
            };
            active.push((subject.clone(), constraint.clone()));
            pending.push(Step::Loaded(subject.clone(), constraint.clone()));
            if prerequisites.is_some()
                && let Some(declaration) = registry.lookup_protocol(&constraint.protocol)
                && !declaration.super_protocols.is_empty()
            {
                let scope = match &declaration.constraints {
                    crate::protocol::ProtocolConstraints::Declared { .. } => declaration.constraints
                        .application(&subject, &constraint.args).map_err(|why| TypeError::OtherWithCodeSpanned {
                            code: "E312".into(), msg: why, span: site,
                        })?,
                    _ if declaration.type_params.is_empty() && constraint.args.is_empty() => Default::default(),
                    _ => return Err(invalid("an inherited result requires its protocol parameter bindings")),
                };
                if declaration.super_protocols.len() > budget.saturating_sub(pending.len()) {
                    return Err(invalid("too many inherited receiver implementation prerequisites"));
                }
                for parent in &declaration.super_protocols {
                    if !parent.is_negative {
                        let parent = parent.try_apply_subst(&scope).map_err(|why| TypeError::OtherWithCodeSpanned {
                            code: "E312".into(), msg: why, span: site,
                        })?;
                        pending.push(Step::Check(subject.clone(), parent));
                    }
                }
            }
            if let Some((implementation, substitution)) = prerequisites {
                for clause in &implementation.where_clauses {
                    if clause.bounds.len() > budget.saturating_sub(pending.len()) {
                        return Err(invalid(
                            "too many applied receiver implementation prerequisites",
                        ));
                    }
                    let clause = clause.try_apply_subst(&substitution).map_err(|why| {
                        TypeError::OtherWithCodeSpanned {
                            code: "E312".into(),
                            msg: why,
                            span: site,
                        }
                    })?;
                    for required in clause.bounds {
                        pending.push(Step::Check(clause.ty.clone(), required));
                    }
                }
            }
        }
        Ok(())
    }

    /// Only the primitive registration can publish a builtin leaf. A user
    /// declaration with the same leaf name retains its qualified identity.
    fn application_builtin_name<'a>(&self, ty: &'a Type) -> Option<&'a str> {
        let name = ty.primitive_name().or_else(|| match ty {
            Type::Named { path, args } if args.is_empty() => Some(path.as_ident()?.name.as_str()),
            _ => None,
        })?;
        (verum_ast::source_signature::application_builtin(name)
            && self.ctx.builtin_type_definition(name) == Some(ty)).then_some(name)
    }

    pub(super) fn receiver_application(
        &self,
        subject: &Type,
        binders: &Map<TypeVar, u16>,
    ) -> Option<List<ConsumedApplicationPart>> {
        enum Work<'a> {
            Type(&'a Type, usize),
            Nominal(Text, u16),
        }
        let mut parts = List::new();
        let mut pending = List::from_single(Work::Type(subject, 1));
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let mut binder = false;
        while let Some(step) = pending.pop() {
            remaining = remaining.checked_sub(1)?;
            if let Work::Type(ty, _) = &step
                && let Some(name) = self.application_builtin_name(ty)
            {
                parts.push(ConsumedApplicationPart::Builtin(name.into()));
                continue;
            }
            match step {
                Work::Nominal(owner, arguments) => {
                    parts.push(ConsumedApplicationPart::Nominal { owner, arguments })
                }
                Work::Type(Type::Var(variable), _) => {
                    parts.push(ConsumedApplicationPart::Parameter(
                        *binders.get(variable)?,
                    ));
                    binder = true;
                }
                Work::Type(ty @ (Type::Named { args, .. } | Type::Generic { args, .. }), depth) => {
                    if depth > 128 || args.len() >= remaining.saturating_sub(pending.len()) {
                        return None;
                    }
                    let owner = self
                        .get_exact_type_name(ty)
                        .filter(|name| name.contains("."))?;
                    pending.push(Work::Nominal(owner, u16::try_from(args.len()).ok()?));
                    pending.extend(args.iter().rev().map(|arg| Work::Type(arg, depth + 1)));
                }
                Work::Type(_, _) => return None,
            }
        }
        (binder && matches!(parts.last(), Some(ConsumedApplicationPart::Nominal { arguments, .. }) if *arguments > 0)).then_some(parts)
    }

    /// Check the ordinary selected declaration before recording its nominal
    /// receiver. The free function owns every binder named by the packet.
    pub(in crate::infer) fn defer_applied_consumption(
        &mut self,
        receiver: &Type,
        protocol: &verum_ast::Path,
        member: &Text,
        signature: &Type,
        site: Span,
    ) -> crate::Result<bool> {
        if self.source_type_registration.applied_consumption.as_ref().is_some_and(|scope| scope.delegated_call.is_some()) {
            return Ok(false);
        }
        if !matches!(receiver, Type::Named { args, .. } | Type::Generic { args, .. } if !args.is_empty())
        {
            return Ok(false);
        }
        let Type::Function {
            params,
            return_type,
            ..
        } = signature
        else {
            return Ok(false);
        };
        let owner = {
            let protocols = self.protocol_checker.read();
            let Some(declaration) = protocols.lookup_protocol(protocol) else {
                return Ok(false);
            };
            let Some(method) = declaration.methods.get(member) else {
                return Ok(false);
            };
            if !method.has_default
                || method.receiver_kind() != Some(ReceiverKind::SelfValue)
                || method.is_async
                || !method.context_requirements.is_empty()
                || method.scope.as_ref().is_none_or(|scope| {
                    !scope.checks_consumed_result
                        || scope.requires_unsafe
                        || scope.is_generator
                        || scope.is_variadic
                        || scope.extern_abi.is_some()
                })
                || !declaration
                    .source_parameters
                    .as_ref()
                    .is_some_and(|parameters| parameters.is_empty())
            {
                return Ok(false);
            }
            declaration.name.clone()
        };
        if self.source_type_registration.checking_callable_evidence
            && self.source_type_registration.applied_consumption.is_none()
        {
            return Ok(false);
        }
        let scope = self
            .source_type_registration
            .applied_consumption
            .as_ref()
            .ok_or_else(|| {
                invalid(
                    site,
                    "the declaration cannot retain the applied receiver of this consuming result",
                )
            })?;
        let condition = ConsumedApplicationCondition {
            receiver: self.receiver_application(receiver, &scope.binders).ok_or_else(|| invalid(site, "cannot retain the applied receiver of this consuming result in its type telescope"))?,
            protocol: owner,
            method: member.clone(),
            arguments: u16::try_from(params.len()).map_err(|_| invalid(site, "too many value arguments on a consuming method"))?,
        };
        self.type_registry
            .retain_consumed_application(scope.function, condition);
        Ok(true)
    }

    pub(super) fn borrowed_input_member(&self, protocol: &Text, method: &Text) -> bool {
        let protocols = self.protocol_checker.read();
        protocols.lookup_protocol(&Self::text_to_path(protocol))
            .filter(|owner| owner.source_parameters.as_ref().is_some_and(|parameters| parameters.is_empty()))
            .and_then(|declaration| declaration.methods.get(method))
            .is_some_and(|selected| {
                selected.receiver_kind() == Some(ReceiverKind::SelfRef)
                    && !selected.is_async && selected.context_requirements.is_empty()
                    && selected.type_param_names.is_empty()
                    && selected.scope.as_ref().is_some_and(|scope|
                        !scope.requires_unsafe && !scope.is_generator && !scope.is_variadic && scope.extern_abi.is_none())
                    && matches!(&selected.ty, Type::Function { params, contexts, .. }
                        if params.is_empty() && contexts.as_ref().is_none_or(|values| values.is_empty()))
            })
    }

    /// A checked call can require a borrowed operation on a type whose
    /// value was sampled locally. A binder names the caller's type, not the
    /// storage of the particular value passed to the borrowed operation.
    pub(super) fn defer_borrowed_input(
        &mut self,
        subject: &Type,
        projection: Option<(&Text, &Text)>,
        protocol: &Text,
        method: &Text,
        site: Span,
    ) -> bool {
        if self.closure_return_depth().is_some()
            || self.type_registry.callable_declaration(site).is_none()
            || !self.borrowed_input_member(protocol, method)
        {
            return false;
        }
        let Some(scope) = &self.source_type_registration.applied_consumption else {
            return false;
        };
        let function = scope.function;
        let mut result = None;
        if let Type::Var(variable) = subject
            && self.unifier.is_rigid(*variable)
            && let Some(&parameter) = scope.binders.get(variable)
        {
            result = Some((
                parameter,
                projection.map(|(owner, name)| (owner.clone(), name.clone())),
            ));
        } else if projection.is_none() {
            let premises = self.caller_protocol_premises();
            let mut remaining = MAX_SOURCE_CALL_STEPS;
            if let Some((receiver, name)) = subject.ordinary_projection()
                && let Type::Var(variable) = receiver
                && self.unifier.is_rigid(*variable)
                && let Some(&parameter) = scope.binders.get(variable)
            {
                let member = Text::from(name);
                let Ok(Some(owner)) = self
                    .protocol_checker
                    .read()
                    .associated_projection_owner(receiver, &member, &premises)
                else {
                    return false;
                };
                if !owner.args.is_empty() {
                    return false;
                }
                result = Some((
                    parameter,
                    Some((self.path_to_string(&owner.protocol), member)),
                ));
            }
            for clause in &premises {
                let Some(left) = remaining.checked_sub(clause.bounds.len().saturating_add(1))
                else {
                    return false;
                };
                remaining = left;
                let Type::Var(variable) = &clause.ty else {
                    continue;
                };
                let Some(&parameter) = scope.binders.get(variable) else {
                    continue;
                };
                if !self.unifier.is_rigid(*variable) {
                    continue;
                }
                for bound in &clause.bounds {
                    if bound.is_negative || !bound.args.is_empty() {
                        continue;
                    }
                    let Some(left) = remaining.checked_sub(bound.associated_types.len()) else {
                        return false;
                    };
                    remaining = left;
                    for (member, assigned) in &bound.associated_types {
                        if !self.types_equivalent(assigned, subject) {
                            continue;
                        }
                        let Ok(Some(owner)) = self
                            .protocol_checker
                            .read()
                            .associated_projection_owner(&clause.ty, member, &premises)
                        else {
                            return false;
                        };
                        if !owner.args.is_empty() {
                            return false;
                        }
                        let found = (
                            parameter,
                            Some((self.path_to_string(&owner.protocol), member.clone())),
                        );
                        if result.as_ref().is_some_and(|previous| previous != &found) {
                            return false;
                        }
                        result = Some(found);
                    }
                }
            }
        }
        let Some((parameter, projection)) = result else {
            return false;
        };
        self.type_registry.retain_consumed_application(
            function,
            ConsumedApplicationCondition {
                receiver: List::from_single(ConsumedApplicationPart::BorrowedInput {
                    parameter,
                    projection,
                    implementation_method: None,
                }),
                protocol: protocol.clone(),
                method: method.clone(),
                arguments: 0,
            },
        );
        true
    }

    pub(super) fn restore_applied_receiver(
        &self,
        function: &FunctionDecl,
        parts: &[ConsumedApplicationPart],
    ) -> Option<Type> {
        self.restore_selected_application(parts, |index| {
            let parameter = function.generics.get(usize::from(index))?;
            let GenericParamKind::Type { name, .. } = &parameter.kind else { return None; };
            self.ctx.lookup_type(name.name.as_str()).cloned()
        })
    }

    pub(super) fn restore_selected_application(
        &self, parts: &[ConsumedApplicationPart], parameter_value: impl Fn(u16) -> Option<Type>,
    ) -> Option<Type> {
        if parts.len() > MAX_SOURCE_CALL_STEPS {
            return None;
        }
        let mut values = List::new();
        for part in parts {
            let value = match part {
                ConsumedApplicationPart::Builtin(name) => {
                    let builtin = self.ctx.builtin_type_definition(name)?;
                    if self.application_builtin_name(builtin)? != name.as_str() { return None; }
                    builtin.clone()
                }
                ConsumedApplicationPart::BorrowedInput { parameter, .. } if parts.len() == 1 => {
                    parameter_value(*parameter)?
                }
                ConsumedApplicationPart::BorrowedInput { .. } => return None,
                ConsumedApplicationPart::Parameter(index) => {
                    parameter_value(*index)?
                }
                ConsumedApplicationPart::Nominal { owner, arguments } => {
                    let count = usize::from(*arguments);
                    let arity = self.recorded_type_arity(owner.as_str()).or_else(|| {
                        if let Some((declaration, source)) =
                            self.declaring_source_type_declaration(owner.as_str())
                        {
                            (format!("{source}.{}", declaration.name.name) == owner.as_str())
                                .then_some(declaration.generics.len())
                        } else {
                            let descriptor = Self::metadata_type_with_declaring_key(
                                self.core_metadata.as_ref()?,
                                owner,
                            )?;
                            Some(descriptor.generic_params.len())
                        }
                    });
                    if arity != Some(count) {
                        return None;
                    }
                    let start = values.len().checked_sub(count)?;
                    Type::Named {
                        path: Self::text_to_path(owner),
                        args: values.split_off(start),
                    }
                }
            };
            values.push(value);
        }
        if values.len() != 1 {
            return None;
        }
        values.pop()
    }

    pub(in crate::infer) fn applied_receiver_requirements(
        &self,
        function: &FunctionDecl,
    ) -> crate::Result<List<ReceiverResultRequirement>> {
        let published = verum_ast::source_signature::checked_consumed_applications(function)
            .unwrap_or_default();
        let inferred = if function.body.is_some()
            && (!function.is_method() || !function.generics.is_empty())
        {
            self.type_registry
                .inferred_consumed_applications(function.span)
        } else {
            &[]
        };
        let mut requirements = List::new();
        for condition in published.iter().chain(inferred) {
            let subject = self.restore_applied_receiver(function, &condition.receiver).ok_or_else(||
                invalid(function.span, "unknown declaration, type binder or arity in an applied consuming receiver"))?;
            let member = ReceiverResultRequirement {
                consuming_arguments: Some(condition.arguments),
                binding: ReceiverResultBinding::Application(condition.receiver.clone()),
                subject,
                protocol: condition.protocol.clone(),
                method: condition.method.clone(),
                input_name: None,
            };
            if !requirements.contains(&member) {
                requirements.push(member);
            }
        }
        Ok(requirements)
    }
}
