//! Deferred checks for selected protocol results returned by an owning closure.
use super::{MAX_SOURCE_CALL_STEPS, TypeChecker, forwarded_parameter_index};
use crate::context::{ReturnedValue, ReturnedValueNode};
use crate::core_metadata::ReceiverKind;
use crate::type_registry::BoundMember;
use crate::{Type, TypeError};
use verum_ast::{ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, PatternKind, Span};
use verum_common::{List, Map, Set, Shared, Text};

/// The declared input whose shared method supplies a value in the returned
/// computation. A captured factory argument and an invocation argument have
/// different lifetimes even when they have the same generic type.
pub(super) struct ReceiverResultCall<'a> {
    pub outer: Option<usize>,
    pub span: Span,
    pub method: &'a Text,
    input: &'a Text,
    binder: &'a Text,
}

fn simple_binding(pattern: &verum_ast::Pattern) -> Option<&Text> {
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

fn leaves_input_visible(pattern: &verum_ast::Pattern, local: &Text) -> bool {
    match &pattern.kind {
        PatternKind::Ident {
            name,
            subpattern: None,
            ..
        } => &name.name != local,
        PatternKind::Wildcard => true,
        _ => false,
    }
}

fn return_block_keeps_inputs(
    block: &verum_ast::Block,
    function: &FunctionDecl,
    parameters: &[verum_ast::expr::ClosureParam],
    remaining: &mut usize,
) -> Option<bool> {
    let mut patterns = List::new();
    *remaining = remaining.checked_sub(block.stmts.len())?;
    for statement in &block.stmts {
        let verum_ast::StmtKind::Let {
            pattern,
            value: Some(_),
            ..
        } = &statement.kind
        else {
            return Some(false);
        };
        patterns.push(pattern);
    }
    while let Some(pattern) = patterns.pop() {
        *remaining = remaining.checked_sub(1)?;
        match &pattern.kind {
            PatternKind::Wildcard => {}
            PatternKind::Tuple(items) if items.len() <= *remaining => patterns.extend(items.iter()),
            PatternKind::Ident {
                name,
                subpattern: None,
                ..
            } => {
                *remaining = remaining
                    .checked_sub(function.params.len().saturating_add(parameters.len()))?;
                let outside = function.params.iter().all(|param| {
                    matches!(&param.kind, FunctionParamKind::Regular { pattern, .. }
                        if leaves_input_visible(pattern, &name.name))
                });
                if !outside
                    || !parameters
                        .iter()
                        .all(|param| leaves_input_visible(&param.pattern, &name.name))
                {
                    return Some(false);
                }
            }
            _ => return Some(false),
        }
        if patterns.len() > *remaining {
            return None;
        }
    }
    Some(true)
}

/// Syntax identifies candidate return sites. The bound declaration, selected
/// receiver, rigid input type and lifetime are checked in the declaring scope.
pub(super) fn captured_result_calls(function: &FunctionDecl) -> List<ReceiverResultCall<'_>> {
    let value = match function.body.as_ref() {
        Some(FunctionBody::Block(block)) if block.stmts.is_empty() => block.expr.as_deref(),
        Some(FunctionBody::Expr(value)) => Some(value),
        _ => None,
    };
    let Some(value) = value else {
        return List::new();
    };
    let mut pending = List::from_single((value, None::<(bool, &[verum_ast::expr::ClosureParam])>));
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
            ExprKind::Block(block) => {
                match return_block_keeps_inputs(
                    block,
                    function,
                    closure.map_or(&[], |(_, params)| params),
                    &mut remaining,
                ) {
                    None => return List::new(),
                    Some(false) => continue,
                    Some(true) => {}
                }
                if let Some(tail) = block.expr.as_deref() {
                    pending.push((tail, closure))
                }
            }
            ExprKind::Paren(inner) => pending.push((inner.as_ref(), closure)),
            ExprKind::Tuple(items) if items.len() <= remaining => {
                pending.extend(items.iter().map(|item| (item, closure)))
            }
            ExprKind::Record {
                fields, base: None, ..
            } if fields.len() <= remaining => pending.extend(
                fields
                    .iter()
                    .filter_map(|field| field.value.as_ref())
                    .map(|field| (field, closure)),
            ),
            ExprKind::Closure {
                move_,
                async_: false,
                contexts,
                params,
                body,
                ..
            } if closure.is_none() && contexts.is_empty() => {
                pending.push((body.as_ref(), Some((*move_, params.as_slice()))));
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } if args.is_empty() && type_args.is_empty() => {
                let Some((captures, parameters)) = closure else {
                    continue;
                };
                let ExprKind::Path(path) = &super::write_places::unparen(receiver).kind else {
                    continue;
                };
                let Some(name) = path.as_ident() else {
                    continue;
                };
                let Some(next) =
                    remaining.checked_sub(parameters.len().saturating_add(function.params.len()))
                else {
                    return List::new();
                };
                remaining = next;
                if parameters.iter().any(|param| {
                    !matches!(
                        param.pattern.kind,
                        PatternKind::Ident {
                            subpattern: None,
                            ..
                        } | PatternKind::Wildcard
                    )
                }) {
                    continue;
                }
                let invocation_input = parameters.iter().find(|parameter| {
                    matches!(&parameter.pattern.kind, PatternKind::Ident { name: local, .. }
                        if local.name == name.name)
                });
                let input = if let Some(parameter) = invocation_input {
                    simple_binding(&parameter.pattern)
                        .zip(parameter.ty.as_ref())
                        .map(|(input, ty)| (None, input, ty))
                } else if captures {
                    forwarded_parameter_index(function, receiver).and_then(|index| {
                        let FunctionParamKind::Regular { pattern, ty, .. } =
                            &function.params[index].kind
                        else {
                            return None;
                        };
                        Some((Some(index), simple_binding(pattern)?, ty))
                    })
                } else {
                    None
                };
                let Some((outer, input, ty)) = input else {
                    continue;
                };
                let verum_ast::TypeKind::Path(binder) = &ty.kind else {
                    continue;
                };
                if let Some(binder) = binder.as_ident() {
                    calls.push(ReceiverResultCall {
                        outer,
                        input,
                        binder: &binder.name,
                        span: value.span,
                        method: &method.name,
                    });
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
    /// Only a whole, direct forwarding call can currently publish a premise
    /// discovered in another generic declaration. Both the called expression
    /// and its complete parameters are available to an independent importer.
    pub(in crate::infer) fn receiver_result_forwarder(
        &self,
        function: &FunctionDecl,
    ) -> Option<crate::infer::source_type_registration::ReceiverResultForwarder> {
        use crate::infer::source_type_registration::ReceiverResultForwarder;
        if (self.in_impl_block && !Self::is_static_result_forwarder(function))
            || function.generics.is_empty() {
            return None;
        }
        let value = Self::source_forwarding_expression(function)?;
        // A constructor can take the result of a zero-argument generic factory.
        // The inner call has already selected its own receiver-result obligations.
        let factory = if function.params.is_empty()
            && verum_ast::source_signature::needs_checked_receiver_results(function)
            && let ExprKind::Call { func, args, .. } = &value.kind
            && matches!(func.kind, ExprKind::Path(_))
            && let [argument] = args.as_slice()
            && let argument = super::write_places::unparen(argument)
            && matches!(&argument.kind, ExprKind::Call { func, args, .. }
                if matches!(func.kind, ExprKind::Path(_)) && args.is_empty())
        {
            Some(argument)
        } else {
            None
        };
        let call = factory.unwrap_or(value);
        let callee = match &call.kind {
            ExprKind::Call {func, args, ..} if matches!(func.kind, ExprKind::Path(_))
                && args.len() <= MAX_SOURCE_CALL_STEPS
                && args.iter().all(|arg| forwarded_parameter_index(function, arg).is_some()) => func.span,
            ExprKind::MethodCall {receiver, args, ..} if args.len() <= MAX_SOURCE_CALL_STEPS
                && forwarded_parameter_index(function, receiver).is_some()
                && args.iter().all(|argument| forwarded_parameter_index(function, argument).is_some()) => receiver.span,
            _ => return None,
        };
        let mut parameters = Map::new();
        for (index, parameter) in function.generics.iter().enumerate() {
            if let verum_ast::ty::GenericParamKind::Type { name, .. } = &parameter.kind
                && let Some(Type::Var(variable)) = self.ctx.lookup_type(name.name.as_str())
            {
                parameters.insert(*variable, u16::try_from(index).ok()?);
            }
        }
        let owned_parameters = function.params.iter().filter_map(|input| {
            let FunctionParamKind::Regular { ty, .. } = &input.kind else { return None };
            let verum_ast::TypeKind::Path(path) = &ty.kind else { return None };
            let Type::Var(binder) = self.ctx.lookup_type(path.as_ident()?.as_str())? else { return None };
            parameters.contains_key(binder).then_some(*binder)
        }).collect();
        (!parameters.is_empty()).then_some(ReceiverResultForwarder {
            function: function.span,
            call: call.span,
            callee,
            shared_factory_argument: factory.is_some(),
            parameters,
            owned_parameters,
        })
    }

    pub(in crate::infer) fn captured_receiver_sites(
        function: &FunctionDecl,
    ) -> Map<Span, crate::infer::source_type_registration::CapturedResultSite> {
        use crate::infer::source_type_registration::CapturedResultSite;
        let mut sites = Map::new();
        if function.generics.is_empty() {
            return sites;
        }
        for call in captured_result_calls(function) {
            let Some(parameter) = function
                .generics
                .iter()
                .position(|parameter| {
                    matches!(&parameter.kind,
                verum_ast::ty::GenericParamKind::Type {name, ..} if &name.name == call.binder)
                })
                .and_then(|index| u16::try_from(index).ok())
            else {
                continue;
            };
            if sites
                .insert(
                    call.span,
                    CapturedResultSite {
                        function: function.span,
                        parameter,
                        binder: call.binder.clone(),
                        input: call.input.clone(),
                        method: call.method.clone(),
                        declared_protocol: None,
                    },
                )
                .is_some()
            {
                return Map::new();
            }
        }
        sites
    }

    /// Certify the selected call, independently of the method spelling that
    /// identified a candidate in the return expression.
    pub(in crate::infer) fn captured_receiver_payload(
        &mut self,
        receiver: &verum_ast::Expr,
        span: Span,
    ) -> Option<List<crate::ty::RecordReceiver>> {
        let Some(site) = self
            .source_type_registration
            .captured_result_sites
            .get(&span)
        else {
            return None;
        };
        if self.closure_return_depth().is_none() {
            return None;
        }
        let ExprKind::Path(path) = &receiver.kind else {
            return None;
        };
        let input = &path.as_ident()?.name;
        if site.input != *input {
            return None;
        }
        let Some(Type::Var(binder)) = self.ctx.lookup_type(site.binder.as_str()) else {
            return None;
        };
        let formal = &self.ctx.env.lookup(input)?.ty;
        if !self.unifier.is_rigid(*binder) || !self.types_equivalent(formal, &Type::Var(*binder)) {
            return None;
        }
        let Some(selected) = self.type_registry.bound_member(span) else {
            return None;
        };
        let Some(Type::Function {
            params,
            return_type,
            contexts,
            ..
        }) = self.type_registry.lookup_call_target(span)
        else {
            return None;
        };
        if !matches!(formal, Type::Var(_))
            || !self.types_equivalent(formal, &selected.receiver)
            || !self.types_equivalent(formal, return_type)
            || !params.is_empty()
            || contexts
                .as_ref()
                .is_some_and(|required| !required.is_empty())
            || selected.kind != ReceiverKind::SelfRef
            || !selected.arguments.is_empty()
            || site.method != selected.name
            || site.declared_protocol.as_ref() != Some(&selected.protocol)
        {
            return None;
        }
        let function = site.function;
        let condition = verum_ast::ty::ReceiverResultCondition {
            parameter: site.parameter,
            protocol: selected.protocol.clone(),
            method: selected.name.clone(),
        };
        let owned_slot = self.ctx.env.record_source(input, false)?;
        if !self.check_payload_origin_observation(&owned_slot, receiver.span) {
            return None;
        }
        let mut origins = self.ctx.env.reference_candidates(input);
        origins.retain(|origin| origin != &owned_slot);
        self.type_registry
            .retain_receiver_result_condition(function, condition);
        Some(origins)
    }

    pub(in crate::infer) fn selected_result_method(
        &self, scheme: &crate::context::TypeScheme, subject: crate::ty::TypeVar, name: &Text,
        required_protocol: Option<&Text>, span: Span,
    ) -> crate::Result<Option<(Text, crate::protocol::ProtocolMethod)>> {
        let actual = Type::Var(subject);
        let premises = super::call_obligations::declaration_premises(
            &scheme.var_protocol_bounds,
            &scheme.where_clauses,
        );
        let mut found = Map::new();
        for bound in scheme.var_protocol_bounds.get(&subject).into_iter().flatten().filter(|bound| !bound.is_negative) {
            let owner = self.path_to_string(&bound.protocol);
            let methods = self.applied_protocol_methods_in_hierarchy(
                &owner,
                &bound.args,
                super::protocol_methods::ProtocolMethodReceiver::DeclaredCall {
                    receiver: &actual,
                    premises: premises.as_slice(),
                },
                name,
                span,
            );
            let methods = match methods {
                Ok(methods) => methods,
                Err(_) if required_protocol.is_none() => continue,
                Err(error) => return Err(error),
            };
            for selected in methods {
                // Source selection names an explicit bound. A published condition
                // names the qualified owner, including a member inherited from it.
                if selected.arguments.is_empty() && required_protocol.map_or_else(
                    || selected.owner == owner, |required| required == &selected.owner,
                ) {
                    found.insert(selected.owner, selected.method);
                }
            }
        }
        Ok(if found.len() == 1 { found.into_iter().next() } else { None })
    }

    pub(in crate::infer) fn signature_receiver_results(
        &self,
        function: &FunctionDecl,
        scheme: &crate::context::TypeScheme,
    ) -> crate::Result<List<crate::context::ReceiverResultRequirement>> {
        use crate::context::ReceiverResultRequirement;
        let mut requirements = self.applied_receiver_requirements(function)?;
        requirements.extend(self.borrowed_parameter_requirements(function, scheme)?);
        requirements.extend(self.result_mutator_requirements(function, scheme)?);
        let mut selections: List<_> =
            verum_ast::source_signature::checked_receiver_results(function)
                .unwrap_or_default()
                .iter()
                .map(|condition| {
                    (
                        condition.parameter,
                        &condition.method,
                        Some(&condition.protocol),
                        None::<u16>,
                    )
                })
                .collect();
        if function.body.is_some() {
            for condition in self.type_registry.receiver_result_conditions(function.span) {
                if !selections.iter().any(|(slot, name, owner, consuming)| {
                    *slot == condition.parameter
                        && *name == &condition.method
                        && consuming.is_none()
                        && *owner == Some(&condition.protocol)
                }) {
                    selections.push((
                        condition.parameter,
                        &condition.method,
                        Some(&condition.protocol),
                        None::<u16>,
                    ));
                }
            }
        }
        let candidates = Self::captured_receiver_sites(function);
        for site in candidates.values() {
            if !selections
                .iter()
                .any(|(slot, name, _, consuming)| *slot == site.parameter && *name == &site.method && consuming.is_none())
            {
                selections.push((site.parameter, &site.method, None, None));
            }
        }
        // A source wrapper can already inherit a discovered premise while
        // its callee is being checked. Only completed bodies publish headers.
        let inferred = function.body.as_ref().map(|_| self.type_registry.inferred_consumed_results(function.span));
        for condition in verum_ast::source_signature::checked_consumed_results(function).into_iter().chain(inferred).flatten() {
            if let Some((index, arguments)) = condition.subject.parameter_call() {
                let selected = (index, &condition.method, Some(&condition.protocol), Some(arguments));
                if !selections.contains(&selected) { selections.push(selected); }
            }
        }
        for (parameter_index, method_name, required_protocol, consuming_arguments) in selections {
            let invalid = |reason: &str| TypeError::OtherWithCodeSpanned {
                code: "E312".into(),
                msg: format!("invalid receiver-result requirement for {method_name}: {reason}")
                    .into(),
                span: function.span,
            };
            let parameter = function
                .generics
                .get(usize::from(parameter_index))
                .ok_or_else(|| invalid("missing type parameter"))?;
            let verum_ast::ty::GenericParamKind::Type { name, .. } = &parameter.kind else {
                return Err(invalid("the named parameter is not a type"));
            };
            let Some(Type::Var(subject)) = self.ctx.lookup_type(name.name.as_str()) else {
                return Err(invalid(
                    "the type parameter has no declaration-owned binder",
                ));
            };
            let actual = Type::Var(*subject);
            let Some((protocol, method)) = self.selected_result_method(
                scheme, *subject, method_name, required_protocol, function.span,
            )? else {
                if required_protocol.is_none() { continue; }
                return Err(invalid("the selected method does not belong to a unique declared protocol bound"));
            };
            let consuming = consuming_arguments.is_some();
            let selected_mode = if consuming { ReceiverKind::SelfValue } else { ReceiverKind::SelfRef };
            if let Some(arguments) = consuming_arguments
                && let Type::Function { params, .. } = &method.ty
                && params.len() != usize::from(arguments)
            {
                return Err(invalid(&format!(
                    "wrong value-argument count (header {arguments}, declaration {})",
                    params.len(),
                )));
            }
            if method.receiver_kind() != Some(selected_mode) || (consuming && !method.has_default)
                || method.is_async
                || (!method.type_param_names.is_empty() && !consuming)
                || (consuming && !method.scope.as_ref().is_some_and(|scope| scope.checks_consumed_result))
                || !method.context_requirements.is_empty()
                || !matches!(method.ty, Type::Function { ref params, ref return_type, .. }
                    if consuming || (params.is_empty() && **return_type == actual))
            {
                if required_protocol.is_none() {
                    continue;
                }
                return Err(invalid(
                    "the selected method does not satisfy its declared receiver and result contract",
                ));
            }
            let mut named_inputs = function.params.iter().filter_map(|input| {
                let FunctionParamKind::Regular { ty, pattern, .. } = &input.kind else {
                    return None;
                };
                let verum_ast::TypeKind::Path(path) = &ty.kind else {
                    return None;
                };
                let PatternKind::Ident { name: input, .. } = &pattern.kind else {
                    return None;
                };
                (path.as_ident()?.name == name.name).then_some(&input.name)
            });
            let input_name = named_inputs
                .next()
                .cloned()
                .filter(|_| named_inputs.next().is_none());
            requirements.push(ReceiverResultRequirement {
                consuming_arguments,
                binding: crate::context::ReceiverResultBinding::Parameter(parameter_index),
                subject: actual,
                protocol,
                method: method_name.clone(),
                input_name,
            });
        }
        Ok(requirements)
    }

    pub(in crate::infer) fn prove_receiver_result(
        &mut self,
        requirement: &crate::context::ReceiverResultRequirement,
        site: Span,
    ) -> crate::Result<()> {
        let subject = self.unifier.try_apply(&requirement.subject, site)?;
        if matches!(
            requirement.binding,
            crate::context::ReceiverResultBinding::DefaultMutator { .. }
        ) {
            return self.check_default_mutator_parameter(requirement, &subject, site);
        }
        if let crate::context::ReceiverResultBinding::Mutator { arguments } = &requirement.binding {
            return self.prove_result_mutator(
                &subject,
                &requirement.protocol,
                &requirement.method,
                arguments,
                site,
            );
        }
        if let crate::context::ReceiverResultBinding::StaticFactory { input, arguments } = &requirement.binding {
            return self.prove_result_factory(requirement, &subject, input, arguments, site);
        }
        if let crate::context::ReceiverResultBinding::Application(parts) = &requirement.binding
            && let [verum_ast::ty::ConsumedApplicationPart::BorrowedInput { projection, .. }] =
                parts.as_slice()
        {
            if requirement.consuming_arguments != Some(0)
                || !self.borrowed_input_member(&requirement.protocol, &requirement.method)
            {
                return Err(crate::TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: "the borrowed input member must take only its receiver".into(),
                    span: site,
                });
            }
            if let Some((owner, member)) = projection {
                if self.defer_borrowed_input(
                    &subject,
                    Some((owner, member)),
                    &requirement.protocol,
                    &requirement.method,
                    site,
                ) {
                    return Ok(());
                }
                let actual =
                    self.select_consumed_projection(&subject, owner, owner, member, site)?;
                return self.prove_borrowed_parameter_result(requirement, &actual, site);
            }
            return self.prove_borrowed_parameter_result(requirement, &subject, site);
        }

        if matches!(requirement.binding, crate::context::ReceiverResultBinding::BorrowedParameter(_)) {
            return self.prove_borrowed_parameter_result(requirement, &subject, site);
        }
        if let crate::context::ReceiverResultBinding::Application(parts) = &requirement.binding
            && let Some(metadata) = self.core_metadata.clone()
        {
            use verum_ast::ty::ConsumedApplicationPart;
            for owner in parts
                .iter()
                .filter_map(|part| match part {
                    ConsumedApplicationPart::Nominal { owner, .. } => Some(owner),
                    _ => None,
                })
                .chain(std::iter::once(&requirement.protocol))
            {
                let Some(descriptor) = Self::metadata_type_with_declaring_key(&metadata, owner)
                else {
                    continue;
                };
                if let Some((module, name)) = owner.rsplit_once('.') {
                    if descriptor.source_declaration.is_some() || owner == &requirement.protocol {
                        self.ensure_mounted_type_loaded_with_parameter_key(name, module);
                    }
                }
            }
        }
        if matches!(requirement.binding, crate::context::ReceiverResultBinding::Application(_))
            && requirement.consuming_arguments.is_none()
        {
            if !self.protocol_dispatch_type_is_known(&subject) && self.defer_applied_await(&subject, &requirement.protocol) {
                return Ok(());
            }
            // No borrow of the polling Context or temporary Future can occur in
            // a returned value whose declared output contains no references.
            if let Some(resolution) = self.resolve_source_future(&subject, site)? {
                if !self.carries_stored_loan(&resolution.output) {
                    return Ok(());
                }
                // Polling the composed future also consumes children through the
                // selected implementation's own receiver requirements.
                let bound = crate::protocol::ProtocolBound::simple(Self::text_to_path(&requirement.protocol));
                self.check_instantiated_receiver_conditions(&subject, std::slice::from_ref(&bound), site)?;
            }
            return self.prove_borrowed_parameter_result(requirement, &subject, site);
        }
        if !self.in_impl_block && let Type::Var(variable) = &subject
            && self.unifier.is_rigid(*variable)
            && let Some(forwarder) = &self.source_type_registration.receiver_result_forwarder
            && (!forwarder.shared_factory_argument || requirement.consuming_arguments.is_none()
                && matches!(requirement.binding, crate::context::ReceiverResultBinding::Parameter(_)))
            && (site == forwarder.call || site == forwarder.callee)
            && self
                .type_registry
                .callable_declaration(forwarder.callee)
                .or_else(|| self.type_registry.callable_declaration(forwarder.call))
                .is_some()
            && let Some(parameter) = forwarder.parameters.get(variable)
        {
            if let Some(arguments) = requirement.consuming_arguments {
                self.type_registry.retain_consumed_result_condition(forwarder.function, verum_ast::ty::ConsumedResultCondition {
                    subject: verum_ast::ty::ConsumedResultSubject::parameter(*parameter, arguments), protocol: requirement.protocol.clone(),
                    method: requirement.method.clone() });
            } else {
                self.type_registry.retain_receiver_result_condition(
                forwarder.function,
                verum_ast::ty::ReceiverResultCondition {
                    parameter: *parameter,
                    protocol: requirement.protocol.clone(),
                    method: requirement.method.clone(),
                },
                );
            }
            return Ok(());
        }
        if !self.protocol_dispatch_type_is_known(&subject)
            && let Some(arguments) = requirement.consuming_arguments
            && matches!(&subject, Type::Named { args, .. } | Type::Generic { args, .. } if !args.is_empty())
            && self.source_type_registration.applied_consumption.is_some()
        {
            let methods = self.applied_protocol_methods_in_hierarchy(
                &requirement.protocol,
                &[],
                super::protocol_methods::ProtocolMethodReceiver::Call(&subject),
                &requirement.method,
                site,
            )?;
            if let [member] = methods.as_slice()
                && member.owner == requirement.protocol
                && member.arguments.is_empty()
                && member.method.receiver_kind() == Some(ReceiverKind::SelfValue)
                && matches!(&member.method.ty, Type::Function { params, .. } if params.len() == usize::from(arguments))
                && self.defer_applied_consumption(
                    &subject,
                    &Self::text_to_path(&requirement.protocol),
                    &requirement.method,
                    &member.method.ty,
                    site,
                )?
            {
                return Ok(());
            }
        }
        if self.protocol_dispatch_type_is_known(&subject) {
            if let Some(arguments) = requirement.consuming_arguments {
                let methods = self.applied_protocol_methods_in_hierarchy(&requirement.protocol, &[],
                    super::protocol_methods::ProtocolMethodReceiver::Call(&subject), &requirement.method, site)?;
                if let [member] = methods.as_slice()
                    && member.owner == requirement.protocol
                    && member.method.receiver_kind() == Some(ReceiverKind::SelfValue)
                    && matches!(&member.method.ty, Type::Function { params, .. } if params.len() == usize::from(arguments))
                {
                    if self.check_consumed_default_result(&subject, &Self::text_to_path(&requirement.protocol),
                        &requirement.method, &member.method.ty, site)? {
                        return Ok(());
                    }
                }
                return Err(TypeError::OtherWithCodeSpanned {code:"E312".into(),
                    msg:format!("cannot select consuming default {}.{} with {arguments} value arguments", requirement.protocol, requirement.method).into(), span:site});
            }
            // The declaration above established that the selected result is Self.
            if !self.carries_stored_loan(&subject) {
                return Ok(());
            }
            // A reusable closure must not return the same exclusive
            // capability twice. A stored shared reference can be copied.
            if self.may_store_writable_reference(&subject) {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: format!("{}.{}, returning {subject}, may lend exclusive storage from the captured receiver",
                        requirement.protocol, requirement.method).into(),
                    span: site,
                });
            }
            let graph = Shared::new(parking_lot::RwLock::new(
                self.module_registry.read().clone(),
            ));
            let mut remaining = MAX_SOURCE_CALL_STEPS;
            if let Some(body) = self.checked_shared_method_result(
                &subject,
                &requirement.protocol,
                &requirement.method,
                &graph,
                &mut remaining,
            ) && self.borrowed_method_returns_payload(&body, &subject, &[], &subject, false, site)
            {
                return Ok(());
            }
        }
        let input = requirement
            .input_name
            .as_ref()
            .map(|name| format!(" `{name}`"))
            .unwrap_or_default();
        Err(TypeError::OtherWithCodeSpanned { code:"E312".into(),
            msg:format!("cannot establish that {}.{} for {subject} returns without borrowing the captured receiver{input}", requirement.protocol, requirement.method).into(),span:site })
    }

    /// Reconstruct a selected declaration's quantified subjects from its
    /// whole callable type. An input of a returned computation may be the
    /// only occurrence of a quantified type on a zero-argument factory.
    pub(in crate::infer) fn check_forwarded_receiver_requirements(
        &mut self,
        scheme: &crate::context::TypeScheme,
        arguments: &[Type],
        output: &Type,
        site: Span,
    ) -> crate::Result<()> {
        if scheme.receiver_results.is_empty() {
            return Ok(());
        }
        let invalid = || TypeError::OtherWithCodeSpanned {
            code: "E312".into(),
            msg:
                "cannot establish the instantiated type of a forwarded receiver-result requirement"
                    .into(),
            span: site,
        };
        let instance = scheme.try_instantiate().map_err(|_| invalid())?;
        let Type::Function {
            params,
            return_type,
            ..
        } = &instance.ty
        else {
            return Err(invalid());
        };
        let mut matcher = crate::unify::Unifier::new();
        if params.len() != arguments.len()
            || params
                .iter()
                .zip(arguments)
                .any(|(formal, actual)| matcher.unify(formal, actual, site).is_err())
            || matcher.unify(return_type, output, site).is_err()
        {
            return Err(invalid());
        }
        for mut condition in instance.receiver_results {
            condition.subject = matcher.try_apply(&condition.subject, site)?;
            if let crate::context::ReceiverResultBinding::Mutator{arguments} = &mut condition.binding {
                for arg in arguments { *arg = matcher.try_apply(arg, site)?; }
            }
            self.prove_receiver_result(&condition, site)?;
        }
        Ok(())
    }

    pub(crate) fn returns_captured_protocol_call(function: &FunctionDecl) -> bool {
        !captured_result_calls(function).is_empty()
    }

    /// When a generic declaration diagnoses a return from closure storage,
    /// verify that exact selected member on the caller's concrete input.
    pub(super) fn check_captured_receiver_results(
        &self,
        declaration: &FunctionDecl,
        arguments: &[Type],
        calls: &[ReceiverResultCall<'_>],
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
        for call in calls {
            let Some(index) = call.outer else { continue };
            let span = call.span;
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
                && returns_receiver_field_address(self, &body.body, actual, site)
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
    ) -> Option<super::returned_values::CheckedBorrowedMethod> {
        self.checked_borrowed_method_result(actual, protocol, name, ReceiverKind::SelfRef, 0, graph, remaining)
    }

    pub(in crate::infer) fn checked_borrowed_method_result(
        &self, actual: &Type, protocol: &Text, name: &Text, kind: ReceiverKind, arity: usize,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>, remaining: &mut usize,
    ) -> Option<super::returned_values::CheckedBorrowedMethod> {
        self.with_checked_borrowed_member(actual, protocol, name, kind, arity, graph, remaining, |checker, method| {
            let body = if arity == 0 {
                super::returned_values::returned_value(checker, method)
            } else {
                super::returned_values::borrowed_operand_body(checker, method)
            }?;
            Some(checker.checked_borrowed_calls(body))
        })
    }

    pub(in crate::infer) fn with_checked_borrowed_member<R>(
        &self, actual: &Type, protocol: &Text, name: &Text, kind: ReceiverKind, arity: usize,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>, remaining: &mut usize,
        inspect: impl FnOnce(&mut TypeChecker, &FunctionDecl) -> Option<R>,
    ) -> Option<R> {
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
            || method.params.len() != arity.checked_add(1)?
            || !matches!((kind, &method.params[0].kind), (ReceiverKind::SelfRef, FunctionParamKind::SelfRef)
                | (ReceiverKind::SelfMut, FunctionParamKind::SelfRefMut))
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
        inspect(&mut checker, method)
    }
}
