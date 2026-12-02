//! Deferred checks for selected protocol results returned by an owning closure.
use super::{MAX_SOURCE_CALL_STEPS, TypeChecker, forwarded_parameter_index};
use crate::context::{ReturnedValue, ReturnedValueNode};
use crate::core_metadata::ReceiverKind;
use crate::type_registry::BoundMember;
use crate::{Type, TypeError};
use verum_ast::{ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, PatternKind, Span};
use verum_common::{List, Map, Set, Shared, Text};

/// Identify calls whose result becomes the return value of a move closure
/// over a named input. Syntax locates candidates. The selected method and the
/// diagnosed escaping loan are independently checked in the declaring scope.
pub(super) fn captured_result_calls(function: &FunctionDecl) -> List<(usize, Span, Text)> {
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
            ExprKind::Block(block) => {
                let cost = block
                    .stmts
                    .len()
                    .saturating_mul(function.params.len().saturating_add(1));
                let Some(next) = remaining.checked_sub(cost) else {
                    return List::new();
                };
                remaining = next;
                let keeps_inputs = block.stmts.iter().all(|statement| {
                    let verum_ast::StmtKind::Let { pattern, value: Some(_), .. } = &statement.kind
                        else { return false };
                    match &pattern.kind {
                        PatternKind::Wildcard => true,
                        PatternKind::Ident { name, subpattern: None, .. } => function.params.iter().all(|parameter|
                            matches!(&parameter.kind, FunctionParamKind::Regular {pattern, ..}
                                if matches!(&pattern.kind, PatternKind::Ident { name: original, .. } if original.name != name.name)
                                    || matches!(&pattern.kind, PatternKind::Wildcard))),
                        _ => false,
                    }
                });
                if !keeps_inputs {
                    continue;
                }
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
                method,
                args,
                type_args,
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
                    calls.push((index, value.span, method.name.clone()));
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
        if self.in_impl_block || function.generics.is_empty() {
            return None;
        }
        let call = Self::source_forwarding_expression(function)?;
        let ExprKind::Call { func, args, .. } = &call.kind else {
            return None;
        };
        if !matches!(func.kind, ExprKind::Path(_)) || args.len() > MAX_SOURCE_CALL_STEPS {
            return None;
        }
        let mut parameters = Map::new();
        for arg in args {
            let index = forwarded_parameter_index(function, arg)?;
            let FunctionParamKind::Regular { ty, .. } = &function.params[index].kind else {
                return None;
            };
            let verum_ast::TypeKind::Path(path) = &ty.kind else {
                continue;
            };
            let Some(name) = path.as_ident() else {
                continue;
            };
            let Some(position) = function.generics.iter().position(|parameter|
                matches!(&parameter.kind, verum_ast::ty::GenericParamKind::Type { name: bound, .. } if bound.name == name.name)
            ) else { continue };
            if let Some(Type::Var(variable)) = self.ctx.lookup_type(name.name.as_str()) {
                parameters.insert(*variable, u16::try_from(position).ok()?);
            }
        }
        (!parameters.is_empty()).then_some(ReceiverResultForwarder {
            function: function.span,
            call: call.span,
            callee: func.span,
            parameters,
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
        for (index, span, method) in captured_result_calls(function) {
            let input = &function.params[index];
            let FunctionParamKind::Regular { pattern, ty, .. } = &input.kind else {
                continue;
            };
            let PatternKind::Ident {
                name,
                mutable: false,
                by_ref: false,
                subpattern: None,
            } = &pattern.kind
            else {
                continue;
            };
            let verum_ast::TypeKind::Path(path) = &ty.kind else {
                continue;
            };
            let Some(binder) = path.as_ident() else {
                continue;
            };
            let Some(parameter) = function
                .generics
                .iter()
                .position(|parameter| {
                    matches!(&parameter.kind,
                verum_ast::ty::GenericParamKind::Type {name, ..} if name.name == binder.name)
                })
                .and_then(|index| u16::try_from(index).ok())
            else {
                continue;
            };
            if sites
                .insert(
                    span,
                    CapturedResultSite {
                        function: function.span,
                        parameter,
                        input_span: input.span,
                        input: name.name.clone(),
                        method,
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
        let Some(formal) = self.type_registry.lookup_var(site.input_span, input) else {
            return None;
        };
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

    pub(in crate::infer) fn signature_receiver_results(
        &self,
        function: &FunctionDecl,
        scheme: &crate::context::TypeScheme,
    ) -> crate::Result<List<crate::context::ReceiverResultRequirement>> {
        use crate::context::ReceiverResultRequirement;
        let mut requirements = List::new();
        let mut selections: List<_> =
            verum_ast::source_signature::checked_receiver_results(function)
                .unwrap_or_default()
                .iter()
                .map(|condition| {
                    (
                        condition.parameter,
                        &condition.method,
                        Some(&condition.protocol),
                    )
                })
                .collect();
        if function.body.is_some() {
            for condition in self.type_registry.receiver_result_conditions(function.span) {
                if !selections.iter().any(|(slot, name, owner)| {
                    *slot == condition.parameter
                        && *name == &condition.method
                        && *owner == Some(&condition.protocol)
                }) {
                    selections.push((
                        condition.parameter,
                        &condition.method,
                        Some(&condition.protocol),
                    ));
                }
            }
        }
        let candidates = Self::captured_receiver_sites(function);
        for site in candidates.values() {
            if !selections
                .iter()
                .any(|(slot, name, _)| *slot == site.parameter && *name == &site.method)
            {
                selections.push((site.parameter, &site.method, None));
            }
        }
        for (parameter_index, method_name, required_protocol) in selections {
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
            let mut found: Map<Text, _> = Map::new();
            for bound in scheme
                .var_protocol_bounds
                .get(subject)
                .into_iter()
                .flatten()
            {
                if bound.is_negative {
                    continue;
                }
                let owner = self.path_to_string(&bound.protocol);
                let methods = self.applied_protocol_methods_in_hierarchy(
                    &owner,
                    &bound.args,
                    super::protocol_methods::ProtocolMethodReceiver::Call(&actual),
                    method_name,
                    function.span,
                );
                let methods = match methods {
                    Ok(methods) => methods,
                    Err(_) if required_protocol.is_none() => continue,
                    Err(error) => return Err(error),
                };
                for selected in methods {
                    // Raw declarations may introduce a premise on an explicitly
                    // bound protocol. An imported receipt names its exact owner.
                    if selected.arguments.is_empty()
                        && required_protocol.map_or_else(
                            || selected.owner == owner,
                            |required| required == &selected.owner,
                        )
                    {
                        found.insert(selected.owner, selected.method);
                    }
                }
            }
            if found.len() != 1 {
                if required_protocol.is_none() {
                    continue;
                }
                return Err(invalid(
                    "the selected method does not belong to a unique declared protocol bound",
                ));
            }
            let Some((protocol, method)) = found.into_iter().next() else {
                unreachable!()
            };
            if method.receiver_kind() != Some(ReceiverKind::SelfRef)
                || method.is_async
                || !method.type_param_names.is_empty()
                || !method.context_requirements.is_empty()
                || !matches!(method.ty, Type::Function { ref params, ref return_type, .. }
                    if params.is_empty() && **return_type == actual)
            {
                if required_protocol.is_none() {
                    continue;
                }
                return Err(invalid(
                    "the selected method must take only &self and return Self",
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
                parameter: parameter_index,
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
        if let Type::Var(variable) = &subject
            && self.unifier.is_rigid(*variable)
            && let Some(forwarder) = &self.source_type_registration.receiver_result_forwarder
            && (site == forwarder.call || site == forwarder.callee)
            && self
                .type_registry
                .callable_declaration(forwarder.callee)
                .or_else(|| self.type_registry.callable_declaration(forwarder.call))
                .is_some()
            && let Some(parameter) = forwarder.parameters.get(variable)
        {
            self.type_registry.retain_receiver_result_condition(
                forwarder.function,
                verum_ast::ty::ReceiverResultCondition {
                    parameter: *parameter,
                    protocol: requirement.protocol.clone(),
                    method: requirement.method.clone(),
                },
            );
            return Ok(());
        }
        if self.protocol_dispatch_type_is_known(&subject) {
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
            ) && self.receiver_result_only_uses_payloads(&body, &subject, &subject, site)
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

    /// Reconstruct the subject from the selected declaration's input
    /// telescope as a whole value passes through a series of generic calls.
    pub(super) fn check_forwarded_receiver_requirements(
        &mut self,
        function: &FunctionDecl,
        arguments: &[Type],
        requirements: &[crate::context::ReceiverResultRequirement],
        site: Span,
    ) -> crate::Result<()> {
        for condition in requirements {
            let generic = function.generics.get(usize::from(condition.parameter));
            let Some(verum_ast::ty::GenericParamKind::Type { name, .. }) =
                generic.map(|parameter| &parameter.kind)
            else {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: "a forwarded receiver-result requirement lost its type parameter".into(),
                    span: site,
                });
            };
            let mut matching =
                function
                    .params
                    .iter()
                    .zip(arguments)
                    .filter_map(|(parameter, actual)| {
                        let FunctionParamKind::Regular { ty, .. } = &parameter.kind else {
                            return None;
                        };
                        let verum_ast::TypeKind::Path(path) = &ty.kind else {
                            return None;
                        };
                        (path.as_ident()?.name == name.name).then_some(actual)
                    });
            let Some(subject) = matching.next() else {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: format!(
                        "cannot identify the input carrying receiver-result parameter {}",
                        name.name
                    )
                    .into(),
                    span: site,
                });
            };
            if matching.any(|other| !self.types_equivalent(other, subject)) {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: "a forwarded receiver-result requirement has incompatible input types"
                        .into(),
                    span: site,
                });
            }
            let mut instantiated = condition.clone();
            instantiated.subject = subject.clone();
            self.prove_receiver_result(&instantiated, site)?;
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
        calls: &[(usize, Span, Text)],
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
        for &(index, span, _) in calls {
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
