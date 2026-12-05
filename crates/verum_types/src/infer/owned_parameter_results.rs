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
    let constrained = verum_ast::source_signature::protocol_type_parameters(function);
    function.params.iter().filter_map(|parameter| {
        let FunctionParamKind::Regular { ty, .. } = &parameter.kind else { return None };
        let TypeKind::Path(path) = &ty.kind else { return None };
        let name = path.as_ident()?.as_str();
        constrained.contains(&name).then_some(name)
    }).collect()
}

pub(super) fn possible_method_await(function: &FunctionDecl) -> bool {
    function.is_method() && verum_ast::source_signature::needs_checked_parameter_await(function)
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
    indirect_futures: Map<crate::ty::TypeVar, u16>,
    application_binders: Map<crate::ty::TypeVar, u16>,
    returned_computation: bool,
}

fn binding(expression: &Expr) -> Option<&Text> {
    let ExprKind::Path(path) = &super::write_places::unparen(expression).kind else { return None };
    path.as_ident().map(|name| &name.name)
}

fn accumulator_binding(statement: &verum_ast::Stmt) -> Option<&Text> {
    let StmtKind::Let {
        pattern,
        value: Some(_),
        ..
    } = &statement.kind
    else {
        return None;
    };
    let PatternKind::Ident {
        name,
        mutable: true,
        by_ref: false,
        subpattern: None,
    } = &pattern.kind
    else {
        return None;
    };
    statement.attributes.is_empty().then_some(&name.name)
}

fn accumulator_action(statement: &verum_ast::Stmt) -> Option<&Expr> {
    let StmtKind::Expr { expr, .. } = &statement.kind else {
        return None;
    };
    statement.attributes.is_empty().then_some(expr)
}

/// Each matched component must be written once to its own returned accumulator.
/// The loop has no other operation that could borrow or replace the source.
fn accumulated_parameter_method<'a>(
    function: &FunctionDecl,
    block: &'a verum_ast::Block,
) -> Option<(&'a Expr, List<Span>)> {
    let mut destinations = List::new();
    let repeated = match block.stmts.as_slice() {
        [] if verum_ast::source_signature::needs_checked_parameter_writes(function) => {
            destinations.push("self");
            block.expr.as_deref()?
        }
        [statement] if verum_ast::source_signature::needs_checked_parameter_writes(function) => {
            destinations.push("self");
            accumulator_action(statement)?
        }
        statements => {
            let (repeated, initializers) = statements.split_last()?;
            let output = super::write_places::unparen(block.expr.as_deref()?);
            let outputs = match &output.kind {
                ExprKind::Tuple(entries) => entries.as_slice(),
                _ => std::slice::from_ref(output),
            };
            if outputs.is_empty()
                || outputs.len() != initializers.len()
                || outputs.len() > MAX_SOURCE_CALL_STEPS
            {
                return None;
            }
            let mut names = verum_common::Set::new();
            for (initializer, returned) in initializers.iter().zip(outputs) {
                let name = accumulator_binding(initializer)?;
                if binding(returned) != Some(name) || !names.insert(name.as_str()) {
                    return None;
                }
                destinations.push(name.as_str());
            }
            accumulator_action(repeated)?
        }
    };
    let ExprKind::While {
        condition,
        body,
        invariants,
        decreases,
        ..
    } = &repeated.kind
    else {
        return None;
    };
    if !invariants.is_empty() || !decreases.is_empty() || body.expr.is_some() {
        return None;
    }
    let ExprKind::Is {
        expr: selected,
        pattern,
        negated: false,
    } = &condition.kind
    else {
        return None;
    };
    let PatternKind::Variant {
        data: Some(verum_ast::pattern::VariantPatternData::Tuple(parts)),
        ..
    } = &pattern.kind
    else {
        return None;
    };
    let [item] = parts.as_slice() else {
        return None;
    };
    let items = match &item.kind {
        PatternKind::Tuple(entries) => entries.as_slice(),
        _ => std::slice::from_ref(item),
    };
    if items.len() != destinations.len() || body.stmts.len() != items.len() {
        return None;
    }
    let selected = super::write_places::unparen(selected);
    let ExprKind::MethodCall {
        receiver: source, ..
    } = &selected.kind
    else {
        return None;
    };
    let source = binding(source)?.as_str();
    let mut locals: verum_common::Set<&str> = destinations.iter().copied().collect();
    if !locals.insert(source) {
        return None;
    }
    let mut stores = List::new();
    for ((item, &destination), write) in items.iter().zip(&destinations).zip(&body.stmts) {
        let PatternKind::Ident {
            name,
            by_ref: false,
            subpattern: None,
            ..
        } = &item.kind
        else {
            return None;
        };
        if !locals.insert(name.as_str()) {
            return None;
        }
        let expr = accumulator_action(write)?;
        let action = match &expr.kind {
            ExprKind::Try(call) => call.as_ref(),
            _ => expr,
        };
        let ExprKind::MethodCall { receiver, args, .. } = &action.kind else {
            return None;
        };
        let [value] = args.as_slice() else {
            return None;
        };
        if super::write_places::lexical_place_root(receiver) != Some(destination)
            || binding(value) != Some(&name.name)
        {
            return None;
        }
        stores.push(action.span);
    }
    Some((selected, stores))
}

#[derive(Debug)]
pub(super) struct OwnedParameterResultSite {
    function: Span,
    call: Span,
    parameter: u16,
    binder: Text,
    input: Text,
    method: Text,
    awaited: bool,
    pub(super) protocol: Option<Text>,
    store: Option<List<Span>>,
    pending: Option<ReceiverResultCondition>,
}

/// Find the selected call whose value is transferred to the caller. A tuple
/// may transfer that result alongside the original inputs, in either order.
/// Other work in the body and repeated uses of the result require their own
/// derivation. The checked method and its concrete receiver are resolved below.
fn returned_parameter_method(function: &FunctionDecl) -> Option<(&Expr, Option<List<Span>>)> {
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
            (ExprKind::MethodCall { .. } | ExprKind::Await(_), None) => value,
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
        if !(needs_checked_consumed_results(function) || verum_ast::source_signature::needs_checked_parameter_writes(function)
            || possible_method_await(function))
            || function.is_unsafe || function.is_generator || function.is_variadic
        {
            return None;
        }
        let (call, store) = returned_parameter_method(function)?;
        let (receiver, method, awaited) = match &call.kind {
            ExprKind::MethodCall { receiver, method, args, type_args, .. }
                if !function.is_async && args.is_empty() && type_args.is_empty() =>
                (receiver, method.name.clone(), false),
            ExprKind::Await(receiver) if function.is_async && store.is_none() =>
                (receiver, Text::from("poll"), true),
            _ => return None,
        };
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
            method,
            awaited,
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
    pub(super) fn publishing_awaited_parameters(&self) -> bool {
        self.source_type_registration.owned_parameter_scope.as_ref()
            .is_some_and(|scope| self.type_registry.tracks_awaited_parameters(scope.function))
    }

    pub(super) fn owned_parameter_scope(&self, function: &FunctionDecl) -> Option<OwnedParameterScope> {
        let returned_computation = !self.in_impl_block && function.params.is_empty()
            && verum_ast::source_signature::needs_checked_receiver_results(function);
        if !(returned_computation || needs_checked_consumed_results(function) || verum_ast::source_signature::needs_checked_parameter_writes(function) || verum_ast::source_signature::needs_checked_parameter_await(function))
            || function.is_unsafe || function.is_generator || function.is_variadic
        { return None; }
        if possible_method_await(function) && !self.in_inherent_impl && !verum_ast::source_signature::needs_checked_parameter_writes(function) { return None; }
        let owned: Set<_> = if function.is_method() {
            mutable_input_binders(function)
        } else {
            function.params.iter().filter_map(|input| {
                let FunctionParamKind::Regular { ty, .. } = &input.kind else { return None };
                let TypeKind::Path(path) = &ty.kind else { return None };
                Some(path.as_ident()?.as_str())
            }).collect()
        };
        let mut indirect = verum_ast::source_signature::nominal_await_binders(function);
        indirect.extend(function.params.iter().filter_map(|input| {
            let FunctionParamKind::Regular { ty, .. } = &input.kind else { return None };
            verum_ast::source_signature::awaited_factory_binder(ty)
        }));
        let mut parameters = Map::new();
        let mut indirect_futures = Map::new();
        for (index, binder) in function.generics.iter().enumerate() {
            let GenericParamKind::Type { name, .. } = &binder.kind else { continue };
            let Some(Type::Var(variable)) = self.ctx.lookup_type(name.as_str()) else { continue };
            let position = u16::try_from(index).ok()?;
            if owned.contains(&name.as_str()) {
                parameters.insert(*variable, position);
            } else if indirect.contains(&name.as_str()) {
                indirect_futures.insert(*variable, position);
            }
        }
        if !returned_computation && parameters.is_empty() && indirect_futures.is_empty() { return None; }
        let application_binders = function.generics.iter().enumerate().filter_map(|(index, binder)| {
            let GenericParamKind::Type { name, .. } = &binder.kind else { return None };
            let Type::Var(variable) = self.ctx.lookup_type(name.as_str())? else { return None };
            Some((*variable, u16::try_from(index).ok()?))
        }).collect();
        Some(OwnedParameterScope { function: function.span, parameters, indirect_futures, application_binders, returned_computation })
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
        let Some((stores, condition)) = site.store.take().zip(site.pending.take()) else { return };
        let function = site.function;
        if stores.iter().any(|store| !self.accumulator_discards_input(*store)) {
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
        &mut self, owner: &Text, function: &FunctionDecl, arguments: &[Type], output: &Type, site: Span,
    ) -> Result<()> {
        use verum_ast::source_signature::checked_static_borrowed_parameter_results;
        if !verum_ast::source_signature::awaited_applications(function).is_empty()
            || function.body.is_none() && possible_method_await(function)
                && !verum_ast::source_signature::has_checked_parameter_await(function)
        {
            let mut scheme = self.scheme_from_source_callable(function, owner.as_str())?;
            // A bound method's value has already supplied its self parameter.
            // A source declaration restored in isolation still includes it.
            if function.is_method() && let Type::Function { params, .. } = &mut scheme.ty
                && params.len() == function.params.len() && params.len() == arguments.len() + 1
            {
                params.remove(0);
            }
            return self.check_forwarded_receiver_requirements(&scheme, arguments, output, site);
        }
        use verum_common::Map;
        let invalid = || TypeError::OtherWithCodeSpanned {
            code: "E312".into(), span: site,
            msg: "the static borrowed-result condition lacks its declared by-value input".into(),
        };
        let conditions = checked_static_borrowed_parameter_results(function)
            .or_else(|| verum_ast::source_signature::checked_implementation_parameter_results(function))
            .or_else(|| verum_ast::source_signature::checked_borrowed_parameter_results(function))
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

    pub(super) fn owned_future_binders(&self, function: &FunctionDecl, scheme: &TypeScheme, owner: &Text) -> Result<List<u16>> {
        if !verum_ast::source_signature::needs_checked_parameter_await(function) { return Ok(List::new()); }
        let mut owned = mutable_input_binders(function);
        owned.extend(verum_ast::source_signature::nominal_await_binders(function));
        owned.extend(function.params.iter().filter_map(|input| {
            let FunctionParamKind::Regular { ty, .. } = &input.kind else { return None };
            verum_ast::source_signature::awaited_factory_binder(ty)
        }));
        let mut binders = List::new();
        for (index, generic) in function.generics.iter().enumerate() {
            let GenericParamKind::Type { name, .. } = &generic.kind else { continue };
            if !owned.contains(&name.as_str()) { continue; }
            let Some(Type::Var(binder)) = self.ctx.lookup_type(name.as_str()) else { continue };
            let selected = scheme.var_protocol_bounds.get(binder).into_iter().flatten().any(|bound| {
                let selected_owner = self.path_to_string(&bound.protocol);
                !bound.is_negative && (&selected_owner == owner || self.protocol_checker.read().inherits_from(&selected_owner, owner))
            });
            if selected {
                let position = u16::try_from(index).map_err(|_| TypeError::OtherWithCodeSpanned {
                    code: "E312".into(), msg: "too many parameters to publish the Future result requirement".into(), span: function.span,
                })?;
                binders.push(position);
            }
        }
        Ok(binders)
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
        // A legacy declaration did not distinguish an unchecked await from an
        // unused Future parameter. Its actual implementation must satisfy poll.
        let future = self.source_operator_name(verum_common::well_known_types::WellKnownProtocol::Future);
        let poll: Text = "poll".into();
        if function.body.is_none() && verum_ast::source_signature::needs_checked_parameter_await(function)
            && !verum_ast::source_signature::has_checked_parameter_await(function) && let Some(owner) = &future
        {
            for index in self.owned_future_binders(function, scheme, owner)? {
                let entry = (index, &poll, Some(owner));
                if !selections.contains(&entry) { selections.push(entry); }
            }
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
            let awaited = (candidate.as_ref().is_some_and(|site| site.awaited)
                || declared_owner.is_some() && declared_owner == future.as_ref()) && method.as_str() == "poll";
            let owner = if awaited { future.as_ref() } else { declared_owner };
            let member = self.selected_result_method(scheme, *binder, method, owner, function.span)?;
            let Some((protocol, _)) = member.filter(|(protocol, declaration)| {
                matches!(declaration.receiver_kind(), Some(ReceiverKind::SelfMut | ReceiverKind::SelfRef))
                    && declaration.type_param_names.is_empty() && !declaration.is_async
                    && declaration.context_requirements.is_empty()
                    && declaration.scope.as_ref().is_some_and(|scope| !scope.requires_unsafe
                        && !scope.is_generator && !scope.is_variadic && scope.extern_abi.is_none())
                    && matches!(&declaration.ty, Type::Function { params, contexts, return_type, .. }
                        if (params.is_empty() && !awaited || awaited && future.as_ref() == Some(protocol)
                            && declaration.receiver_kind() == Some(ReceiverKind::SelfMut)
                            && matches!(params.as_slice(), [Type::Reference { mutable: true, .. }]))
                            && contexts.as_ref().is_none_or(|value| value.is_empty())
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
        let published = verum_ast::source_signature::awaited_applications(function);
        let inferred = if function.body.is_some() { self.type_registry.awaited_applications(function.span) } else { &[] };
        for application in published.iter().chain(inferred) {
            if future.as_ref() != Some(&application.protocol) || application.method.as_str() != "poll" || application.arguments != 1 {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E312".into(), msg: "the awaited obligation does not name the selected Future operation".into(), span: function.span,
                });
            }
            let subject = self.restore_applied_receiver(function, &application.receiver).ok_or_else(|| TypeError::OtherWithCodeSpanned {
                code: "E312".into(), msg: "cannot recover the nominal type or binder of the awaited Future".into(), span: function.span,
            })?;
            let requirement = ReceiverResultRequirement {
                consuming_arguments: None, binding: ReceiverResultBinding::Application(application.receiver.clone()),
                subject, protocol: application.protocol.clone(), method: application.method.clone(), input_name: None,
            };
            if !requirements.contains(&requirement) { requirements.push(requirement); }
        }
        Ok(requirements)
    }

    pub(super) fn defer_applied_await(&mut self, subject: &Type, protocol: &Text) -> bool {
        if !self.publishing_awaited_parameters() || self.closure_return_depth().is_some() { return false; }
        let Some(scope) = &self.source_type_registration.owned_parameter_scope else { return false };
        let Some(receiver) = self.receiver_application(subject, &scope.application_binders) else { return false };
        self.type_registry.retain_awaited_application(scope.function, verum_ast::ty::ConsumedApplicationCondition {
            receiver, protocol: protocol.clone(), method: "poll".into(), arguments: 1,
        });
        true
    }

    pub(super) fn owned_parameter_payload(
        &mut self,
        receiver: &Expr,
        member: &BoundMember,
        call: Span,
    ) -> Option<List<RecordReceiver>> {
        if !member.arguments.is_empty() || !matches!(member.kind, ReceiverKind::SelfMut | ReceiverKind::SelfRef) {
            return None;
        }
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
            || site.awaited
            || site.method != member.name
            || site.protocol.as_ref() != Some(&member.protocol)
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

    pub(super) fn awaited_parameter_payload(
        &mut self, receiver: &Expr, subject: &Type,
    ) -> Option<List<RecordReceiver>> {
        let protocol = self.source_operator_name(verum_common::well_known_types::WellKnownProtocol::Future)?;
        // The binder still identifies the caller's choice after a local move
        // or inside either arm of a conditional. Observe the actual operand
        // separately so its earlier loans follow the value that gets polled.
        let Type::Var(variable) = subject else { return None };
        if !self.unifier.is_rigid(*variable) || self.closure_return_depth().is_some() { return None; }
        let scope = self.source_type_registration.owned_parameter_scope.as_ref()?;
        let parameter = *scope.parameters.get(variable).or_else(|| scope.indirect_futures.get(variable))?;
        let function = scope.function;
        let input = binding(receiver)?;
        let slot = self.ctx.env.record_source(input, false)?;
        if !self.check_payload_origin_observation(&slot, receiver.span) { return None; }
        let mut origins = self.ctx.env.reference_candidates(input);
        origins.retain(|origin| origin != &slot);
        self.type_registry.retain_borrowed_parameter_result(function, ReceiverResultCondition {
            parameter, protocol, method: "poll".into(),
        });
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
            && matches!(requirement.binding, ReceiverResultBinding::BorrowedParameter(_))
            && self.type_registry.callable_declaration(site).is_some()
            && let Some(scope) = &self.source_type_registration.owned_parameter_scope
            && scope.returned_computation
            && scope.function.contains(site)
            && let Some(&parameter) = scope.application_binders.get(variable)
            && let Some(bounds) = self.type_var_bounds.get(variable)
            && self.borrowed_input_member(&requirement.protocol, &requirement.method)
        {
            // The factory checks its caller's selected method before it returns
            // the computation. Deferred call constraints are resolved after the
            // closure's lexical scope exits, against the same rigid binder.
            let function = scope.function;
            let mut premise = TypeScheme::mono(subject.clone());
            premise.var_protocol_bounds.insert(*variable, bounds.clone());
            if let Some((protocol, method)) = self.selected_result_method(
                &premise, *variable, &requirement.method, Some(&requirement.protocol), site,
            )? && matches!(&method.ty, Type::Function { return_type, .. } if return_type.as_ref() == subject)
            {
                self.type_registry.retain_receiver_result_condition(function, ReceiverResultCondition {
                    parameter, protocol, method: requirement.method.clone(),
                });
                return Ok(());
            }
        }
        if let Type::Var(variable) = subject
            && self.unifier.is_rigid(*variable)
            && self.closure_return_depth().is_none()
            && self.type_registry.callable_declaration(site).is_some()
            && let Some(scope) = &self.source_type_registration.owned_parameter_scope
            && let Some(parameter) = scope.parameters.get(variable).or_else(|| {
                (requirement.method.as_str() == "poll"
                    && self.source_operator_name(verum_common::well_known_types::WellKnownProtocol::Future).as_ref() == Some(&requirement.protocol))
                    .then(|| scope.indirect_futures.get(variable)).flatten()
            })
        {
            self.type_registry.retain_borrowed_parameter_result(scope.function, ReceiverResultCondition {
                parameter: *parameter, protocol: requirement.protocol.clone(), method: requirement.method.clone(),
            });
            return Ok(());
        }
        if let Type::Var(variable) = subject
            && self.unifier.is_rigid(*variable)
            && let Some(forwarder) = &self.source_type_registration.receiver_result_forwarder
            && !forwarder.shared_factory_argument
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
        if self.defer_borrowed_input(subject, None, &requirement.protocol, &requirement.method, site) {
            return Ok(());
        }
        if self.conditional_projected_result(subject, &requirement.protocol, &requirement.method, site, None) {
            return Ok(());
        }
        if self.protocol_dispatch_type_is_known(subject) {
            if requirement.method.as_str() == "poll"
                && self.source_operator_name(verum_common::well_known_types::WellKnownProtocol::Future).as_ref() == Some(&requirement.protocol)
                && !self.carries_stored_loan(subject)
                && self.resolve_source_future(subject, site)?.is_some_and(|future| !self.carries_stored_loan(&future.output))
            {
                // Neither the child across Pending nor the result across Ready
                // can retain an address from the temporary polling context.
                let bound = crate::protocol::ProtocolBound::simple(Self::text_to_path(&requirement.protocol));
                return self.check_instantiated_receiver_conditions(subject, std::slice::from_ref(&bound), site);
            }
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
