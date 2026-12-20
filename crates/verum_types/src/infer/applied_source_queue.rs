use super::{MAX_SOURCE_CALL_STEPS, TypeChecker};
use crate::{Type, TypeError};
use verum_ast::{FunctionDecl, Span};
use verum_ast::source_signature::{needs_checked_consumed_results, needs_checked_slot_applications};
use verum_common::{List, Map, Text};
fn invalid(span: Span, note: &str) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E312".into(),
        msg: note.into(),
        span,
    }
}
#[derive(Clone, Debug)]
pub(in crate::infer) struct CheckedConsumptionSource {
    pub owner: Text,
    pub source: verum_common::Shared<FunctionDecl>,
    pub static_member: bool,
    receiver_member: bool,
    default_owner: Option<Text>,
}

#[derive(Clone, Debug)]
struct VerifiedConsumptionSource {
    original: verum_common::Shared<FunctionDecl>,
    header: verum_common::Shared<FunctionDecl>,
    static_member: bool,
    receiver_applications: Option<List<verum_ast::ty::ConsumedApplicationCondition>>,
    default_owner: Option<Text>,
}

fn checked_inputs(function: &FunctionDecl, static_member: bool) -> bool {
    use verum_ast::source_signature::{
        checked_borrowed_parameter_results, checked_consumed_applications,
        checked_static_borrowed_parameter_results,
    };
    let named_result = super::result_mutators::needs_result_mutator_evidence(function);
    let unary = static_member && verum_ast::source_signature::unary_mutator(function);
    if named_result || unary {
        if verum_ast::source_signature::checked_receiver_writes(function).is_none() {
            return false;
        }
        let earlier = needs_checked_consumed_results(function)
            || verum_ast::source_signature::needs_checked_parameter_writes(function)
            || static_member && super::owned_parameter_results::possible_method_await(function)
            || !static_member && needs_checked_slot_applications(function);
        if !earlier {
            return true;
        }
    }
    if static_member {
        if super::owned_parameter_results::possible_method_await(function) {
            return verum_ast::source_signature::has_checked_parameter_await(function);
        }
        checked_static_borrowed_parameter_results(function).is_some()
            || verum_ast::source_signature::checked_implementation_parameter_results(function).is_some()
    } else {
        checked_consumed_applications(function).is_some()
            && (!verum_ast::source_signature::has_consuming_input(function)
                || verum_ast::source_signature::has_checked_consumed_receiver_borrows(function))
            && (!needs_checked_consumed_results(function) || checked_borrowed_parameter_results(function).is_some())
    }
}

#[derive(Debug, Default)]
pub(in crate::infer) struct ConsumptionDiscovery {
    known: Map<(Text, Span), VerifiedConsumptionSource>,
    unresolved: List<CheckedConsumptionSource>,
}

pub(super) fn same_consuming_declaration(
    owner: &Text,
    left: &FunctionDecl,
    right: &FunctionDecl,
    site: Span,
) -> crate::Result<bool> {
    use verum_ast::source_definition::{Limits, equal_in_owner};
    equal_in_owner(left, right, owner.as_str(), Limits::default()).map_err(|error| {
        invalid(site, &format!("cannot verify the source identity of {owner}.{}: {error}", left.name.name))
    })
}

/// Completed free-function proofs retained during the ordinary body pass of
/// one immutable lexical module. The registry also identifies the observer
/// that recorded dependencies when the proof was made.
#[derive(Debug)]
pub(in crate::infer) struct ModuleConsumptionProofs {
    owner: Text,
    module: verum_common::Shared<verum_ast::Module>,
    registry: verum_modules::ModuleRegistry,
    verified: Map<Span, VerifiedConsumptionSource>,
}

impl ModuleConsumptionProofs {
    pub(in crate::infer) fn new(
        owner: Text,
        module: verum_common::Shared<verum_ast::Module>,
        registry: verum_modules::ModuleRegistry,
    ) -> Self {
        Self {
            owner,
            module,
            registry,
            verified: Map::new(),
        }
    }

    fn matches(
        &self,
        owner: &Text,
        lexical: &super::CallableSource,
        registry: &verum_modules::ModuleRegistry,
    ) -> bool {
        &self.owner == owner
            && std::ptr::eq(&*self.module, lexical.module())
            && self.registry.shares_read_context(registry)
    }
}

struct PreparedConsumptionScope {
    owner: Text,
    lexical: super::CallableSource,
    registry: verum_modules::ModuleRegistry,
    checker: verum_common::Heap<TypeChecker>,
    checked: List<Span>,
}

impl PreparedConsumptionScope {
    fn accepts(
        &self,
        entry: &CheckedConsumptionSource,
        lexical: &super::CallableSource,
        graph: &verum_modules::ModuleRegistry,
    ) -> bool {
        !entry.static_member
            && entry.default_owner.is_none()
            && self.owner == entry.owner
            && std::ptr::eq(self.lexical.module(), lexical.module())
            && self.registry.shares_read_context(graph)
            && self.checked.iter().all(|span| {
                *span != entry.source.span && !span.overlaps(entry.source.span)
            })
    }
}

impl TypeChecker {
    pub(in crate::infer) fn check_discovered_consumption(
        &mut self,
        owner: &Text,
        declaration: &verum_common::Shared<FunctionDecl>,
        signature: &Type,
        static_member: bool,
        site: Span,
    ) -> crate::Result<()> {
        let Some(discovery) = self.source_type_registration.consume_discovery.as_mut() else {
            return Ok(());
        };
        if !(super::result_mutators::needs_result_mutator_evidence(declaration)
            || needs_checked_consumed_results(declaration)
            || verum_ast::source_signature::needs_checked_parameter_writes(declaration)
            || static_member && super::owned_parameter_results::possible_method_await(declaration)
            || !static_member && needs_checked_slot_applications(declaration)) {
            return Ok(());
        }
        let key = (owner.clone(), declaration.span);
        let source = if let Some(known) = discovery.known.get(&key) {
            if known.default_owner.is_some() || known.static_member != static_member || !same_consuming_declaration(owner, &known.original, declaration, site)? {
                return Err(invalid(
                    site,
                    "another consuming declaration shares the selected source location",
                ));
            }
            known.header.clone()
        } else if checked_inputs(declaration, static_member) {
            declaration.clone()
        } else {
            if declaration.body.is_none() {
                return Err(invalid(
                    site,
                    "missing applied consuming evidence on an imported declaration",
                ));
            }
            if let Some(prior) = discovery
                .unresolved
                .iter()
                .find(|entry| entry.owner == *owner && entry.source.span == declaration.span)
            {
                if prior.default_owner.is_some() || prior.static_member != static_member || !same_consuming_declaration(owner, &prior.source, declaration, site)? {
                    return Err(invalid(
                        site,
                        "ambiguous consuming declaration at the selected source location",
                    ));
                }
            } else {
                if discovery.unresolved.len() >= MAX_SOURCE_CALL_STEPS {
                    return Err(invalid(site, "too many deferred consuming declarations"));
                }
                discovery.unresolved.push(CheckedConsumptionSource {
                    owner: owner.clone(),
                    source: declaration.clone(),
                    static_member,
                    receiver_member: false,
                    default_owner: None,
                });
            }
            return Ok(());
        };
        let signature = self.unifier.try_apply(signature, site)?;
        let Type::Function {
            params,
            return_type,
            ..
        } = signature
        else {
            return Err(invalid(
                site,
                "the selected consuming declaration is not callable",
            ));
        };
        if static_member {
            return self.check_static_input_results(owner, &source, &params, &return_type, site);
        }
        let checked = self.scheme_from_source_function(&source, owner.as_str())?;
        self.check_forwarded_receiver_requirements(&checked, &params, &return_type, site)
    }

    pub(in crate::infer) fn selected_default_mutator_header(
        &mut self,
        protocol: &crate::protocol::Protocol,
        member: &Text,
        site: Span,
    ) -> crate::Result<Option<verum_common::Shared<FunctionDecl>>> {
        let (owner, _, function) =
            self.protocol_default_source(protocol, member)
                .ok_or_else(|| {
                    invalid(
                        site,
                        "the default accumulator method has no checked declaration or source body",
                    )
                })?;
        self.selected_source_method_header(&owner, &function, Some(&protocol.name), site)
    }

    pub(in crate::infer) fn selected_source_method_header(
        &mut self,
        owner: &Text,
        method: &FunctionDecl,
        declared_by: Option<&Text>,
        site: Span,
    ) -> crate::Result<Option<verum_common::Shared<FunctionDecl>>> {
        let declaration = verum_common::Shared::new(method.clone());
        if method.body.is_none() {
            return Ok(Some(declaration));
        }
        if let Some(discovery) = self.source_type_registration.consume_discovery.as_mut() {
            let key = (owner.clone(), method.span);
            if let Some(known) = discovery.known.get(&key) {
                if known.static_member != declared_by.is_none()
                    || known.default_owner.as_ref() != declared_by
                    || !same_consuming_declaration(owner, &known.original, method, site)?
                {
                    return Err(invalid(site, "conflicting selected method declarations"));
                }
                return Ok(Some(known.header.clone()));
            }
            if let Some(prior) = discovery
                .unresolved
                .iter()
                .find(|row| row.owner == *owner && row.source.span == method.span)
            {
                if prior.static_member != declared_by.is_none()
                    || prior.default_owner.as_ref() != declared_by
                    || !same_consuming_declaration(owner, &prior.source, method, site)?
                {
                    return Err(invalid(site, "conflicting pending mutator declarations"));
                }
            } else {
                if discovery.unresolved.len() >= MAX_SOURCE_CALL_STEPS {
                    return Err(invalid(site, "too many pending mutator declarations"));
                }
                discovery.unresolved.push(CheckedConsumptionSource {
                    owner: owner.clone(),
                    source: declaration,
                    static_member: declared_by.is_none(),
                    receiver_member: false,
                    default_owner: declared_by.cloned(),
                });
            }
            // The enclosing queue revisits the caller after checking this body.
            return Ok(None);
        }
        let graph = verum_common::Shared::new(parking_lot::RwLock::new(
            self.module_registry.read().clone(),
        ));
        let mut budget = MAX_SOURCE_CALL_STEPS;
        self.validate_consumption_source(
            owner,
            &declaration,
            declared_by.is_none(),
            false,
            declared_by,
            &graph,
            &mut budget,
            site,
        )
        .map(|entry| Some(entry.header))
    }

    pub(in crate::infer) fn checked_applied_source_signature(
        &mut self,
        owner: &Text,
        declaration: &verum_common::Shared<FunctionDecl>,
        static_member: bool,
        graph: &verum_common::Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
        budget: &mut usize,
        site: Span,
    ) -> crate::Result<verum_common::Shared<FunctionDecl>> {
        Ok(self
            .validate_consumption_source(
                owner,
                declaration,
                static_member,
                false,
                None,
                graph,
                budget,
                site,
            )?
            .header)
    }

    /// The declaring source may follow the caller. During evidence discovery,
    /// schedule its actual selected body and revisit the caller after validation.
    pub(in crate::infer) fn selected_source_applications(
        &mut self,
        owner: &Text,
        method: &FunctionDecl,
        site: Span,
    ) -> crate::Result<List<verum_ast::ty::ConsumedApplicationCondition>> {
        if let Some(known) = self.type_registry.checked_consumed_applications(method.span) {
            return Ok(List::from(known));
        }
        let source = verum_common::Shared::new(method.clone());
        if let Some(discovery) = self.source_type_registration.consume_discovery.as_mut() {
            let key = (owner.clone(), method.span);
            if let Some(known) = discovery.known.get(&key) {
                if !same_consuming_declaration(owner, &known.original, method, site)? {
                    return Err(invalid(site, "conflicting selected implementation method sources"));
                }
                return known.receiver_applications.clone()
                    .ok_or_else(|| invalid(site, "the selected method has no checked receiver applications"));
            }
            if let Some(entry) = discovery.unresolved.iter().find(|e| e.owner == *owner && e.source.span == method.span) {
                if !entry.receiver_member || !same_consuming_declaration(owner, &entry.source, method, site)? {
                    return Err(invalid(site, "conflicting selected consuming method dependencies"));
                }
            } else {
                if discovery.unresolved.len() >= MAX_SOURCE_CALL_STEPS {
                    return Err(invalid(site, "too many selected consuming implementation methods"));
                }
                discovery.unresolved.push(CheckedConsumptionSource {
                    owner: owner.clone(), source, static_member: true, receiver_member: true, default_owner: None,
                });
            }
            return Ok(List::new());
        }
        let graph = verum_common::Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut budget = MAX_SOURCE_CALL_STEPS;
        let checked = self.validate_consumption_source(
            owner,
            &source,
            true,
            true,
            None,
            &graph,
            &mut budget,
            site,
        )?;
        let conditions = checked.receiver_applications.ok_or_else(|| invalid(site, "missing checked implementation receiver requirements"))?;
        for condition in &conditions {
            self.type_registry.retain_consumed_application(method.span, condition.clone());
        }
        self.type_registry.complete_consumed_application_check(method.span, true);
        Ok(conditions)
    }

    fn validate_consumption_source(
        &mut self,
        owner: &Text,
        declaration: &verum_common::Shared<FunctionDecl>,
        static_member: bool,
        receiver_member: bool,
        default_owner: Option<&Text>,
        graph: &verum_common::Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
        budget: &mut usize,
        site: Span,
    ) -> crate::Result<VerifiedConsumptionSource> {
        use verum_ast::source_signature::{
            set_checked_consumed_applications, set_checked_consumed_results,
        };
        let invalid_at = |message| invalid(site, message);
        let mut known = Map::new();
        let root = (owner.clone(), declaration.span);
        let mut pending = List::from_single((
            CheckedConsumptionSource {
                owner: owner.clone(),
                source: declaration.clone(),
                static_member,
                receiver_member,
                default_owner: default_owner.cloned(),
            },
            false,
        ));
        let mut active = verum_common::Set::new();
        let mut prepared: Option<PreparedConsumptionScope> = None;
        while let Some((entry, recheck)) = pending.pop() {
            let key = (entry.owner.clone(), entry.source.span);
            if let Some(prior) = known.get(&key) {
                let prior: &VerifiedConsumptionSource = prior;
                if prior.default_owner != entry.default_owner || prior.static_member != entry.static_member
                    || prior.receiver_applications.is_some() != entry.receiver_member
                    || !same_consuming_declaration(&entry.owner, &prior.original, &entry.source, site)? {
                    return Err(invalid_at(
                        "ambiguous consuming declaration in the evidence graph",
                    ));
                }
                continue;
            }
            if !recheck && !active.insert(key.clone()) {
                return Err(invalid_at("cyclic unverified consuming declarations"));
            }
            let result_mutators = super::result_mutators::needs_result_mutator_evidence(&entry.source);
            let unary_mutator = entry.static_member && verum_ast::source_signature::unary_mutator(&entry.source);
            let consuming_default = entry.default_owner.is_some()
                && verum_ast::source_signature::needs_checked_consumed_default(&entry.source);
            let needs_body = result_mutators || unary_mutator || needs_checked_consumed_results(&entry.source)
                || verum_ast::source_signature::needs_checked_parameter_writes(&entry.source)
                || entry.static_member && super::owned_parameter_results::possible_method_await(&entry.source)
                || !entry.static_member && needs_checked_slot_applications(&entry.source);
            if !entry.receiver_member && !consuming_default
                && (!needs_body || checked_inputs(&entry.source, entry.static_member))
            {
                active.remove(&key);
                known.insert(
                    key,
                    VerifiedConsumptionSource {
                        original: entry.source.clone(),
                        header: entry.source,
                        static_member: entry.static_member,
                        receiver_applications: None, default_owner: entry.default_owner,
                    },
                );
                continue;
            }
            let lexical = self.callable_source_module(&entry.owner).ok_or_else(|| {
                invalid_at("the declaring source of a consuming function is unavailable")
            })?;
            // Preparation can load declarations. Each entry must observe the
            // generation left by the previous one, including its read recorder.
            let registry = graph.read().clone();
            if !recheck && !entry.static_member && !entry.receiver_member
                && entry.default_owner.is_none()
                && let Some(cache) = &self.source_type_registration.module_consumption_proofs
                && cache.matches(&entry.owner, &lexical, &registry)
                && let Some(verified) = cache.verified.get(&entry.source.span)
                && (std::ptr::eq(&*verified.original, &*entry.source)
                    || matches!(
                        same_consuming_declaration(&entry.owner, &verified.original, &entry.source, site),
                        Ok(true)
                    ))
            {
                self.check_analysis_control()?;
                *budget = budget
                    .checked_sub(1)
                    .ok_or_else(|| invalid_at("too many pending consuming declarations"))?;
                active.remove(&key);
                known.insert(key, verified.clone());
                continue;
            }
            *budget = budget
                .checked_sub(1)
                .ok_or_else(|| invalid_at("too many pending consuming declarations"))?;
            let mut scope = if let Some(scope) = prepared.take()
                && scope.accepts(&entry, &lexical, &registry)
            {
                scope
            } else {
                *budget = budget
                    .checked_sub(lexical.module().items.len().max(1))
                    .ok_or_else(|| invalid_at("too many pending consuming declarations"))?;
                let checker = self
                    .prepare_callable_evidence(&entry.owner, lexical.module(), graph)
                    .ok_or_else(|| {
                        invalid_at("cannot prepare the declaring module of a consuming function")
                    })?;
                PreparedConsumptionScope {
                    owner: entry.owner.clone(),
                    lexical: lexical.clone(),
                    registry,
                    checker,
                    checked: List::new(),
                }
            };
            let checker = &mut scope.checker;
            checker.source_type_registration.consume_discovery = Some(ConsumptionDiscovery {
                known: std::mem::take(&mut known),
                unresolved: List::new(),
            });
            let mut selected_protocol = false;
            let result = if let Some(declaring) = &entry.default_owner {
                let protocol=checker.protocol_checker.read().get_protocol_definition(declaring)
                    .cloned().ok_or_else(||invalid_at("the accumulator default has no declaring protocol"))?;
                let (owner,_,method) = checker.protocol_default_source(&protocol,&entry.source.name.name)
                    .ok_or_else(||invalid_at("the selected accumulator default has no source"))?;
                if owner!=entry.owner || !same_consuming_declaration(&owner,&method,&entry.source,site)? {
                    return Err(invalid_at("conflicting selected accumulator default sources"));
                }
                let parameters=protocol.source_parameters.as_deref()
                    .ok_or_else(||invalid_at("the selected accumulator default has no source telescope"))?;
                checker.check_selected_protocol_default(&protocol,parameters,&method).map(|_|())
            } else if entry.static_member {
                // The caller already selected the declaring method and instantiated
                // its implementation receiver. This fresh checker has only the
                // declaration module. Match the complete source, including its body.
                let mut selected = None;
                for item in &lexical.module().items {
                    let verum_ast::ItemKind::Impl(block) = &item.kind else { continue };
                    if !checker.cfg_evaluator.should_include(&item.attributes) { continue; }
                    for member in &block.items {
                        let verum_ast::decl::ImplItemKind::Function(function) = &member.kind else { continue };
                        if function.span == entry.source.span
                            && checker.cfg_evaluator.should_include(&member.attributes)
                            && same_consuming_declaration(&entry.owner, function, &entry.source, site)?
                        {
                            if selected.replace(block).is_some() {
                                return Err(invalid_at("multiple implementations contain the selected static method"));
                            }
                        }
                    }
                }
                let block = selected.ok_or_else(|| invalid_at("cannot identify the declaring implementation of the selected static method"))?;
                selected_protocol = matches!(block.kind, verum_ast::decl::ImplKind::Protocol { .. });
                checker.check_selected_impl_member(block, &entry.source)
            } else {
                checker.check_function(&entry.source).map(|_| ())
            };
            let discovery = checker
                .source_type_registration
                .consume_discovery
                .take()
                .unwrap();
            known = discovery.known;
            if !discovery.unresolved.is_empty() {
                if discovery.unresolved.len() > budget.saturating_sub(pending.len() + 1) {
                    return Err(invalid_at("too many pending consuming declarations"));
                }
                pending.push((entry, true));
                pending.extend(
                    discovery
                        .unresolved
                        .into_iter()
                        .rev()
                        .map(|child| (child, false)),
                );
                continue;
            }
            result?;
            let deferred = checker.take_deferred_errors();
            let rejection = deferred.first().or_else(|| checker.diagnostic_sources().first())
                .map(|error| error.to_diagnostic().message().to_owned())
                .or_else(|| checker.diagnostics().iter().find(|d| d.is_error()).map(|d| d.message().to_owned()));
            if let Some(reason) = rejection {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: format!("cannot publish the requirements of a rejected consuming declaration `{}.{}`: {reason}",
                        entry.owner, entry.source.name.as_str()).into(),
                    span: site,
                });
            }
            let mut function =
                verum_ast::source_signature::capture_source_signature(&entry.source, entry.static_member)
                    .map_err(|why| TypeError::OtherWithCodeSpanned {
                        code: "E312".into(),
                        msg: why,
                        span: site,
                    })?;
            let parameters = checker.type_registry.inferred_borrowed_parameter_results(entry.source.span);
            let receiver_applications = if entry.receiver_member {
                if !selected_protocol { return Err(invalid_at("a consuming receiver requires a selected protocol implementation")); }
                Some(List::from(checker.type_registry.checked_consumed_applications(entry.source.span)
                    .ok_or_else(|| invalid_at("the selected implementation method was not checked"))?))
            } else { None };
            if consuming_default {
                let conditions = checker.type_registry.consumed_result_conditions(entry.source.span)
                    .ok_or_else(|| invalid_at("the selected consuming default has no verified result requirements"))?;
                set_checked_consumed_results(&mut function, conditions);
            }
            if result_mutators || unary_mutator {
                let contract=checker.type_registry.receiver_write_contract(&entry.source.name)
                    .ok_or_else(||invalid_at("the result's selected receiver writes were not verified"))?;
                verum_ast::source_signature::set_checked_receiver_writes(&mut function,contract.clone());
            }
            // The enclosing implementation owns a mutable receiver's conditions.
            if !entry.receiver_member && entry.default_owner.is_none() {
                if selected_protocol || entry.source.is_method() {
                    verum_ast::source_signature::set_checked_implementation_parameter_results(&mut function, parameters);
                } else if entry.static_member {
                    verum_ast::source_signature::set_checked_static_borrowed_parameter_results(&mut function, parameters);
                } else {
                    if needs_checked_consumed_results(&entry.source) || needs_checked_slot_applications(&entry.source) {
                    let applied = checker.type_registry.checked_consumed_applications(entry.source.span)
                        .ok_or_else(|| invalid_at("missing checked applied receiver obligations"))?;
                    set_checked_consumed_applications(&mut function, applied);
                    }
                    if needs_checked_consumed_results(&entry.source) {
                        let ordinary = checker.type_registry.consumed_result_conditions(entry.source.span)
                            .ok_or_else(|| invalid_at("missing checked consuming receiver obligations"))?;
                        set_checked_consumed_results(&mut function, ordinary);
                        verum_ast::source_signature::set_checked_borrowed_parameter_results(&mut function, parameters);
                    }
                }
            }
            if !selected_protocol && (!entry.static_member || entry.source.is_method())
                && let Some(awaited) = checker.type_registry.checked_awaited_parameter_results(entry.source.span)
            {
                verum_ast::source_signature::set_checked_awaited_parameter_results(
                    &mut function, awaited, checker.type_registry.awaited_applications(entry.source.span),
                );
            }
            if !selected_protocol && !entry.static_member && !entry.source.is_method() {
                if let Some(conditions) = checker.type_registry.checked_callable_results(entry.source.span) {
                    verum_ast::source_signature::set_checked_callable_results(&mut function, conditions);
                }
                if let Some(conditions) = checker.type_registry.checked_receiver_results(entry.source.span) {
                    verum_ast::source_signature::set_checked_receiver_results(&mut function, conditions);
                }
            }
            // Only a fully verified body may contribute a reusable lexical
            // scope. A deferred or rejected body leaves speculative facts.
            if !entry.static_member && entry.default_owner.is_none() {
                scope.checked.push(entry.source.span);
                prepared = Some(scope);
            }
            active.remove(&key);
            known.insert(
                key,
                VerifiedConsumptionSource {
                    original: entry.source,
                    header: verum_common::Shared::new(function),
                    static_member: entry.static_member,
                    receiver_applications, default_owner: entry.default_owner,
                },
            );
        }
        let result = known
            .get(&root)
            .cloned()
            .ok_or_else(|| invalid_at("the consuming declaration has no completed proof"))?;
        if self.source_type_registration.module_consumption_proofs.is_some()
            && let Some(lexical) = self.callable_source_module(owner)
            && let Some(cache) = &mut self.source_type_registration.module_consumption_proofs
            && {
                let current = graph.read().clone();
                cache.matches(owner, &lexical, &current)
            }
        {
            for ((declaring, span), verified) in known {
                if cache.verified.len() >= MAX_SOURCE_CALL_STEPS {
                    break;
                }
                if declaring == *owner
                    && !verified.static_member
                    && verified.receiver_applications.is_none()
                    && verified.default_owner.is_none()
                    && !std::ptr::eq(&*verified.original, &*verified.header)
                {
                    cache.verified.entry(span).or_insert(verified);
                }
            }
        }
        Ok(result)
    }
}
