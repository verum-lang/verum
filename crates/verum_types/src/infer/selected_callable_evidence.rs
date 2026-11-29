//! Refine an open callback contract using the source declarations selected by
//! ordinary expression inference. Check every reachable operation before using
//! the result. An unresolved or dynamic call keeps the callback unrestricted.
use super::*;

impl CallInstance {
    pub(super) fn specialize(&mut self, matcher: &crate::unify::Unifier) {
        for parameter in &mut self.parameters {
            *parameter = matcher.apply(parameter);
        }
        if let Some(result) = &mut self.result {
            *result = matcher.apply(result);
        }
        if let Some(receiver) = &mut self.receiver {
            *receiver = matcher.apply(receiver);
        }
    }
}

impl TypeChecker {
    pub(super) fn call_obligation(
        &self,
        span: Span,
        receiver_site: Option<Span>,
        retire_result: bool,
    ) -> Option<CallObligation> {
        use verum_ast::FunctionParamKind;
        let target = self.type_registry.callable_declaration(span)?;
        let source = self.selected_callable_source(span, &target.0, &target.1)?;
        let Type::Function {
            params,
            return_type,
            ..
        } = self
            .unifier
            .apply(self.type_registry.lookup_call_target(span)?)
        else {
            return None;
        };
        let receiver = self
            .type_registry
            .declared_receiver(span)
            .or_else(|| {
                // The write/loan receipt publishes borrowed and forwarded
                // receivers. Other consuming methods own their typed operand.
                if !matches!(
                    target.1.params.first()?.kind,
                    FunctionParamKind::SelfValue
                        | FunctionParamKind::SelfValueMut
                        | FunctionParamKind::SelfOwn
                        | FunctionParamKind::SelfOwnMut
                ) {
                    return None;
                }
                self.type_registry.lookup_expr(receiver_site?)
            })
            .map(|ty| self.unifier.apply(ty));
        let instance = CallInstance {
            parameters: params,
            result: Some(*return_type),
            receiver,
        };
        Some(CallObligation {
            span,
            target: target.clone(),
            source,
            instance,
            retire_result,
        })
    }

    /// Retain only argument loans present at a checked return of this shared
    /// method. The receiver and its stored loans stay live at the call site.
    pub(in crate::infer) fn checked_method_return_parameters(&self, call: Span) -> Option<List<bool>> {
        use verum_ast::FunctionParamKind;
        if self.source_type_registration.checking_callable_evidence { return None; }
        let (owner, declaration) = self.type_registry.callable_declaration(call)?;
        if !has_explicit_source_semantics(declaration) || declaration.params.len() < 2
            || !matches!(declaration.params.first()?.kind, FunctionParamKind::SelfRef)
        { return None; }
        let Type::Function { ref params, .. } = *self.type_registry.lookup_call_target(call)? else { return None; };
        if params.len() + 1 != declaration.params.len()
            || !params.iter().all(|ty| matches!(ty, Type::Reference { mutable: false, .. }))
        { return None; }
        let selected = self.selected_callable_source(call, owner, declaration)?;
        let item = selected.inherent_method_item()?;
        let module = selected.source.module();
        if module.items.len() > MAX_SOURCE_CALL_STEPS { return None; }
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut checker = self.prepare_callable_evidence(owner, module, &graph)?;
        checker.source_type_registration.returned_loan_inputs = Some(
            crate::infer::reference_origin::ReturnedLoanInputs {
                signature: declaration.return_type.as_ref()?.span,
                names: Some(Set::new()), saw_return: false,
            },
        );
        checker.check_item(&item).ok()?;
        if !checker.take_deferred_errors().is_empty() || !checker.diagnostic_sources().is_empty()
            || checker.diagnostics().iter().any(|error| error.is_error()) { return None; }
        let proof = checker.source_type_registration.returned_loan_inputs?;
        if !proof.saw_return { return None; }
        let names = proof.names?;
        declaration.params.iter().skip(1).map(|param| match &param.kind {
            FunctionParamKind::Regular { pattern, default_value: None, .. } => match &pattern.kind {
                PatternKind::Ident { name, by_ref: false, subpattern: None, .. } =>
                    Some(names.contains(&name.name)),
                _ => None,
            },
            _ => None,
        }).collect()
    }

    /// A selected destructive read may return the loans in the old value
    /// without lending its receiver. The source checker resolves the exchange
    /// and its constructors in the method's own module.
    pub(in crate::infer) fn checked_receiver_exchange_result(&self, call: Span) -> bool {
        let Some((_, declaration)) = self.type_registry.callable_declaration(call) else { return false; };
        let [parameter] = declaration.params.as_slice() else { return false; };
        if self.source_type_registration.checking_callable_evidence
            || !has_explicit_source_semantics(declaration)
            || !matches!(parameter.kind, verum_ast::FunctionParamKind::SelfRefMut)
        { return false; }
        let Some(verum_ast::FunctionBody::Block(block)) = declaration.body.as_ref() else { return false; };
        let Some(Expr { kind: ExprKind::Match { expr: subject, arms }, .. }) = block.expr.as_deref() else { return false; };
        let ExprKind::Call { args, .. } = &subject.kind else { return false; };
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let Some(checker) = self.checked_projection_owner(call, &graph, &mut remaining) else { return false; };
        let Some((slot, Some(replacement))) = checker.exchange_parameters(subject.span) else { return false; };
        args.get(slot).is_some_and(|argument| matches!(&argument.kind, ExprKind::Path(path)
            if matches!(path.segments.as_slice(), [verum_ast::PathSegment::SelfValue])))
            && args.get(replacement).is_some_and(|value|
                crate::infer::returned_values::exchange_transfers_values(&checker, &block.stmts, value, arms))
    }

    pub(in crate::infer) fn checked_source_calls_are_synchronous(
        &mut self,
        expression: &Expr,
    ) -> bool {
        if self.source_type_registration.checking_callable_evidence { return false; }
        let mut pending = List::new();
        if !self.synchronous_cleanup(ScopeCleanup::for_expression(&self.cfg_evaluator, expression), None, Some(&mut pending)) { return false; }
        let local = self.property_inferrer.infer_local_operations(expression);
        let mut calls = Calls {
            checker: self,
            bound: PropertyRequirement::AtMost(local),
            source: None,
            obligations: Some(&mut pending),
        };
        calls.visit_expr(expression);
        if calls.bound.may_be_async() || pending.is_empty() {
            return false;
        }
        let selected_sites: List<_> = pending.iter().map(|call| (call.span, call.target.clone())).collect();
        if !self.prove_synchronous_calls(pending) { return false; }
        for (span, target) in selected_sites {
            self.type_registry.publish_synchronous_call(span, &target);
        }
        true
    }

    /// Taking a named function as a value needs the same checked body as a
    /// closure calling it. A lexical function parameter has no source identity.
    pub(in crate::infer) fn check_named_callable_contract(
        &self,
        scheme: &crate::TypeScheme,
        span: Span,
        value: &mut crate::context::InstantiatedScheme,
    ) -> crate::Result<()> {
        let Type::Function {
            params,
            return_type,
            property_requirement,
            properties: None,
            ..
        } = &mut value.ty
        else {
            return Ok(());
        };
        if *property_requirement != PropertyRequirement::Unrestricted
            || span.is_empty()
            || self.source_type_registration.checking_callable_evidence
            || self.source_type_registration.direct_callee == Some(span)
        {
            return Ok(());
        }
        let Some((owner, declaration)) = &scheme.callable_source else {
            return Ok(());
        };
        if declaration.body.is_none() || has_implicit_call_computation(declaration) {
            return Ok(());
        }
        let Some(source) = self.selected_callable_source(span, owner, declaration) else {
            return Ok(());
        };
        let mut instance = CallInstance {
            parameters: params.clone(),
            result: Some(return_type.as_ref().clone()),
            receiver: None,
        };
        if let Some((
            site,
            Type::Function {
                params: inputs,
                return_type: output,
                ..
            },
        )) = &self.source_type_registration.expected_callable
            && *site == span
            && params
                .iter()
                .chain([return_type.as_ref()])
                .any(|ty| !ty.free_vars().is_empty())
        {
            // Context fixes the generic value's instance. Do not bind outer
            // variables or assume the requested computational property here.
            let mut matcher = crate::unify::Unifier::new();
            matcher.enter_rigid_scope(
                inputs
                    .iter()
                    .chain([output.as_ref()])
                    .flat_map(Type::free_vars)
                    .map(|variable| (variable, Text::from("caller"), false, None)),
            );
            if inputs.len() != params.len()
                || params
                    .iter()
                    .chain([return_type.as_ref()])
                    .zip(inputs.iter().chain([output.as_ref()]))
                    .any(|(term, required)| matcher.unify(term, required, span).is_err())
            {
                return Ok(());
            }
            instance.specialize(&matcher);
            // An inadmissible replacement of a live value invalidates this
            // instance before its computational properties come into play.
            for write in &value.referent_overwrites {
                let mut write = write.clone();
                write.owner = matcher.apply(&write.owner);
                self.check_instantiated_referent_overwrite(&write, span)?;
            }
        }
        let selected = CallObligation {
            span,
            target: (owner.clone(), declaration.clone()),
            source,
            instance,
            retire_result: false,
        };
        if self.prove_synchronous_calls(List::from_single(selected)) {
            *property_requirement = PropertyRequirement::source_callable(false);
        }
        Ok(())
    }

    fn prove_synchronous_calls(&self, mut pending: List<CallObligation>) -> bool {
        let graph = Shared::new(parking_lot::RwLock::new(
            self.module_registry.read().clone(),
        ));
        let mut prepared: Map<Text, TypeChecker> = Map::new();
        let mut visited: Map<_, (SourceFunction, List<(CallInstance, bool)>)> = Map::new();
        let mut checked_implementations = Set::new();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        while let Some(CallObligation {
            target: (owner, declaration),
            source: selected,
            instance,
            retire_result,
            ..
        }) = pending.pop()
        {
            let Some(next) = remaining.checked_sub(1) else {
                return false;
            };
            remaining = next;
            let key = (owner.clone(), selected.identity());
            let specialization = (instance, retire_result);
            if visited
                .get(&key)
                .is_some_and(|(_, instances)| instances.contains(&specialization))
            {
                continue;
            }
            if has_implicit_call_computation(&declaration) || declaration.body.is_none() {
                return false;
            }
            if !prepared.contains_key(&owner) {
                let source = selected.source.module();
                let Some(next) = remaining.checked_sub(source.items.len()) else {
                    return false;
                };
                remaining = next;
                let Some(context) = self.prepare_callable_evidence(&owner, source, &graph) else {
                    return false;
                };
                prepared.insert(owner.clone(), context);
            }
            let checker = prepared.get_mut(&owner).expect("prepared callable owner");
            let item = &selected.source.module().items[selected.item];
            // Checking the same syntax twice creates distinct inference
            // variables at its call spans. Keep the original selected targets
            // and apply each new concrete instance to those checked types.
            let checked = match (&item.kind, selected.member) {
                _ if visited.contains_key(&key) => Ok(()),
                (ItemKind::Impl(implementation), Some(_))
                    if matches!(implementation.kind, verum_ast::decl::ImplKind::Inherent(_)) =>
                {
                    let Some(item) = selected.inherent_method_item() else {
                        return false;
                    };
                    checker.check_item(&item)
                }
                (ItemKind::Impl(implementation), _) => {
                    // Protocol conformance and its published identity belong to the
                    // complete implementation, including its associated types.
                    if checked_implementations.insert((owner.clone(), selected.item)) {
                        let Some(next) = remaining.checked_sub(implementation.items.len()) else {
                            return false;
                        };
                        remaining = next;
                        checker.check_item(item)
                    } else {
                        Ok(())
                    }
                }
                _ => checker.check_item(item),
            };
            if checked.is_err()
                || !checker.take_deferred_errors().is_empty()
                || !checker.diagnostic_sources().is_empty()
                || checker
                    .diagnostics()
                    .iter()
                    .any(|diagnostic| diagnostic.is_error())
            {
                return false;
            }
            if !checker.collect_callable_evidence(
                &declaration,
                &specialization.0,
                retire_result,
                &mut pending,
            ) {
                tracing::debug!(target: "verum_types::callable_contract", %owner, name = %declaration.name.name,
                    "selected source body retains an open callback contract");
                return false;
            }
            visited
                .entry(key)
                .or_insert_with(|| (selected, List::new()))
                .1
                .push(specialization);
        }
        true
    }

    fn collect_callable_evidence(
        &mut self,
        function: &FunctionDecl,
        instance: &CallInstance,
        retire_result: bool,
        pending: &mut List<CallObligation>,
    ) -> bool {
        let Some(body) = &function.body else {
            return false;
        };
        let result = instance.result.as_ref();
        let receiver = instance.receiver.as_ref();
        let mut matcher = crate::unify::Unifier::new();
        // A generic producer can retire a different value at each call. Only its
        // own variables may be specialized by the selected client's signature.
        matcher.enter_rigid_scope(
            instance
                .parameters
                .iter()
                .chain(result)
                .chain(receiver)
                .flat_map(Type::free_vars)
                .map(|variable| (variable, Text::from("caller"), false, None)),
        );
        let mut actuals = instance.parameters.iter();
        let self_name = Text::from("self");
        let mut retired = List::new();
        for parameter in &function.params {
            use verum_ast::FunctionParamKind::*;
            let (name, actual) = match &parameter.kind {
                Regular { pattern, .. } => {
                    let PatternKind::Ident { name, .. } = &pattern.kind else {
                        return false;
                    };
                    let Some(actual) = actuals.next() else {
                        return false;
                    };
                    (&name.name, actual)
                }
                _ if receiver.is_some() => (&self_name, receiver.expect("matched receiver")),
                SelfRef | SelfRefMut | SelfRefChecked | SelfRefCheckedMut | SelfRefUnsafe
                | SelfRefUnsafeMut => continue,
                SelfValue | SelfValueMut | SelfOwn | SelfOwnMut => {
                    let Some(ty) = self.type_registry.lookup_var(parameter.span, &self_name) else {
                        return false;
                    };
                    let ty = self.unifier.apply(ty);
                    if !ty.free_vars().is_empty() {
                        return false;
                    }
                    retired.push((ty, parameter.span));
                    continue;
                }
                _ => return false,
            };
            let Some(formal) = self.type_registry.lookup_var(parameter.span, name) else {
                return false;
            };
            let formal = self.unifier.apply(formal);
            if !formal.free_vars().is_empty()
                && matcher.unify(&formal, actual, parameter.span).is_err()
            {
                return false;
            }
            retired.push((matcher.apply(&formal), parameter.span));
        }
        if actuals.next().is_some() {
            return false;
        }
        if let Some(formal) = self.type_registry.lookup_func_return(function.span) {
            let formal = self.unifier.apply(formal);
            if let Some(result) = result
                && !formal.free_vars().is_empty()
                && matcher.unify(&formal, result, function.span).is_err()
            {
                return false;
            }
            if retire_result {
                retired.push((matcher.apply(&formal), function.span));
            }
        } else if retire_result {
            return false;
        }
        if !self.synchronous_cleanup(
            ScopeCleanup::for_body(&self.cfg_evaluator, body),
            Some(&matcher),
            Some(pending),
        ) {
            return false;
        }
        for (ty, site) in retired {
            if !self.return_value_has_trivial_cleanup(&ty) && !self.storage_cleanup(&ty, site, Some(pending)) {
                return false;
            }
        }
        let first = pending.len();
        let local = self.property_inferrer.infer_function_body(body);
        let mut calls = Calls {
            checker: self,
            bound: PropertyRequirement::AtMost(local),
            source: None,
            obligations: Some(pending),
        };
        match body {
            verum_ast::FunctionBody::Block(block) => calls.visit_block(block),
            verum_ast::FunctionBody::Expr(expression) => calls.visit_expr(expression),
        }
        if calls.bound.may_be_async() {
            return false;
        }
        for call in pending.iter_mut().skip(first) {
            call.instance.specialize(&matcher);
        }
        true
    }

    /// Check a selected inherent method in its declaring module. Its body can
    /// then supply the resolved inner calls and field types to a client.
    pub(in crate::infer) fn checked_projection_owner(
        &self,
        call: Span,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
        remaining: &mut usize,
    ) -> Option<TypeChecker> {
        let (owner, declaration) = self.type_registry.callable_declaration(call)?;
        let selected = self.selected_callable_source(call, owner, declaration)?;
        let item = selected.inherent_method_item()?;
        let module = selected.source.module();
        *remaining = remaining.checked_sub(module.items.len())?;
        let mut checker = self.prepare_callable_evidence(owner, module, graph)?;
        checker.check_item(&item).ok()?;
        (checker.take_deferred_errors().is_empty()
            && checker.diagnostic_sources().is_empty()
            && !checker.diagnostics().iter().any(|error| error.is_error()))
        .then_some(checker)
    }

    pub(super) fn prepare_callable_evidence(
        &self,
        owner: &Text,
        source: &verum_ast::Module,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
    ) -> Option<TypeChecker> {
        let mut checker = match &self.core_metadata {
            Some(metadata) => TypeChecker::new_with_core(metadata.clone()),
            None => TypeChecker::with_minimal_context(),
        };
        checker.source_type_registration.checking_callable_evidence = true;
        checker.set_cfg_target(self.cfg_evaluator.config().clone());
        checker.analysis_control = self.analysis_control.clone();
        checker.set_cubical_enabled(self.unifier.cubical_enabled());
        checker.set_dependent_enabled(self.dependent_enabled);
        checker.set_higher_kinded_enabled(self.higher_kinded_enabled);
        checker.set_universe_poly_enabled(self.universe_poly_enabled);
        checker.set_coinductive_enabled(self.coinductive_enabled);
        checker.set_quotient_enabled(self.quotient_enabled);
        checker.set_instance_search_enabled(self.instance_search_enabled);
        checker.set_coherence_check_depth(self.coherence_check_depth);
        checker.set_higher_kinded_protocols_enabled(self.higher_kinded_protocols_enabled());
        checker.set_generic_associated_types_enabled(self.generic_associated_types_enabled());
        {
            let policy = self.protocol_checker.read();
            checker.set_protocol_resolution_strategy(policy.resolution_strategy().clone());
            checker.set_protocol_blanket_impls(policy.blanket_impls_allowed());
            checker.set_protocol_coherence_mode(policy.coherence_mode());
        }
        checker.register_builtins();
        checker.set_current_module_path(owner.clone());
        checker.set_module_registry(graph.clone());
        checker.register_stdlib_types_for_module(source);
        let mut module = source.clone();
        if verum_ast::prelude::implicit_prelude_path(&module)
            .is_some_and(|path| graph.read().get_by_path(path).is_some())
        {
            verum_ast::prelude::inject_implicit_prelude_mount(&mut module);
        }
        if !checker.prepare_module_declarations(&module).is_empty()
            || !checker.take_deferred_errors().is_empty()
            || !checker.diagnostic_sources().is_empty()
            || checker
                .diagnostics()
                .iter()
                .any(|diagnostic| diagnostic.is_error())
        {
            return None;
        }
        checker.enter_module_declarations(&module);
        Some(checker)
    }

    pub(super) fn callable_source_module(&self, owner: &Text) -> Option<CallableSource> {
        self
            .source_type_registration
            .local_declarations
            .iter()
            .rev()
            .find(|(path, _)| path == owner)
            .or_else(|| self.source_type_registration.prepared_source.as_ref()
                .filter(|(path, _)| path == owner && owner == &self.current_module_path))
            .map(|(_, ast)| CallableSource::Lexical(ast.clone()))
            .or_else(|| {
                self.module_registry
                    .read()
                    .get_by_path_aliased(owner)
                    .map(CallableSource::Registered)
            })
    }

    /// Resolve in the checker's call-site environment before traversing a
    /// provider's body. Generated declarations can share names and spans.
    pub(super) fn selected_callable_source(
        &self,
        span: Span,
        owner: &Text,
        selected: &FunctionDecl,
    ) -> Option<SourceFunction> {
        use verum_ast::decl::{ImplItemKind, ImplKind};
        let source = self.callable_source_module(owner)?;
        let mut found = None;
        for (item, entry) in source.module().items.iter().enumerate() {
            if !self.cfg_evaluator.should_include(&entry.attributes) {
                continue;
            }
            match &entry.kind {
                ItemKind::Function(function)
                    if function.span == selected.span && function == selected =>
                {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(SourceFunction {
                        source: source.clone(),
                        item,
                        member: None,
                    });
                }
                ItemKind::Impl(implementation) => {
                    for (index, entry) in implementation.items.iter().enumerate() {
                        if let ImplItemKind::Function(function) = &entry.kind
                            && function.span == selected.span
                            && function == selected
                            && self.cfg_evaluator.should_include(&entry.attributes)
                        {
                            if !matches!(implementation.kind, ImplKind::Inherent(_))
                                && !self.selected_protocol_implementation(span, owner, implementation, &function.name.name)
                            {
                                return None;
                            }
                            if found.is_some() {
                                return None;
                            }
                            found = Some(SourceFunction {
                                source: source.clone(),
                                item,
                                member: Some(index),
                            });
                        }
                    }
                }
                _ => {}
            }
        }
        found
    }

    fn selected_protocol_implementation(
        &self,
        span: Span,
        owner: &Text,
        source: &verum_ast::decl::ImplDecl,
        method: &Text,
    ) -> bool {
        let Some(Type::Reference { inner, .. }) = self.type_registry.declared_receiver(span) else {
            return false;
        };
        let receiver = self.unifier.normalize_aliases(&self.unifier.apply(inner));
        let protocols = self.protocol_checker.read();
        let Ok(Some(selected)) = protocols.source_impl(owner, source) else { return false };
        // An open receiver can acquire further applicable implementations after
        // substitution. For a closed receiver, use ordinary dispatch below: it
        // instantiates the implementation and proves its where clauses.
        if receiver.contains_type(|part| matches!(part,
            Type::Var(_) | Type::RecordField { .. } | Type::Array { size: None, .. }
            | Type::Meta { value: crate::ty::ValueTerm::Parameter(_) | crate::ty::ValueTerm::Inference(_), .. }
        )) || self.contains_unresolved_projection(&receiver) {
            return false;
        }
        let Ok((premises, callables)) = self.method_dispatch_premises(span) else { return false };
        let environment = self.source_type_registration.proof_environment(&premises, &callables);
        let candidates = protocols.get_implementations_in_environment(&receiver, environment);
        let mut declaring = candidates.into_iter().filter(|implementation|
            implementation.methods.contains_key(method)
                || protocols.method_source_for_implementation(implementation, method).is_some());
        declaring.next().is_some_and(|candidate| std::ptr::eq(candidate, selected)) && declaring.next().is_none()
    }
}
