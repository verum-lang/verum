//! Refine an open callback contract using the source declarations selected by
//! ordinary expression inference. Check every reachable operation before using
//! the result. An unresolved or dynamic call keeps the callback unrestricted.
use super::*;

#[cfg(test)]
#[path = "../../tests/unit/prelude_snapshot_order.rs"]
mod prelude_snapshots;

/// Item indices are local to one immutable AST. Registering a source file and
/// preparing it with its implicit prelude can give the same item different
/// indices. Cache checks in the one snapshot whose declarations are in scope.
struct PreparedCallableOwner {
    checker: Box<TypeChecker>,
    source: CallableSource,
    original: CallableSource,
    order: PreparedItemOrder,
    equivalent: Map<usize, (CallableSource, isize)>,
}

struct PreparedItemOrder {
    prefix: usize,
    // Only a filtered source needs a positional map. Retain original
    // indices in source order, including declarations with equal spans.
    retained: Option<List<usize>>,
}

impl PreparedItemOrder {
    fn position(&self, item: usize) -> Option<usize> {
        let rank = match &self.retained {
            Some(indices) => indices.binary_search(&item).ok()?,
            None => item,
        };
        self.prefix.checked_add(rank)
    }
}

impl PreparedCallableOwner {
    // Registered files and their lexical snapshots can differ by the exact
    // compiler-generated prefix. Compare the entire suffix before cfg selection.
    fn source_shift(&self, other: &verum_ast::Module) -> Option<isize> {
        let original = self.original.module();
        if original.items.len() == other.items.len() {
            return (original == other).then_some(0);
        }
        let (raw, expanded, sign) = if original.items.len() > other.items.len() {
            (other, original, 1)
        } else {
            (original, other, -1)
        };
        let prefix = expanded.items.len() - raw.items.len();
        if raw.file_id != expanded.file_id || raw.span != expanded.span
            || raw.attributes != expanded.attributes
            || !verum_ast::prelude::is_injected_prelude_mount(expanded.items.first()?, raw.file_id)
            || !verum_ast::prelude::is_injected_prelude_mount(self.source.module().items.first()?, raw.file_id)
            || verum_ast::prelude::implicit_prelude_path(raw).is_none()
            || &expanded.items.as_slice()[prefix..] != raw.items.as_slice()
        {
            return None;
        }
        if raw.is_script() {
            // Scripts may also receive demand-driven mounts. Only the
            // canonical injector can certify their exact order and contents.
            let mut expected = raw.clone();
            verum_ast::prelude::inject_implicit_prelude_mount(&mut expected);
            if &expected != expanded { return None; }
        } else if prefix != 1 {
            return None;
        }
        Some(sign * isize::try_from(prefix).ok()?)
    }

    fn new(checker: Box<TypeChecker>, owner: &Text, original: &CallableSource) -> Option<Self> {
        let source = checker.callable_source_module(owner)?;
        // Prelude insertion and cfg exclusion can cancel in the total
        // length while shifting a call onto a neighbouring declaration.
        let items = &original.module().items;
        let include = |index: usize| checker.cfg_evaluator.should_include_item(&items[index]);
        let retained = (0..items.len()).find(|&i| !include(i)).map(|first| {
            (0..first).chain((first + 1..items.len()).filter(|&i| include(i))).collect::<List<_>>()
        });
        let count = retained.as_ref().map_or(items.len(), List::len);
        let prefix = source.module().items.len().checked_sub(count)?;
        Some(Self {
            checker, source, original: original.clone(),
            order: PreparedItemOrder { prefix, retained },
            equivalent: Map::new(),
        })
    }

    fn selected_function(&mut self, selected: &SourceFunction, remaining: &mut usize) -> Option<SourceFunction> {
        let original = selected.source.module();
        if std::ptr::eq(original, self.source.module()) { return Some(selected.clone()); }
        let key = std::ptr::from_ref(original) as usize;
        let shift = if std::ptr::eq(original, self.original.module()) {
            0
        } else if let Some((_, shift)) = self.equivalent.get(&key) {
            *shift
        } else {
            *remaining = remaining.checked_sub(original.items.len())?;
            let shift = self.source_shift(original)?;
            // Keep the snapshot alive for the lifetime of its address key.
            self.equivalent.insert(key, (selected.source.clone(), shift));
            shift
        };
        Some(SourceFunction {
            source: self.source.clone(),
            item: self.order.position(selected.item.checked_add_signed(shift)?)?,
            member: selected.member,
        })
    }
}

impl CallInstance {
    pub(super) fn specialize(&mut self, matcher: &crate::unify::Unifier) {
        for parameter in self.parameters.iter_mut().chain(&mut self.default_arguments) {
            *parameter = matcher.apply(parameter);
        }
        for (_, referent) in &mut self.protocol_arguments {
            *referent = matcher.apply(referent);
        }
        for (_, captures) in &mut self.environments {
            for capture in captures { *capture = matcher.apply(capture); }
        }
        if let Some(result) = &mut self.result {
            *result = matcher.apply(result);
        }
        if let Some(receiver) = &mut self.receiver {
            *receiver = matcher.apply(receiver);
        }
    }
}

fn primitive_scalar_literal(literal: &verum_ast::LiteralKind, ty: &Type) -> bool {
    use verum_ast::LiteralKind;
    match (literal, ty) {
        (LiteralKind::Int(value), Type::Int) => value.suffix.is_none(),
        (LiteralKind::Float(value), Type::Float) => value.suffix.is_none(),
        (LiteralKind::Bool(_), Type::Bool) | (LiteralKind::Char(_), Type::Char) => true,
        _ => false,
    }
}

impl TypeChecker {
    pub(super) fn call_obligation(
        &self,
        span: Span,
        receiver_site: Option<Span>,
        arguments: &[ArgumentSite],
        retire_result: bool,
        matcher: Option<&crate::unify::Unifier>,
    ) -> Option<CallObligation> {
        use verum_ast::FunctionParamKind;
        let target = self.type_registry.callable_declaration(span)?;
        let source = self.selected_callable_source_in(span, &target.0, &target.1, matcher, None)?;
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
            retired_slot: false,
            caller_records: List::new(),
            default_arguments: List::new(),
            supplied_arguments: arguments.len(),
            protocol_arguments: self.borrowed_protocol_arguments(arguments, &params),
            parameters: params,
            environments: arguments.iter().enumerate().filter_map(|(index, site)|
                self.source_type_registration.callable_inputs.get(&site.span).and_then(Option::as_ref).cloned().map(|captures| (index, captures))).collect(),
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

    /// The caller can transfer its recorded loans when the selected function
    /// encloses each argument in a field of the result, including sum payloads.
    pub(in crate::infer) fn constructs_record_from_inputs(&mut self, span: Span, result: &Type, args: &[Expr]) -> bool {
        let Some((_, declaration)) = self.type_registry.callable_declaration(span) else { return false };
        if declaration.is_method() || !has_explicit_source_semantics(declaration) { return false; }
        let Some(body) = self.type_registry.returned_value(span).cloned() else { return false };
        let Some(Type::Function { params, contexts, .. }) = self.type_registry.explicit_input_target(span) else { return false };
        if params.len() != args.len() || contexts.as_ref().is_some_and(|c| !c.is_empty()) { return false; }
        let params: List<_> = params.iter().map(|ty| self.unifier.apply(ty)).collect();
        args.iter().zip(&params).all(|(arg, parameter)| {
            let Some(actual) = self.observed_operand_type(arg) else { return false };
            if self.types_equivalent(parameter, &actual) { return true; }
            // An inline closure can prove a stricter computational bound
            // than the field requires. Only that header can be weakened:
            // neither argument types nor the result undergo a conversion.
            let (
                Type::Function { params: inputs, return_type: output, contexts: None, .. },
                Type::Function { params: required, return_type: result, contexts: None, .. },
            ) = (&actual, parameter) else { return false };
            inputs == required && output == result
                && self.subtyping.callable_header_is_subtype(&actual, parameter)
                && !self.deref_adjustments.contains_key(&arg.span)
                && self.callable_has_closed_environment(arg)
        }) && self.record_encloses_parameters(&body, &params, result, span)
    }

    /// A checked body can exclude shared arguments from its return. The caller
    /// tracks the receiver's storage or transferred payload independently.
    pub(in crate::infer) fn checked_return_parameters(&self, call: Span, method: bool) -> Option<List<bool>> {
        use verum_ast::FunctionParamKind;
        if self.source_type_registration.checking_callable_evidence { return None; }
        let (owner, declaration) = self.type_registry.callable_declaration(call)?;
        if !has_explicit_source_semantics(declaration) || declaration.params.len() < 2 { return None; }
        let consumed_arms = if method {
            match declaration.params.first()?.kind {
                FunctionParamKind::SelfRef => None,
                FunctionParamKind::SelfValue | FunctionParamKind::SelfValueMut => {
                    let verum_ast::FunctionBody::Block(body) = declaration.body.as_ref()? else { return None; };
                    let ExprKind::Match { expr, arms } = &body.expr.as_deref()?.kind else { return None; };
                    if !body.stmts.is_empty() || !matches!(&expr.kind, ExprKind::Path(path)
                        if matches!(path.segments.as_slice(), [verum_ast::PathSegment::SelfValue])) { return None; }
                    Some(arms.as_slice())
                }
                _ => return None,
            }
        } else { None };
        let Type::Function { ref params, .. } = *self.type_registry.lookup_call_target(call)? else { return None; };
        if params.len() + usize::from(method) != declaration.params.len()
            || !params.iter().all(|ty| matches!(ty, Type::Reference { mutable: false, .. }))
        { return None; }
        let selected = self.selected_callable_source(call, owner, declaration)?;
        let module = selected.source.module();
        if module.items.len() > MAX_SOURCE_CALL_STEPS { return None; }
        let item = if method {
            selected.inherent_method_item()?
        } else {
            let item = module.items.get(selected.item)?;
            if selected.member.is_some() || !matches!(item.kind, ItemKind::Function(_)) { return None; }
            item.clone()
        };
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut checker = self.prepare_callable_evidence(owner, module, &graph)?;
        if consumed_arms.is_none() {
            checker.source_type_registration.returned_loan_inputs = Some(
                crate::infer::reference_origin::ReturnedLoanInputs {
                    signature: declaration.return_type.as_ref()?.span,
                    names: Some(Set::new()), saw_return: false,
                },
            );
        }
        checker.check_item(&item).ok()?;
        if !checker.take_deferred_errors().is_empty() || !checker.diagnostic_sources().is_empty()
            || checker.diagnostics().iter().any(|error| error.is_error()) { return None; }
        let names = if let Some(arms) = consumed_arms {
            checker.consuming_match_return_inputs(arms)?
        } else {
            let proof = checker.source_type_registration.returned_loan_inputs?;
            if !proof.saw_return { return None; }
            proof.names?
        };
        declaration.params.iter().skip(usize::from(method)).map(|param| match &param.kind {
            FunctionParamKind::Regular { pattern, default_value: None, .. } => match &pattern.kind {
                PatternKind::Ident { name, by_ref: false, subpattern: None, .. } =>
                    Some(names.contains(&name.name)),
                _ => None,
            },
            _ => None,
        }).collect()
    }

    /// A match on an owned receiver can return an input as well as a moved
    /// payload. Only returning arms contribute input names. In a terminal call
    /// the callable and arguments must be leaves: evaluating a nested argument
    /// could return from this very function before the never-returning call.
    fn consuming_match_return_inputs(&self, arms: &[verum_ast::pattern::MatchArm]) -> Option<Set<Text>> {
        use verum_ast::VariantPatternData;
        let mut returned = Set::new();
        let mut remaining = MAX_SOURCE_CALL_STEPS.checked_sub(arms.len())?;
        for arm in arms {
            if arm.guard.is_some() || arm.with_clause.is_some() || !arm.attributes.is_empty() {
                return None;
            }
            let binding = |pattern: &verum_ast::Pattern| {
                matches!(
                    pattern.kind,
                    PatternKind::Ident {
                        by_ref: false,
                        subpattern: None,
                        ..
                    } | PatternKind::Wildcard
                )
            };
            match &arm.pattern.kind {
                PatternKind::Variant {
                    data: Some(VariantPatternData::Tuple(parts)),
                    ..
                } => {
                    remaining = remaining.checked_sub(parts.len())?;
                    if !parts.iter().all(binding) {
                        return None;
                    }
                }
                PatternKind::Variant { data: None, .. } => (),
                _ if binding(&arm.pattern) => (),
                _ => return None,
            }
            match &arm.body.kind {
                ExprKind::Path(path) => {
                    returned.insert(path.as_ident()?.name.clone());
                }
                ExprKind::Call { func, args, .. } => {
                    remaining = remaining.checked_sub(args.len())?;
                    let named = |value: &Expr| matches!(&value.kind,
                        ExprKind::Path(path) if path.as_ident().is_some());
                    let leaf_args = args.iter().all(|arg|
                        named(arg) || matches!(arg.kind, ExprKind::Literal(_)));
                    let ty = self.type_registry.lookup_expr(arm.body.span)?;
                    if !named(func) || !leaf_args || !self.is_never_type(ty) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        Some(returned)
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
        let Some(tail) = block.expr.as_deref() else { return false; };
        let (subject, arms) = match &tail.kind {
            ExprKind::Match { expr, arms } => (expr.as_ref(), arms.as_slice()),
            ExprKind::Call { .. } if block.stmts.is_empty() => (tail, &[][..]),
            _ => return false,
        };
        let ExprKind::Call { args, .. } = &subject.kind else { return false; };
        if args.len() != 2 { return false; }
        let Some(receiver) = args.iter().position(|argument| matches!(&argument.kind, ExprKind::Path(path)
            if matches!(path.segments.as_slice(), [verum_ast::PathSegment::SelfValue]))) else { return false; };
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let Some(checker) = self.checked_projection_owner(call, &graph, &mut remaining, false) else { return false; };
        let Some((slot, Some(replacement))) = checker.exchange_parameters(subject.span) else { return false; };
        slot == receiver && args.get(replacement).is_some_and(|value|
                crate::infer::returned_values::exchange_transfers_values(&checker, &block.stmts, value, arms))
    }

    pub(in crate::infer) fn checked_source_calls_are_synchronous(
        &mut self,
        expression: &Expr,
    ) -> bool {
        if self.source_type_registration.checking_callable_evidence
            && self.source_type_registration.nested_callable_calls.is_none() { return false; }
        let mut pending = List::new();
        if !self.synchronous_cleanup(ScopeCleanup::for_expression(self, expression), None, Some(&mut pending)) { return false; }
        let local = self.property_inferrer.infer_local_operations(expression);
        let mut calls = Calls {
            unproved_call: None,
            checker: self,
            bound: PropertyRequirement::AtMost(local),
            source: None,
            obligations: Some(&mut pending),
            specialization: None,
        };
        calls.visit_expr(expression);
        if calls.bound.may_be_async() || pending.is_empty() {
            return false;
        }
        if self.source_type_registration.checking_callable_evidence {
            return self.defer_nested_callable_calls(pending);
        }
        let selected_sites: List<_> = pending.iter().map(|call| (call.span, call.target.clone())).collect();
        if !self.prove_synchronous_calls(pending) { return false; }
        for (span, target) in selected_sites {
            self.type_registry.publish_synchronous_call(span, &target);
        }
        true
    }

    fn defer_nested_callable_calls(&mut self, calls: List<CallObligation>) -> bool {
        let Some(nested) = &mut self.source_type_registration.nested_callable_calls else { return false; };
        if calls.len() > MAX_SOURCE_CALL_STEPS.saturating_sub(nested.len()) { return false; }
        nested.extend(calls);
        true
    }

    /// Taking a named function as a value needs the same checked body as a
    /// closure calling it. A lexical function parameter has no source identity.
    pub(in crate::infer) fn check_named_callable_contract(
        &mut self,
        scheme: &crate::TypeScheme,
        span: Span,
        value: &mut crate::context::InstantiatedScheme,
        receiver: Option<&Type>,
    ) -> crate::Result<()> {
        if let Some(name) = scheme.unsafe_callable_name() {
            self.require_unsafe_callable(name, span)?;
        }
        self.check_callable_availability(scheme, span)?;
        if receiver.is_none() && !span.is_empty() && self.source_type_registration.direct_callee != Some(span)
        {
            if let Some(origin) = scheme.local_closure_site {
                // Preserve the owner's capture types for cleanup. A missing
                // or conflicting inventory never denotes an empty environment.
                let inputs = self.source_type_registration.callable_inputs.get(&origin).cloned().flatten();
                self.source_type_registration.observe_callable_inputs(span, inputs);
            } else if scheme.value_declaration.as_ref().is_some_and(|value| value.constructor.is_some())
                || scheme.callable_source.as_ref().is_some_and(|(_, declaration)| declaration.params.iter().all(
                    |p| matches!(p.kind, verum_ast::FunctionParamKind::Regular { .. })))
            {
                self.source_type_registration.observe_callable_inputs(span, Some(List::new()));
            }
        }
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
            || (self.source_type_registration.checking_callable_evidence
                && self.source_type_registration.nested_callable_calls.is_none())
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
            retired_slot: false,
            caller_records: List::new(),
            default_arguments: List::new(),
            supplied_arguments: params.len(),
            protocol_arguments: List::new(),
            parameters: params.clone(),
            environments: List::new(),
            result: Some(return_type.as_ref().clone()),
            receiver: receiver.cloned(),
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
        let calls = List::from_single(selected);
        let proven = if self.source_type_registration.checking_callable_evidence {
            self.defer_nested_callable_calls(calls)
        } else {
            self.prove_synchronous_calls(calls)
        };
        if proven {
            *property_requirement = PropertyRequirement::source_callable(false);
        }
        Ok(())
    }

    fn requires_cleanup_proof(&self, ty: &Type) -> bool {
        let owned = |ty: &Type| matches!(ty, Type::Function { property_requirement: PropertyRequirement::OwnedSynchronous, .. });
        owned(ty) || self.expand_type_alias(ty).as_ref().is_some_and(owned)
    }

    fn unproven_callback_result(span: Span) -> crate::TypeError {
        crate::TypeError::OtherWithCodeSpanned {
            code: "E400".into(),
            msg: "a result type alone cannot prove synchronous cleanup of callback captures".into(),
            span,
        }
    }

    /// Instantiating an independent result variable is a request, not evidence.
    /// A parameter using that variable has its own checked conversion at the call.
    pub(in crate::infer) fn check_explicit_callback_result(&self, signature: &Type, span: Span) -> crate::Result<()> {
        if let Type::Function { params, return_type, .. } = signature
            && let Type::Var(output) = return_type.as_ref()
            && self.requires_cleanup_proof(&self.unifier.try_apply(return_type, span)?)
            && !params.iter().any(|ty| ty.free_vars().contains(output))
        {
            return Err(Self::unproven_callback_result(span));
        }
        Ok(())
    }

    pub(in crate::infer) fn check_cleanup_conversion(&mut self, expr: &Expr, actual: &mut Type, expected: &Type) -> crate::Result<()> {
        if !matches!(actual, Type::Function { .. } | Type::Var(_) | Type::Unknown)
            || !self.requires_cleanup_proof(expected)
        {
            return Ok(());
        }
        // Check before contextual unification can give an unconstrained
        // producer the same contract as a value from a checked input.
        if matches!(actual, Type::Var(_) | Type::Unknown) {
            let resolved = self.unifier.try_apply(actual, expr.span)?;
            if matches!(resolved, Type::Var(_) | Type::Unknown) {
                return Err(Self::unproven_callback_result(expr.span));
            }
            return Ok(());
        }
        let Type::Function { property_requirement, properties, .. } = actual else { unreachable!() };
        if matches!(property_requirement, PropertyRequirement::OwnedSynchronous) { return Ok(()); }
        let synchronous = PropertyRequirement::source_callable(false).satisfied_by(property_requirement, properties.as_ref());
        if !synchronous || !matches!(expr.kind, ExprKind::Closure { .. } | ExprKind::Path(_))
            || !self.synchronous_environment(expr.span)
        {
            return Err(crate::TypeError::OtherWithCodeSpanned {
                code: "E400".into(),
                msg: "callback requires synchronous invocation and proven cleanup of every capture".into(),
                span: expr.span,
            });
        }
        *property_requirement = PropertyRequirement::OwnedSynchronous;
        Ok(())
    }

    fn synchronous_environment(&mut self, site: Span) -> bool {
        let Some(Some(inputs)) = self.source_type_registration.callable_inputs.get(&site).cloned() else {
            return false;
        };
        if inputs.len() > MAX_SOURCE_CALL_STEPS { return false; }
        let mut pending = List::new();
        for capture in inputs {
            if !self.return_value_has_trivial_cleanup(&capture) && !self.storage_cleanup(&capture, site, Some(&mut pending)) {
                return false;
            }
        }
        pending.is_empty() || if self.source_type_registration.checking_callable_evidence {
            self.defer_nested_callable_calls(pending)
        } else {
            self.prove_synchronous_calls(pending)
        }
    }

    fn prove_synchronous_calls(&self, mut pending: List<CallObligation>) -> bool {
        let graph = Shared::new(parking_lot::RwLock::new(
            self.module_registry.read().clone(),
        ));
        let mut prepared: Map<Text, PreparedCallableOwner> = Map::new();
        let mut visited: Map<_, (SourceFunction, List<(CallInstance, bool)>)> = Map::new();
        let mut checked_bodies: Map<_, (List<CallObligation>, List<Type>)> = Map::new();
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
            if has_implicit_call_boundary(&declaration) || declaration.body.is_none() {
                tracing::debug!(target: "verum_types::callable_contract", %owner, name = %declaration.name.name,
                    "selected declaration has no explicit synchronous body");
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
                let Some(prepared_owner) = PreparedCallableOwner::new(context, &owner, &selected.source)
                else { return false; };
                prepared.insert(owner.clone(), prepared_owner);
            }
            let prepared_owner = prepared.get_mut(&owner).expect("prepared callable owner");
            let Some(selected) = prepared_owner.selected_function(&selected, &mut remaining) else { return false; };
            let key = (owner.clone(), selected.identity());
            let specialization = (instance, retire_result);
            if visited.get(&key).is_some_and(|(_, instances)| instances.contains(&specialization)) {
                continue;
            }
            let checker = &mut prepared_owner.checker;
            let item = &selected.source.module().items[selected.item];
            // Checking the same syntax twice creates distinct inference
            // variables at its call spans. Keep the original selected targets
            // and apply each new concrete instance to those checked types.
            let method = match &item.kind {
                ItemKind::Impl(implementation) if matches!(implementation.kind, verum_ast::decl::ImplKind::Inherent(_))
                    => selected.member,
                kind if SourceFunction::protocol(kind).is_some() => selected.member,
                _ => None,
            };
            let checked_item = (owner.clone(), selected.item, method);
            if !checked_bodies.contains_key(&checked_item) {
                checker.source_type_registration.nested_callable_calls = Some(List::new());
                let checked = if let Some(source) = SourceFunction::protocol(&item.kind) {
                    let identity = checker.declared_type_key(&source.name.name);
                    let Some(protocol) = checker.protocol_checker.read().get_protocol_definition(&identity).cloned()
                        else { return false; };
                    if protocol.span != source.span { return false; }
                    checker.check_selected_protocol_default(&protocol, source.parameters, &declaration)
                } else if method.is_some() {
                    // The selected body already belongs to a prepared owner.
                    // Check it in place, without cloning a synthetic impl and
                    // re-entering the entire item inference pipeline.
                    let ItemKind::Impl(block) = &item.kind else { return false; };
                    checker.check_selected_impl_member(block, selected.declaration())
                        .map(|_| List::new())
                } else {
                    // Protocol conformance includes every member and associated type.
                    if let ItemKind::Impl(implementation) = &item.kind {
                        let Some(next) = remaining.checked_sub(implementation.items.len()) else { return false; };
                        remaining = next;
                    }
                    checker.check_item(item).map(|_| List::new())
                };
                let deferred = checker.take_deferred_errors();
                if checked.is_err() || !deferred.is_empty() || !checker.diagnostic_sources().is_empty()
                    || checker.diagnostics().iter().any(|diagnostic| diagnostic.is_error())
                {
                    tracing::debug!(target: "verum_types::callable_contract", %owner, name = %declaration.name.name,
                        error = ?checked.as_ref().err().or_else(|| deferred.first()).or_else(|| checker.diagnostic_sources().first()),
                        "selected declaration failed ordinary body checking");
                    return false;
                }
                checked_bodies.insert(checked_item.clone(), (
                    checker.source_type_registration.nested_callable_calls.take().expect("the selected body owns its nested call obligations"),
                    checked.expect("the ordinary check above succeeded"),
                ));
            }
            let (nested, default_parameters) = &checked_bodies[&checked_item];
            let mut caller_cleanup = List::new();
            if !checker.collect_callable_evidence(
                &declaration,
                &specialization.0,
                retire_result,
                nested,
                default_parameters,
                &mut pending,
                &mut caller_cleanup,
            ) {
                tracing::debug!(target: "verum_types::callable_contract", %owner, name = %declaration.name.name,
                    "selected source body retains an open callback contract");
                return false;
            }
            for (caller, ty, site) in caller_cleanup {
                let Some(scope) = prepared.get_mut(&caller) else { return false; };
                if !scope.checker.storage_cleanup(&ty, site, Some(&mut pending)) {
                    return false;
                }
            }
            visited
                .entry(key)
                .or_insert_with(|| (selected, List::new()))
                .1
                .push(specialization);
        }
        true
    }

    /// Destructuring an affine record can transfer its sole field into
    /// the return value. The selected body has no remaining owner
    /// to retire until the returned value's own consumer reaches its boundary.
    fn returns_entire_affine_field(&mut self, function: &FunctionDecl, instance: &CallInstance) -> bool {
        let [parameter] = function.params.as_slice() else { return false; };
        let Some(receiver) = &instance.receiver else { return false; };
        if !matches!(parameter.kind, verum_ast::FunctionParamKind::SelfValue | verum_ast::FunctionParamKind::SelfOwn)
            || !self.type_contains_affine(receiver)
            || !self.write_value_has_no_selected_drop(receiver, function.span) { return false; }
        let Some(verum_ast::FunctionBody::Block(block)) = &function.body else { return false; };
        let [statement] = block.stmts.as_slice() else { return false; };
        let verum_ast::StmtKind::Let { pattern, value: Some(value), .. } = &statement.kind else { return false; };
        if !statement.attributes.is_empty() || !matches!(&value.kind, ExprKind::Path(path)
            if matches!(path.segments.as_slice(), [verum_ast::PathSegment::SelfValue])) { return false; }
        let PatternKind::Record { fields, .. } = &pattern.kind else { return false; };
        let [field] = fields.as_slice() else { return false; };
        let name = match &field.pattern {
            None => &field.name.name,
            Some(pat) => match &pat.kind {
                PatternKind::Ident { name, by_ref: false, subpattern: None, .. } => &name.name,
                _ => return false,
            }
        };
        let Some(Expr { kind: ExprKind::Path(result), .. }) = block.expr.as_deref() else { return false; };
        let Some(Type::Record(members)) = self.expand_generic_to_record(receiver) else { return false; };
        result.as_ident().is_some_and(|binding| &binding.name == name)
            && members.len() == 1 && members.get(&field.name.name).is_some_and(|ty| {
                self.type_contains_affine(ty)
                    || self.conversion_nominal_head(receiver).and_then(|(name, _)|
                        self.source_type_registration.completed_declaration(&name))
                        .is_some_and(|decl| decl.resource_modifier == Some(verum_ast::ResourceModifier::Affine))
                        && instance.result.as_ref().is_some_and(|result| self.returned_input_type_matches(ty, result))
            })
    }

    /// Parameters stored directly in the fresh result of a record constructor.
    pub(super) fn returned_record_inputs(&self, function: &FunctionDecl, result: Option<&Type>) -> Option<Map<Text, Type>> {
        let value = Self::source_forwarding_expression(function)?;
        if function.params.len() > MAX_SOURCE_CALL_STEPS { return None; }
        let names = function.params.iter().filter_map(|param| match &param.kind {
            verum_ast::FunctionParamKind::Regular { pattern, .. }
                if let PatternKind::Ident { name, by_ref: false, subpattern: None, .. } = &pattern.kind => Some(&name.name),
            _ => None,
        });
        self.returned_record_bindings(value, result?, names)
    }

    fn returned_record_bindings<'a>(&self, value: &Expr, result: &Type,
        names: impl Iterator<Item = &'a Text>) -> Option<Map<Text, Type>> {
        let ExprKind::Record { fields, base: None, .. } = &value.kind else { return None; };
        if fields.len() > MAX_SOURCE_CALL_STEPS { return None; }
        let Type::Record(mut members) = self.expand_generic_to_record(result)? else { return None; };
        let parameters: Set<_> = names.collect();
        let mut stored = Map::new();
        for field in fields {
            if !field.attributes.is_empty() { return None; }
            let source = match &field.value {
                None => &field.name.name,
                Some(Expr { kind: ExprKind::Path(path), .. }) => &path.as_ident()?.name,
                _ => return None,
            };
            if !parameters.contains(&source)
                || stored.insert(source.clone(), members.swap_remove(&field.name.name)?).is_some()
            { return None; }
        }
        members.is_empty().then_some(stored)
    }

    pub(super) fn returned_input_type_matches(&self, input: &Type, result: &Type) -> bool {
        // Separate source references to the same nominal declaration carry
        // different spans. Type arguments must still be identical.
        input == result || self.conversion_nominal_head(input).zip(self.conversion_nominal_head(result))
            .is_some_and(|(left, right)| left == right)
    }

    /// Packing an affine input beside built-in scalar literals transfers its
    /// destruction to the output tuple. No later operand can discard a partial
    /// tuple by calling user code or failing to compute.
    pub(super) fn returned_tuple_owner<'a>(
        &self, value: &Expr, result: &'a Type,
    ) -> Option<(Text, &'a Type)> {
        let ExprKind::Tuple(items) = &value.kind else { return None };
        let Type::Tuple(types) = result else { return None };
        if items.len() != types.len() || items.len() > MAX_SOURCE_CALL_STEPS { return None; }
        let mut owner = None;
        for (item, ty) in items.iter().zip(types) {
            match &item.kind {
                ExprKind::Path(path) if owner.is_none() => {
                    owner = Some((path.as_ident()?.name.clone(), ty));
                }
                ExprKind::Literal(literal) if primitive_scalar_literal(&literal.kind, ty) => (),
                _ => return None,
            }
        }
        owner
    }

    pub(super) fn tuple_transfers_input(
        &self, owner: Option<&(Text, &Type)>, name: &Text, input: &Type,
    ) -> bool {
        owner.is_some_and(|(binding, target)| binding == name
            && self.returned_input_type_matches(input, target)
            && self.type_contains_affine(input))
    }

    /// Releasing the local copy cannot release a callable's last handle while
    /// its returned field still owns another. A record with a custom Drop can
    /// run that destructor independently before either copy releases its fields.
    pub(super) fn returned_copy_keeps_callables(&mut self, ty: &Type, target: &Type, site: Span) -> bool {
        if !self.returned_input_type_matches(ty, target) { return false; }
        // The returned record stores this whole parameter in exactly one field.
        // Moving an affine value transfers its destructor to the field owner.
        if self.type_contains_affine(ty) { return true; }
        let mut pending = List::from_single(ty.clone());
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        while let Some(component) = pending.pop() {
            let Some(next) = remaining.checked_sub(1) else { return false; };
            remaining = next;
            if self.return_value_has_trivial_cleanup(&component) { continue; }
            if !self.write_value_has_no_selected_drop(&component, site) { return false; }
            match component {
                Type::Function { .. } => (),
                Type::Tuple(parts) => pending.extend(parts),
                Type::Named { .. } | Type::Generic { .. } => {
                    let Some((name, _)) = self.conversion_nominal_head(&component) else { return false; };
                    if self.declared_runtime_storage_carrier(&name).is_some()
                        || !self.source_type_registration.completed_declaration(&name).is_some_and(|decl|
                            decl.resource_modifier.is_none() && matches!(decl.body, verum_ast::decl::TypeDeclBody::Record(_)))
                    { return false; }
                    let Some(Type::Record(parts)) = self.expand_generic_to_record(&component) else { return false; };
                    pending.extend(parts.into_values());
                }
                _ => return false,
            }
            if pending.len() > remaining { return false; }
        }
        true
    }

    /// A store of a built-in scalar literal through a distinct incoming borrow
    /// cannot divert control or release an owner before the tail is reached.
    fn parameter_after_scalar_stores<'a>(
        &self, body: &'a Expr, params: &[verum_ast::expr::ClosureParam], inputs: &[Type],
    ) -> Option<&'a Text> {
        use verum_ast::{BinOp, StmtKind, UnOp};
        let ExprKind::Block(block) = &body.kind else { return None; };
        if block.stmts.is_empty() || block.stmts.len().checked_mul(params.len())? > MAX_SOURCE_CALL_STEPS {
            return None;
        }
        let tail = super::callable_cleanup::plain_tail(block.expr.as_deref()?);
        let ExprKind::Path(returned) = &tail.kind else { return None; };
        let returned = &returned.as_ident()?.name;
        for statement in &block.stmts {
            if !statement.attributes.is_empty() { return None; }
            let StmtKind::Expr { expr, has_semi: true } = &statement.kind else { return None; };
            let ExprKind::Binary { op: BinOp::Assign, left, right } = &expr.kind else { return None; };
            let ExprKind::Unary { op: UnOp::Deref, expr: address } = &left.kind else { return None; };
            let ExprKind::Path(address) = &address.kind else { return None; };
            let address = &address.as_ident()?.name;
            if address == returned { return None; }
            let (_, input) = params.iter().zip(inputs).find(|(p, _)| matches!(&p.pattern.kind,
                PatternKind::Ident { name, by_ref: false, subpattern: None, .. } if &name.name == address))?;
            let inner = match self.unifier.apply(input) {
                Type::Reference { mutable: true, inner }
                | Type::CheckedReference { mutable: true, inner } => inner,
                _ => return None,
            };
            let ExprKind::Literal(literal) = &right.kind else { return None; };
            if !primitive_scalar_literal(&literal.kind, &inner) { return None; }
        }
        Some(returned)
    }

    /// Checked closure inputs belong to the invocation just like named
    /// parameters. An unknown capture environment or destructor can run when
    /// an unused input reaches this boundary.
    pub(in crate::infer) fn include_closure_parameter_cleanup(
        &mut self, params: &[verum_ast::expr::ClosureParam], inputs: &[Type], result: &Type,
        body: &Expr, bound: &mut PropertyRequirement,
    ) {
        if params.is_empty() || bound.may_be_async() { return; }
        if params.len() != inputs.len() || params.len() > MAX_SOURCE_CALL_STEPS {
            *bound = PropertyRequirement::Unrestricted;
            return;
        }
        fn binding(pattern: &Pattern) -> Option<&Text> {
            match &pattern.kind {
                PatternKind::Ident { name, by_ref: false, subpattern: None, .. } => Some(&name.name),
                _ => None,
            }
        }
        let tail = super::callable_cleanup::plain_tail(body);
        let transferred_after_stores = self.parameter_after_scalar_stores(body, params, inputs);
        let transferred_call = self.transferred_call_parameters(tail);
        let result = self.unifier.apply(result);
        let stored = self.returned_record_bindings(tail, &result, params.iter().filter_map(|p| binding(&p.pattern)));
        let tuple_owner = self.returned_tuple_owner(tail, &result);
        let (variant_returned, pushed_into_returned) = self.transferred_variant_and_push_inputs(body, tail);
        let mut calls = List::new();
        let mut selected_cleanup = false;
        for (parameter, input) in params.iter().zip(inputs) {
            let ty = self.unifier.apply(input);
            let site = parameter.pattern.span;
            // A canonical Copy witness excludes a destructor throughout the owned
            // layout. Borrowed components keep their ordinary lifetime obligations.
            if self.return_value_has_trivial_cleanup(&ty) || self.parameter_has_copy_bound(&ty)
                || self.storage_cleanup(&ty, site, None) { continue; }
            if let Some(binding) = binding(&parameter.pattern) {
                if matches!(&tail.kind, ExprKind::Path(path) if path.as_ident().is_some_and(|id| &id.name == binding))
                    && self.returned_input_type_matches(&ty, &result) { continue; }
                if transferred_call.as_ref().is_some_and(|names| names.contains(binding)) { continue; }
                if transferred_after_stores == Some(binding)
                    && self.returned_copy_keeps_callables(&ty, &result, site) { continue; }
                if self.tuple_transfers_input(tuple_owner.as_ref(), binding, &ty) { continue; }
                if let Some(field) = stored.as_ref().and_then(|fields| fields.get(binding))
                    && self.returned_copy_keeps_callables(&ty, field, site) { continue; }
                if let Some(target) = variant_returned.get(binding)
                    && self.returned_input_type_matches(&ty, target) { continue; }
                if let Some(push_call) = pushed_into_returned.get(binding) {
                    if let Some(call) = push_call {
                        calls.push(call.clone());
                        selected_cleanup = true;
                    }
                    continue;
                }
                if self.returned_cubical_refl_witness(tail, binding, &result) { continue; }
                if self.returned_record_field_projection(tail, binding, &ty, &result, site, &mut calls) {
                    if !calls.is_empty() {
                        selected_cleanup = true;
                    }
                    continue;
                }
                if self.parameter_transferred_to_call(body, tail, binding) { continue; }
                if self.type_contains_affine(&ty)
                    && let Some(call) = self.consuming_parameter_call(tail, binding)
                {
                    calls.push(call);
                    selected_cleanup = true;
                    continue;
                }
            }
            if !self.storage_cleanup(&ty, site, Some(&mut calls)) {
                *bound = PropertyRequirement::Unrestricted;
                return;
            }
            selected_cleanup = true;
        }
        if !selected_cleanup { return; }
        let proven = if calls.is_empty() {
            true
        } else if self.source_type_registration.checking_callable_evidence {
            self.defer_nested_callable_calls(calls)
        } else {
            self.prove_synchronous_calls(calls)
        };
        if proven {
            *bound = bound.join(&PropertyRequirement::source_callable(false));
        } else {
            *bound = PropertyRequirement::Unrestricted;
        }
    }

    /// Variant constructors (`ReduceResult.Continue(acc)`, `Maybe.Some(x)`) move
    /// each direct path argument into the returned value without running a
    /// destructor on it. Canonical `List.push(elem)` statements immediately
    /// preceding that return likewise transfer `elem` into the returned container.
    fn transferred_variant_and_push_inputs(
        &mut self,
        body: &Expr,
        tail: &Expr,
    ) -> (Map<Text, Type>, Map<Text, Option<CallObligation>>) {
        use super::write_places::unparen;
        let mut returned = Map::new();
        let mut pushed = Map::new();
        let result_expr = match &unparen(body).kind {
            ExprKind::Block(block) if let Some(expr) = block.expr.as_deref() => unparen(expr),
            _ => unparen(tail),
        };
        let args = match &result_expr.kind {
            ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. }
                if self.type_registry.constructed_value(result_expr.span).is_some() =>
            {
                Some(args.as_slice())
            }
            _ => None,
        };
        if let Some(args) = args
            && !args.is_empty()
            && args.len() <= MAX_SOURCE_CALL_STEPS
        {
            let expected_params = self
                .type_registry
                .lookup_call_target(result_expr.span)
                .cloned()
                .and_then(|signature| match self.normalize_type(&signature) {
                    Type::Function { params, .. } if params.len() == args.len() => Some(params),
                    _ => None,
                });
            let mut candidate = Map::new();
            let mut all_paths = true;
            for (idx, arg) in args.iter().enumerate() {
                if let ExprKind::Path(path) = &unparen(arg).kind
                    && let Some(id) = path.as_ident()
                    && !candidate.contains_key(&id.name)
                {
                    let expected = expected_params
                        .as_ref()
                        .and_then(|params| params.get(idx).cloned())
                        .or_else(|| self.type_registry.lookup_expr(unparen(arg).span).cloned());
                    if let Some(expected) = expected {
                        candidate.insert(id.name.clone(), self.unifier.apply(&expected));
                    } else {
                        all_paths = false;
                        break;
                    }
                } else {
                    all_paths = false;
                    break;
                }
            }
            if all_paths {
                returned = candidate;
            }
        }
        let returned_container = |name: &Text| {
            returned.contains_key(name)
                || matches!(&result_expr.kind, ExprKind::Path(path) if path.as_ident().is_some_and(|id| &id.name == name))
        };
        if let ExprKind::Block(block) = &unparen(body).kind
            && !block.stmts.is_empty()
            && block.stmts.len() <= MAX_SOURCE_CALL_STEPS
        {
            let mut candidate_pushes = Map::new();
            let mut all_valid = true;
            for stmt in &block.stmts {
                let verum_ast::StmtKind::Expr { expr, .. } = &stmt.kind else {
                    all_valid = false;
                    break;
                };
                let expr = unparen(expr);
                let ExprKind::MethodCall { receiver, method, args, .. } = &expr.kind else {
                    all_valid = false;
                    break;
                };
                let [elem] = args.as_slice() else {
                    all_valid = false;
                    break;
                };
                let (ExprKind::Path(recv_path), ExprKind::Path(elem_path)) =
                    (&unparen(receiver).kind, &unparen(elem).kind)
                else {
                    all_valid = false;
                    break;
                };
                let (Some(recv_id), Some(elem_id)) = (recv_path.as_ident(), elem_path.as_ident()) else {
                    all_valid = false;
                    break;
                };
                if method.as_str() != "push"
                    || !returned_container(&recv_id.name)
                    || recv_id.name == elem_id.name
                    || candidate_pushes.contains_key(&elem_id.name)
                {
                    all_valid = false;
                    break;
                }
                let is_canonical_list_push = self
                    .type_registry
                    .callable_declaration(expr.span)
                    .is_some_and(|(owner, decl)| {
                        owner.as_str() == "core.collections.list" && decl.name.as_str() == "push"
                    })
                    || self
                        .type_registry
                        .lookup_expr(unparen(receiver).span)
                        .is_some_and(|ty| {
                            self.conversion_nominal_head(ty).is_some_and(|(name, _)| {
                                name.as_str() == "List"
                                    || name.as_str() == "core.collections.list.List"
                            })
                        });
                if !is_canonical_list_push {
                    all_valid = false;
                    break;
                }
                let obligation = self.call_obligation(
                    expr.span,
                    Some(receiver.span),
                    &argument_sites(expr),
                    false,
                    None,
                );
                candidate_pushes.insert(elem_id.name.clone(), obligation);
            }
            if all_valid {
                pushed = candidate_pushes;
            }
        }
        (returned, pushed)
    }

    /// Cubical proof-witness terms (`refl(x)`, `transport(p, x)`, and logical
    /// `axiom` calls returning `HottPath`/`Path`) construct or transport proof
    /// terms without running a runtime destructor on `binding`.
    /// A closure body returning a direct field projection `param.field` moves
    /// that field out into the return value without dropping it; only the
    /// remaining fields of `param`'s record layout require cleanup (provided
    /// the record itself declares no `Drop` implementation).
    fn returned_record_field_projection(
        &mut self,
        tail: &Expr,
        binding: &Text,
        input_ty: &Type,
        result: &Type,
        site: Span,
        calls: &mut List<CallObligation>,
    ) -> bool {
        use super::write_places::unparen;
        let ExprKind::Field { expr: target, field } = &unparen(tail).kind else {
            return false;
        };
        let ExprKind::Path(path) = &unparen(target).kind else {
            return false;
        };
        if !path.as_ident().is_some_and(|id| &id.name == binding) {
            return false;
        }
        if !self.write_value_has_no_selected_drop(input_ty, site) {
            return false;
        }
        let field_name = &field.name;
        let instantiated: indexmap::IndexMap<Text, Type> = match input_ty {
            Type::Record(fields) => fields.clone(),
            Type::Named { path, args } => {
                let type_name = self.path_to_string(path);
                let struct_key = format!("__struct_fields_{type_name}");
                let Some(Type::Record(raw_fields)) = self
                    .ctx
                    .lookup_type(struct_key.as_str())
                    .or_else(|| self.ctx.lookup_type(type_name.as_str()))
                    .cloned()
                else {
                    return false;
                };
                let Ok((fields, _)) = self.instantiate_nominal_record_fields(
                    type_name.as_str(),
                    &raw_fields,
                    Some(args.as_slice()),
                    site,
                ) else {
                    return false;
                };
                fields
            }
            _ => return false,
        };
        let Some(moved_field_ty) = instantiated.get(field_name) else {
            return false;
        };
        let moved_field_ty = self.unifier.apply(moved_field_ty);
        if !self.returned_input_type_matches(&moved_field_ty, result) {
            return false;
        }
        for (other_name, other_ty) in &instantiated {
            if other_name == field_name {
                continue;
            }
            let other_ty = self.unifier.apply(other_ty);
            if self.return_value_has_trivial_cleanup(&other_ty)
                || self.parameter_has_copy_bound(&other_ty)
                || self.storage_cleanup(&other_ty, site, Some(calls))
            {
                continue;
            }
            return false;
        }
        true
    }

    pub(super) fn returned_cubical_refl_witness(&self, mut expr: &Expr, binding: &Text, result: &Type) -> bool {
        use super::write_places::unparen;
        let top = unparen(expr);
        // 1. `@builtin_transport(p, x)` or a 2-arg synchronous wrapper whose body is
        //    `@builtin_transport(p, x)` moves `x` along path `p` without dropping it.
        match &top.kind {
            ExprKind::MetaFunction { name, args, .. }
                if name.as_str() == "builtin_transport" && args.len() == 2 =>
            {
                if let ExprKind::Path(path) = &unparen(&args[1]).kind
                    && path.as_ident().is_some_and(|id| &id.name == binding)
                {
                    return true;
                }
            }
            ExprKind::Call { args, .. } if args.len() == 2 => {
                if let ExprKind::Path(path) = &unparen(&args[1]).kind
                    && path.as_ident().is_some_and(|id| &id.name == binding)
                {
                    let is_transport = self
                        .type_registry
                        .callable_declaration(top.span)
                        .and_then(|(_, decl)| decl.body.as_ref())
                        .is_some_and(|body| {
                            let inner = match body {
                                verum_ast::FunctionBody::Expr(e) => Some(unparen(e)),
                                verum_ast::FunctionBody::Block(b) if b.stmts.is_empty() => {
                                    b.expr.as_deref().map(unparen)
                                }
                                _ => None,
                            };
                            matches!(
                                inner.map(|e| &e.kind),
                                Some(ExprKind::MetaFunction { name, args, .. })
                                    if name.as_str() == "builtin_transport" && args.len() == 2
                            )
                        });
                    if is_transport {
                        return true;
                    }
                }
            }
            _ => {}
        }
        let is_path_result = matches!(result, Type::PathType { .. } | Type::Eq { .. })
            || self.conversion_nominal_head(result).is_some_and(|(name, _)| {
                matches!(name.as_str(), "Path" | "HottPath")
                    || name.ends_with(".Path")
                    || name.ends_with(".HottPath")
            });
        if !is_path_result {
            return false;
        }
        // 2. Cubical path built-ins (`@builtin_sym`, `@builtin_trans`, `@builtin_ap`,
        //    `@builtin_apd`) and direct wrappers (`cong`, `concat`) construct a `Path` /
        //    `HottPath` witness without dropping their endpoint witness parameters.
        if matches!(
            &top.kind,
            ExprKind::MetaFunction { name, .. }
                if matches!(
                    name.as_str(),
                    "builtin_sym" | "builtin_trans" | "builtin_ap" | "builtin_apd"
                )
        ) {
            return true;
        }
        if let ExprKind::Call { args, .. } = &top.kind
            && self.type_registry.callable_declaration(top.span)
                .and_then(|(_, decl)| decl.body.as_ref())
                .is_some_and(|body| {
                    let inner = match body {
                        verum_ast::FunctionBody::Expr(e) => Some(unparen(e)),
                        verum_ast::FunctionBody::Block(b) if b.stmts.is_empty() => {
                            b.expr.as_deref().map(unparen)
                        }
                        _ => None,
                    };
                    matches!(
                        inner.map(|e| &e.kind),
                        Some(ExprKind::MetaFunction { name, .. })
                            if matches!(
                                name.as_str(),
                                "builtin_sym" | "builtin_trans" | "builtin_ap" | "builtin_apd"
                            )
                    )
                })
            && args.iter().any(|arg| {
                matches!(&unparen(arg).kind, ExprKind::Path(path)
                    if path.as_ident().is_some_and(|id| &id.name == binding))
            })
        {
            return true;
        }
        // 3. A logical `ItemKind::Axiom` returning `Path`/`HottPath` has no runtime
        //    body and runs no destructor on its direct path arguments.
        if let ExprKind::Call { args, .. } = &top.kind
            && self.type_registry.is_logical_axiom_call(top.span)
            && args.iter().any(|arg| {
                matches!(&unparen(arg).kind, ExprKind::Path(path)
                    if path.as_ident().is_some_and(|id| &id.name == binding))
            })
        {
            return true;
        }
        let mut saw_refl = false;
        for _ in 0..4 {
            expr = unparen(expr);
            match &expr.kind {
                ExprKind::Path(path) if saw_refl => {
                    return path.as_ident().is_some_and(|id| &id.name == binding);
                }
                ExprKind::MetaFunction { name, args, .. }
                    if name.as_str() == "builtin_refl" && args.len() == 1 =>
                {
                    saw_refl = true;
                    expr = &args[0];
                }
                ExprKind::Call { func, args, .. } if args.len() == 1 => {
                    let is_builtin_refl = self
                        .type_registry
                        .callable_declaration(expr.span)
                        .and_then(|(_, decl)| decl.body.as_ref())
                        .is_some_and(|body| {
                            let inner = match body {
                                verum_ast::FunctionBody::Expr(e) => Some(unparen(e)),
                                verum_ast::FunctionBody::Block(b) if b.stmts.is_empty() => {
                                    b.expr.as_deref().map(unparen)
                                }
                                _ => None,
                            };
                            matches!(
                                inner.map(|e| &e.kind),
                                Some(ExprKind::MetaFunction { name, args, .. })
                                    if name.as_str() == "builtin_refl" && args.len() == 1
                            )
                        })
                        || (matches!(&unparen(func).kind, ExprKind::Path(path) if path.segments.last().is_some_and(|seg| matches!(seg, verum_ast::PathSegment::Name(id) if id.as_str() == "refl")))
                            && self
                                .type_registry
                                .lookup_call_target(expr.span)
                                .is_some_and(|ty| match ty {
                                    Type::Function {
                                        params,
                                        return_type,
                                        properties,
                                        property_requirement,
                                        ..
                                    } if params.len() == 1 => {
                                        let is_sync = properties.as_ref().map_or(
                                            !property_requirement.may_be_async(),
                                            |known| !known.is_async(),
                                        );
                                        let ret = self.unifier.apply(return_type);
                                        let is_path = matches!(ret, Type::PathType { .. } | Type::Eq { .. })
                                            || self.conversion_nominal_head(&ret).is_some_and(
                                                |(name, _)| {
                                                    matches!(name.as_str(), "Path" | "HottPath")
                                                        || name.ends_with(".Path")
                                                        || name.ends_with(".HottPath")
                                                },
                                            );
                                        is_sync && is_path
                                    }
                                    _ => false,
                                }));
                    if !is_builtin_refl {
                        return false;
                    }
                    saw_refl = true;
                    expr = &args[0];
                }
                _ => return false,
            }
        }
        false
    }

    /// True when a statement-free returned expression (`Closure { move_: true }`
    /// or `Record { field: move |...| ... }`) moves parameter `binding` into the
    /// returned closure, so the enclosing function does not drop `binding` itself.
    pub(super) fn moved_into_returned_closure(tail: &Expr, binding: &Text) -> bool {
        use super::write_places::unparen;
        let mut closures = List::new();
        let mut work = List::from_single(unparen(tail));
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        while let Some(expr) = work.pop() {
            let Some(next) = remaining.checked_sub(1) else {
                return false;
            };
            remaining = next;
            match &unparen(expr).kind {
                ExprKind::Record { fields, base: None, .. }
                    if fields.len().saturating_add(work.len()) <= remaining =>
                {
                    work.extend(fields.iter().filter_map(|f| f.value.as_ref()));
                }
                ExprKind::Tuple(items) if items.len().saturating_add(work.len()) <= remaining => {
                    work.extend(items.iter());
                }
                ExprKind::Closure { move_: true, params, body, .. } => {
                    let shadowed = params.iter().any(|p| {
                        matches!(&p.pattern.kind, PatternKind::Ident { name, .. } if &name.name == binding)
                    });
                    if !shadowed {
                        closures.push(body.as_ref());
                    }
                }
                _ => {}
            }
        }
        struct FindIdent<'a> {
            target: &'a Text,
            found: bool,
        }
        impl Visitor for FindIdent<'_> {
            fn visit_expr(&mut self, expr: &Expr) {
                if self.found {
                    return;
                }
                if let ExprKind::Path(path) = &expr.kind
                    && path.as_ident().is_some_and(|id| &id.name == self.target)
                {
                    self.found = true;
                    return;
                }
                walk_expr(self, expr);
            }
        }
        let mut finder = FindIdent { target: binding, found: false };
        for body in closures {
            finder.visit_expr(body);
            if finder.found {
                return true;
            }
        }
        false
    }

    /// True when a statement-free closure body transfers `binding` by value into
    /// a call expression whose own property contract was already joined into `bound`
    /// (for example `move |a: A| -> C { (e2.forward)((e1.forward)(a)) }` or
    /// `move |q: Q| q_all(f(g(q)), q)`). Rejects unused parameters, reference
    /// borrows (`&a`), and statement bodies where the closure could retire `binding`.
    fn parameter_transferred_to_call(&self, body: &Expr, tail: &Expr, binding: &Text) -> bool {
        use super::write_places::unparen;
        let has_stmts = matches!(
            &unparen(body).kind,
            ExprKind::Block(block) if !block.stmts.is_empty()
        );
        if has_stmts {
            return false;
        }
        let mut work = List::from_single((unparen(tail), false));
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        while let Some((expr, in_value_arg)) = work.pop() {
            let Some(next) = remaining.checked_sub(1) else {
                return false;
            };
            remaining = next;
            let expr = unparen(expr);
            match &expr.kind {
                ExprKind::Path(path) if in_value_arg => {
                    if path.as_ident().is_some_and(|id| &id.name == binding) {
                        return true;
                    }
                }
                ExprKind::Call { args, .. } => {
                    let target = self
                        .type_registry
                        .lookup_call_target(expr.span)
                        .map(|ty| self.unifier.apply(ty));
                    let params = match target {
                        Some(Type::Function { params, .. }) if params.len() == args.len() => Some(params),
                        _ => None,
                    };
                    if args.len().saturating_add(work.len()) > remaining {
                        return false;
                    }
                    for (idx, arg) in args.iter().enumerate() {
                        let by_value = params
                            .as_ref()
                            .and_then(|ps| ps.get(idx))
                            .is_some_and(|p| p.reference_parts().is_none());
                        if by_value {
                            work.push((arg, true));
                        }
                    }
                }
                ExprKind::MetaFunction { name, args, .. }
                    if matches!(
                        name.as_str(),
                        "builtin_refl" | "builtin_sym" | "builtin_trans" | "builtin_ap" | "builtin_apd" | "builtin_transport"
                    ) =>
                {
                    if args.len().saturating_add(work.len()) > remaining {
                        return false;
                    }
                    for arg in args {
                        work.push((arg, true));
                    }
                }
                ExprKind::Record { fields, base: None, .. } if in_value_arg => {
                    if fields.len().saturating_add(work.len()) > remaining {
                        return false;
                    }
                    for field in fields {
                        if let Some(value) = &field.value {
                            work.push((value, true));
                        } else if &field.name.name == binding {
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// The call takes each field by value. A projection cannot divert control
    /// while a later parameter is still waiting to be transferred.
    fn transferred_call_parameters(&mut self, value: &Expr) -> Option<Set<Text>> {
        use super::write_places::unparen;
        let ExprKind::Call { func, args, .. } = &value.kind else { return None; };
        let operation = unparen(func);
        let base = match &operation.kind {
            ExprKind::Path(_) => operation,
            ExprKind::Unary { op: UnOp::Deref, expr } => {
                let target = unparen(expr);
                let ty = self.type_registry.lookup_expr(target.span)?;
                if !matches!(self.place_reference_head(ty, target.span).ok()?,
                    Type::Reference { mutable: false, .. } | Type::CheckedReference { mutable: false, .. })
                    || self.deref_adjustments.contains_key(&operation.span)
                { return None; }
                target
            }
            _ => return None,
        };
        if !matches!(&base.kind, ExprKind::Path(path) if path.as_ident().is_some())
            || args.is_empty() || args.len() > MAX_SOURCE_CALL_STEPS
        { return None; }
        let signature = self.type_registry.lookup_call_target(value.span)
            .or_else(|| self.type_registry.lookup_expr(operation.span))?.clone();
        let Type::Function { params, .. } = self.normalize_type(&signature) else { return None; };
        if params.len() != args.len() { return None; }
        let mut owners = Set::new();
        for (arg, expected) in args.iter().zip(params) {
            let arg = unparen(arg);
            let ExprKind::MethodCall { receiver, args, type_args, .. } = &arg.kind else { return None; };
            if !args.is_empty() || !type_args.is_empty() || self.deref_adjustments.contains_key(&arg.span)
                || self.deref_adjustments.contains_key(&receiver.span)
            { return None; }
            let ExprKind::Path(path) = &receiver.kind else { return None; };
            let name = &path.as_ident()?.name;
            let call = self.consuming_parameter_call(arg, name)?;
            if !self.returned_input_type_matches(call.instance.result.as_ref()?, &expected)
                || !owners.insert(name.clone()) || !has_explicit_source_semantics(&call.target.1)
                || !self.returns_entire_affine_field(&call.target.1, &call.instance)
            { return None; }
        }
        Some(owners)
    }

    fn consuming_parameter_call(&self, tail: &Expr, binding: &Text) -> Option<CallObligation> {
        use verum_ast::FunctionParamKind::{SelfOwn, SelfOwnMut, SelfValue, SelfValueMut};
        let ExprKind::MethodCall { receiver, .. } = &tail.kind else { return None; };
        let ExprKind::Path(path) = &receiver.kind else { return None; };
        if &path.as_ident()?.name != binding { return None; }
        let (_, declaration) = self.type_registry.callable_declaration(tail.span)?;
        if !matches!(declaration.params.first()?.kind, SelfValue | SelfValueMut | SelfOwn | SelfOwnMut) {
            return None;
        }
        self.call_obligation(tail.span, Some(receiver.span), &argument_sites(tail), false, None)
    }

    /// A freshly returned unique allocation can be retired using the input's
    /// actual capture inventory only when the checked body initializes the very
    /// slot whose address it returns. No such fact escapes to a recovered pointer.
    fn returns_initialized_callable_slot(
        &self, function: &FunctionDecl, payload: &Type, result: &Type,
    ) -> Option<()> {
        use verum_ast::{FunctionBody, FunctionParamKind, StmtKind};
        use verum_vbc::intrinsics::registry::{CodegenStrategy, InlineSequenceId};
        let (owner, [element]) = self.conversion_nominal_head(result)? else { return None; };
        if self.declared_runtime_storage_carrier(&owner)? != verum_common::well_known_types::WellKnownType::Heap
            || !self.type_contains_affine(result)
            || !self.returned_input_type_matches(payload, element)
        { return None; }
        let [input] = function.params.as_slice() else { return None; };
        let FunctionParamKind::Regular { pattern, default_value: None, .. } = &input.kind else { return None; };
        let PatternKind::Ident { name, mutable: false, by_ref: false, subpattern: None, .. } = &pattern.kind
            else { return None; };
        let FunctionBody::Block(body) = function.body.as_ref()? else { return None; };
        let (last, setup) = body.stmts.split_last()?;
        // Keep the slot local and immutable until its address is returned.
        // A global or a second lookup could name another allocation.
        let binding = |pattern: &Pattern| matches!(&pattern.kind,
            PatternKind::Ident { name: local, mutable: false, by_ref: false, subpattern: None }
                if local.name != name.name);
        if !last.attributes.is_empty() || setup.len() > MAX_SOURCE_CALL_STEPS
            || !setup.iter().all(|stmt| {
                let StmtKind::Let { pattern, value: Some(_), .. } = &stmt.kind else { return false; };
                stmt.attributes.is_empty() && (binding(pattern)
                    || matches!(&pattern.kind, PatternKind::Tuple(parts)
                        if parts.len() <= MAX_SOURCE_CALL_STEPS && parts.iter().all(binding)))
            })
            || !no_alternative_return(setup, Some(&name.name))
        { return None; }
        let StmtKind::Let { pattern, .. } = &setup.last()?.kind else { return None; };
        let PatternKind::Ident { name: local, .. } = &pattern.kind else { return None; };
        let StmtKind::Expr { expr, .. } = &last.kind else { return None; };
        let ExprKind::Unsafe(block) = &expr.kind else { return None; };
        let ([init], None) = (block.stmts.as_slice(), block.expr.as_ref()) else { return None; };
        let StmtKind::Expr { expr, .. } = &init.kind else { return None; };
        let ExprKind::MetaFunction { name: op, args, parenthesized: true } = &expr.kind else { return None; };
        let [_, slot, incoming] = args.as_slice() else { return None; };
        let operation = intrinsic_operation_name(op.as_str(), args)?;
        if !init.attributes.is_empty() || forwarded_parameter_index(function, incoming)? != 0
            || !matches!(lookup_intrinsic(&operation)?.intrinsic.strategy,
                CodegenStrategy::InlineSequence(InlineSequenceId::HeapSlotInit))
        { return None; }
        let ExprKind::Path(address) = &slot.kind else { return None; };
        let address = &address.as_ident()?.name;
        if *address != local.name { return None; }
        let ExprKind::Record { fields, base: None, .. } = &body.expr.as_ref()?.kind else { return None; };
        let Type::Record(mut layout) = self.expand_generic_to_record(result)? else { return None; };
        if fields.len() != layout.len() || fields.len() > MAX_SOURCE_CALL_STEPS { return None; }
        let mut stored = false;
        for field in fields {
            if !field.attributes.is_empty() { return None; }
            let source = match &field.value {
                Some(Expr { kind: ExprKind::Path(path), .. }) => &path.as_ident()?.name,
                None => &field.name.name,
                _ => return None,
            };
            match layout.swap_remove(&field.name.name)? {
                Type::UnsafeReference { mutable: true, inner }
                    if !stored && source == address && self.returned_input_type_matches(payload, &inner) => stored = true,
                ty if self.forwarding_scalar(&ty) && source != address => (),
                _ => return None,
            }
        }
        stored.then_some(())
    }

    fn collect_callable_evidence(
        &mut self,
        function: &FunctionDecl,
        instance: &CallInstance,
        retire_result: bool,
        nested: &[CallObligation],
        default_parameters: &[Type],
        pending: &mut List<CallObligation>,
        caller_cleanup: &mut List<(Text, Type, Span)>,
    ) -> bool {
        let Some(body) = &function.body else {
            return false;
        };
        if !retire_result && self.returns_entire_affine_field(function, instance) { return true; }
        let result = instance.result.as_ref();
        let stored = self.returned_record_inputs(function, result);
        let tuple_owner = Self::source_forwarding_expression(function)
            .and_then(|value| self.returned_tuple_owner(value, result?));
        let transferred = Self::source_forwarding_expression(function)
            .and_then(|value| forwarded_parameter_index(function, value));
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
                .chain(&instance.default_arguments)
                .chain(instance.protocol_arguments.iter().map(|(_, referent)| referent))
                .chain(instance.environments.iter().flat_map(|(_, captures)| captures.iter()))
                .flat_map(Type::free_vars)
                .map(|variable| (variable, Text::from("caller"), false, None)),
        );
        if default_parameters.len() != instance.default_arguments.len()
            || default_parameters.iter().zip(&instance.default_arguments)
                .any(|(formal, actual)| matcher.unify(formal, actual, function.span).is_err())
        {
            return false;
        }
        let stored_input = self.transferred_raw_store_input(function);
        let slot_init_input = self.transferred_slot_init_input(function);
        let variant_return_input = result.and_then(|ty| self.transferred_returned_variant_input(function, ty));
        let mut actuals = instance.parameters.iter().enumerate();
        let self_name = Text::from("self");
        let mut retired = List::new();
        let mut protocol_referents = Map::new();
        let mut slot_environment = false;
        for (position, parameter) in function.params.iter().enumerate() {
            use verum_ast::FunctionParamKind::*;
            let (name, actual, index) = match &parameter.kind {
                Regular { pattern, .. } => {
                    let PatternKind::Ident { name, .. } = &pattern.kind else {
                        return false;
                    };
                    let Some((index, actual)) = actuals.next() else {
                        return false;
                    };
                    if !instance.protocol_arguments.is_empty() {
                        let referent = instance.protocol_arguments.iter().find(|(slot, _)| *slot == index)
                            .map(|(_, referent)| referent);
                        if pattern.span.is_empty() || protocol_referents.insert(pattern.span, referent).is_some() {
                            return false;
                        }
                    }
                    (&name.name, actual, Some(index))
                }
                _ if receiver.is_some() => (&self_name, receiver.expect("matched receiver"), None),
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
            let formal = matcher.apply(&formal);
            if instance.retired_slot {
                // Only the owner evaluated for this call is covered by the
                // other obligation. A different inferred input stays open.
                if position != 0 || function.params.len() != 1
                    || !self.returned_input_type_matches(&formal, actual)
                { return false; }
                continue;
            }
            if Some(position) == transferred && result.is_some_and(|ty| self.returned_input_type_matches(&formal, ty)) {
                continue;
            }
            if Some(position) == stored_input && self.type_contains_affine(&formal) { continue; }
            if Some(position) == slot_init_input { continue; }
            if Some(position) == variant_return_input { continue; }
            if index.is_some() && self.tuple_transfers_input(tuple_owner.as_ref(), name, &formal) { continue; }
            if index.is_some() && !self.return_value_has_trivial_cleanup(&formal)
                && let Some(target) = stored.as_ref().and_then(|fields| fields.get(name))
                && self.returned_copy_keeps_callables(&formal, target, parameter.span)
            {
                continue;
            } else if matches!(formal, Type::Function { .. })
                && self.write_value_has_no_selected_drop(&formal, parameter.span)
                && let Some(index) = index
                && let Some((_, captures)) = instance.environments.iter().find(|(position, _)| *position == index)
            {
                // Checking the concrete captures below covers both the input
                // and the returned slot only for this exact constructor call.
                slot_environment = retire_result && result.is_some_and(|ty|
                    self.returns_initialized_callable_slot(function, &formal, ty).is_some());
                retired.extend(captures.iter().map(|ty| (ty.clone(), parameter.span)));
            } else if let Some(index) = index
                && let Some((_, caller)) = instance.caller_records.iter().find(|(input, _)| *input == index)
                && self.returned_input_type_matches(&formal, actual)
                && let Some((name, [])) = self.conversion_nominal_head(&formal)
                && !self.source_type_registration.is_completed(&name)
            {
                // The generic body has no lexical access to the concrete
                // declaration. Its caller owns both the fields and Drop.
                caller_cleanup.push((caller.clone(), formal, parameter.span));
            } else {
                retired.push((formal, parameter.span));
            }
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
            if retire_result && !slot_environment {
                retired.push((matcher.apply(&formal), function.span));
            }
        } else if retire_result {
            return false;
        }
        if !self.synchronous_cleanup(
            ScopeCleanup::for_body(self, body),
            Some(&matcher),
            Some(pending),
        ) {
            return false;
        }
        for (ty, site) in retired {
            if !self.return_value_has_trivial_cleanup(&ty) && !self.storage_cleanup(&ty, site, Some(pending)) {
                tracing::debug!(target: "verum_types::callable_contract", owner = %self.current_module_path,
                    name = %function.name.name, ?site, %ty, "parameter or discarded result has unresolved cleanup");
                return false;
            }
        }
        if nested.len() > MAX_SOURCE_CALL_STEPS.saturating_sub(pending.len()) { return false; }
        let first = pending.len();
        pending.extend(nested.iter().cloned());
        let local = self.property_inferrer.infer_function_body(body);
        let mut members = List::new();
        // A selected call evaluates only its omitted trailing defaults. The
        // caller separately checks all supplied argument expressions.
        let omitted = function.params.iter().filter_map(|parameter| match &parameter.kind {
            verum_ast::FunctionParamKind::Regular { default_value, .. } => Some(default_value.as_ref()),
            _ => None,
        }).skip(instance.supplied_arguments);
        let mut bound = PropertyRequirement::AtMost(local);
        for value in omitted.clone() {
            let Some(value) = value else { return false; };
            if !self.synchronous_cleanup(ScopeCleanup::for_expression(self, value), Some(&matcher), Some(pending)) {
                return false;
            }
            bound = bound.join(&PropertyRequirement::AtMost(self.property_inferrer.infer_local_operations(value)));
        }
        let mut calls = Calls {
            unproved_call: None,
            checker: self,
            bound,
            source: None,
            obligations: Some(pending),
            specialization: Some((&matcher, &mut members)),
        };
        for value in omitted.flatten() { calls.visit_expr(value); }
        match body {
            verum_ast::FunctionBody::Block(block) => calls.visit_block(block),
            verum_ast::FunctionBody::Expr(expression) => calls.visit_expr(expression),
        }
        if calls.bound.may_be_async() {
            return false;
        }
        for call in pending.iter_mut().skip(first) {
            call.instance.specialize(&matcher);
            if call.target.0 == self.current_module_path { continue; }
            let instance = &mut call.instance;
            for (index, ty) in instance.parameters.iter().take(instance.supplied_arguments).enumerate() {
                let Some((name, [])) = self.conversion_nominal_head(ty) else { continue; };
                if let Some(declaration) = self.source_type_registration.completed_declaration(&name)
                    && declaration.generics.is_empty()
                    && matches!(declaration.body, verum_ast::TypeDeclBody::Record(_))
                    && name == Self::source_type_declaration_key(&self.current_module_path, &declaration.name.name)
                {
                    instance.caller_records.push((index, self.current_module_path.clone()));
                }
            }
        }
        if members.len() > MAX_SOURCE_CALL_STEPS.saturating_sub(pending.len()) { return false; }
        for (span, inputs) in members {
            let Some(selected) = self.concrete_bound_member(span, &inputs, &matcher, &protocol_referents) else {
                tracing::debug!(target: "verum_types::callable_contract", owner = %self.current_module_path,
                    ?span, "bounded method lacks an applicable concrete source implementation");
                return false;
            };
            pending.push(selected);
        }
        true
    }

    fn concrete_bound_member(
        &mut self,
        span: Span,
        arguments: &[ArgumentSite],
        matcher: &crate::unify::Unifier,
        protocol_referents: &Map<Span, Option<&Type>>,
    ) -> Option<CallObligation> {
        let selected = self.type_registry.bound_member(span)?;
        let specialize = |ty: &Type| matcher.apply(&self.unifier.apply(ty));
        let declared = specialize(&selected.receiver);
        let receiver = if self.is_protocol_receiver(&declared) {
            specialize(protocol_referents.get(&selected.parameter?).copied().flatten()?)
        } else {
            declared
        };
        if self.is_protocol_receiver(&receiver) { return None; }
        let application = crate::protocol::ProtocolBound::positive(
            Self::text_to_path(&selected.protocol),
            selected.arguments.iter().map(specialize).collect(),
        );
        let name = selected.name.clone();
        let kind = selected.kind;
        let Type::Function { params, return_type, .. } = specialize(self.type_registry.lookup_call_target(span)?)
            else { return None; };
        let instance = CallInstance {
            retired_slot: false,
            caller_records: List::new(),
            default_arguments: List::new(),
            supplied_arguments: arguments.len(),
            protocol_arguments: self.borrowed_protocol_arguments(arguments, &params),
            parameters: params,
            result: Some(*return_type),
            receiver: None,
            environments: arguments.iter().enumerate().filter_map(|(index, site)| {
                let captures = self.source_type_registration.callable_inputs.get(&site.span)?.as_ref()?;
                Some((index, captures.iter().map(specialize).collect()))
            }).collect(),
        };
        self.protocol_source_call(&application, &name, &receiver, Some(kind), span, instance)
    }

    fn is_protocol_receiver(&self, ty: &Type) -> bool {
        match ty {
            Type::DynProtocol { .. } | Type::Exists { .. } => true,
            Type::Named { path, .. } => self.protocol_checker.read().lookup_protocol(path).is_some(),
            Type::Generic { name, .. } => self.protocol_checker.read().get_protocol_definition(name).is_some(),
            _ => false,
        }
    }

    fn borrowed_protocol_arguments(&self, arguments: &[ArgumentSite], parameters: &[Type]) -> List<(usize, Type)> {
        arguments.iter().zip(parameters).enumerate().filter_map(|(index, (argument, formal))| {
            let Type::Reference { mutable, inner } = formal else { return None; };
            let (operand, exclusive) = argument.borrowed?;
            if (*mutable && !exclusive) || !self.is_protocol_receiver(inner) { return None; }
            let actual = self.unifier.apply(self.type_registry.lookup_expr(operand)?);
            (!self.is_protocol_receiver(&actual)).then_some((index, actual))
        }).collect()
    }

    /// Specialize a chain of ordinary `fn(&T) -> T` forwarders. The generic
    /// body identifies the protocol; only the selected implementation can
    /// distinguish a copy of an existing loan from a fresh borrow of the slot.
    pub(in crate::infer) fn forwarded_shared_result(
        &self, call: Span, parameters: &[Type], output: &Type,
    ) -> Option<Shared<crate::context::ReturnedValue>> {
        use crate::context::ReturnedValueNode;
        use crate::core_metadata::ReceiverKind;
        let [input] = parameters else { return None };
        let Type::Reference { mutable: false, inner } = self.unifier.apply(input) else { return None };
        if self.source_type_registration.checking_callable_evidence
            || !self.protocol_dispatch_type_is_known(&inner)
            || !self.types_equivalent(&inner, &self.unifier.apply(output))
        { return None }
        let (mut owner, mut declaration) = self.type_registry.callable_declaration(call)?.clone();
        if declaration.generics.is_empty() { return None }
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut visited = Set::new();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        loop {
            if !visited.insert((owner.clone(), declaration.span))
                || !has_explicit_source_semantics(&declaration) || declaration.params.len() != 1
            { return None }
            let expression = Self::source_forwarding_expression(&declaration)?;
            let operand = match &expression.kind {
                ExprKind::MethodCall { receiver, args, .. } if args.is_empty() => receiver,
                ExprKind::Call { args, .. } if args.len() == 1 => &args[0],
                _ => return None,
            };
            if forwarded_parameter_index(&declaration, operand)? != 0 { return None }
            let source = self.callable_source_module(&owner)?;
            remaining = remaining.checked_sub(source.module().items.len().saturating_add(1))?;
            let mut checker = self.prepare_callable_evidence(&owner, source.module(), &graph)?;
            checker.check_function(&declaration).ok()?;
            if !checker.take_deferred_errors().is_empty() || !checker.diagnostic_sources().is_empty()
                || checker.diagnostics().iter().any(|error| error.is_error())
            { return None }
            let input_type = checker.unifier.apply(checker.type_registry.lookup_expr(operand.span)?);
            let Type::Reference { mutable: false, inner: subject } = &input_type else { return None };
            let Type::Function { params, return_type, contexts, .. } =
                checker.unifier.apply(checker.type_registry.lookup_call_target(expression.span)?)
            else { return None };
            if contexts.as_ref().is_some_and(|required| !required.is_empty())
                || !checker.types_equivalent(&return_type, subject)
            { return None }
            if let ExprKind::Call { func, .. } = &expression.kind {
                if params.len() != 1 || !checker.types_equivalent(&params[0], &input_type) { return None }
                (owner, declaration) = checker.type_registry.callable_declaration(expression.span)
                    .or_else(|| checker.type_registry.callable_declaration(func.span))?.clone();
                continue;
            }
            let selected = checker.type_registry.bound_member(expression.span)?;
            if selected.kind != ReceiverKind::SelfRef || !params.is_empty() || !selected.arguments.is_empty()
                || !checker.types_equivalent(&checker.unifier.apply(&selected.receiver), subject)
            { return None }
            let method = self.checked_shared_method_result(
                &inner, &selected.protocol, &selected.name, &graph, &mut remaining,
            )?;
            let mut body = (*method.body).clone();
            if !body.writes.is_empty() || body.nodes.iter().any(|node| matches!(node,
                ReturnedValueNode::Parameter(_) | ReturnedValueNode::SelectedCall { .. }))
            { return None }
            for node in &mut body.nodes {
                if matches!(node, ReturnedValueNode::Receiver) { *node = ReturnedValueNode::Parameter(0); }
            }
            return Some(Shared::new(body));
        }
    }

    /// Reconstruct the selected member under the caller's actual type arguments.
    /// A named function and a stored function value use this same obligation.
    pub(in crate::infer) fn check_forwarded_consuming_result(
        &mut self,
        owner: &Text,
        declaration: &Shared<FunctionDecl>,
        signature: &Type,
        static_member: bool,
        site: Span,
    ) -> crate::Result<()> {
        if self.source_type_registration.checking_callable_evidence {
            return self.check_discovered_consumption(owner, declaration, signature, static_member, site);
        }
        let signature = self.unifier.apply(signature);
        let Type::Function { params, return_type, .. } = &signature else { return Ok(()) };
        let result_mutators = super::result_mutators::needs_result_mutator_evidence(declaration);
        let writes_input_results = result_mutators || verum_ast::source_signature::needs_checked_parameter_writes(declaration)
            || super::owned_parameter_results::possible_method_await(declaration)
            || !static_member && verum_ast::source_signature::needs_checked_slot_applications(declaration);
        let checks_input_borrows = !static_member
            && verum_ast::source_signature::has_consuming_input(declaration);
        if !writes_input_results && !checks_input_borrows && !self.carries_stored_loan(return_type) {
            return Ok(());
        }
        let mut arguments = params.clone();
        let mut positions: List<_> = (0..params.len()).map(u16::try_from)
            .collect::<std::result::Result<_,_>>().map_err(|_|TypeError::OtherWithCodeSpanned {
                code:"E312".into(), msg:"too many inputs for a forwarded callable result".into(), span:site })?;
        let mut owner = owner.clone();
        let mut declaration = declaration.clone();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let mut visited = Set::new();
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        if static_member && declaration.body.is_none() && super::owned_parameter_results::possible_method_await(&declaration)
            && !verum_ast::source_signature::has_checked_parameter_await(&declaration) {
            return self.check_static_input_results(&owner, &declaration, params, return_type, site);
        }
        if static_member {
            let checked = self.checked_applied_source_signature(&owner, &declaration, true, &graph, &mut remaining, site)?;
            return self.check_static_input_results(&owner, &checked, params, return_type, site);
        }
        loop {
            let may_accumulate = super::result_mutators::needs_result_mutator_evidence(&declaration);
            if may_accumulate {
                if declaration.body.is_some()
                    && verum_ast::source_signature::checked_receiver_writes(&declaration).is_none()
                {
                    declaration = self.checked_applied_source_signature(
                        &owner,
                        &declaration,
                        false,
                        &graph,
                        &mut remaining,
                        site,
                    )?;
                }
                if verum_ast::source_signature::checked_receiver_writes(&declaration).is_none() {
                    return Err(TypeError::OtherWithCodeSpanned {
                        code: "E312".into(),
                        msg: "the accumulator function lacks checked receiver writes".into(),
                        span: site,
                    });
                }
                let scheme = self.scheme_from_source_callable(&declaration, owner.as_str())?;
                self.check_forwarded_receiver_requirements(&scheme, &arguments, return_type, site)?;
            }
            if declaration.body.is_none() && !self.carries_stored_loan(return_type)
                && verum_ast::source_signature::has_consuming_input(&declaration)
                && !verum_ast::source_signature::has_checked_consumed_receiver_borrows(&declaration)
            {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: "the imported function lacks checked borrows for its consuming inputs; rebuild from its declaring source".into(),
                    span: site,
                });
            }
            let slot_applications = verum_ast::source_signature::needs_checked_slot_applications(&declaration);
            let missing_application = verum_ast::source_signature::checked_consumed_applications(&declaration).is_none();
            if declaration.body.is_none() && slot_applications && missing_application {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: "the imported slot operation lacks checked applied receiver results; rebuild from its declaring source".into(),
                    span: site,
                });
            }
            if declaration.body.is_none()
                && verum_ast::source_signature::needs_checked_consumed_results(&declaration)
                && verum_ast::source_signature::checked_borrowed_parameter_results(&declaration).is_none()
            {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: "the imported function lacks checked borrowed parameter-result evidence; rebuild from its declaring source".into(),
                    span: site,
                });
            }
            if declaration.body.is_some()
                && (slot_applications && missing_application
                    || verum_ast::source_signature::needs_checked_consumed_results(&declaration)
                    && (missing_application || verum_ast::source_signature::checked_borrowed_parameter_results(&declaration).is_none()))
            {
                declaration = self.checked_applied_source_signature(
                    &owner,
                    &declaration,
                    false,
                    &graph,
                    &mut remaining,
                    site,
                )?;
            }
            if verum_ast::source_signature::checked_callable_results(&declaration).is_some_and(|conditions| !conditions.is_empty())
                || verum_ast::source_signature::checked_borrowed_callback_results(&declaration).is_some_and(|conditions| !conditions.is_empty()) {
                let checked = self.scheme_from_source_function(&declaration, owner.as_str())?;
                self.check_forwarded_callable_results(&checked, &arguments, &positions, site)?;
            }
            if verum_ast::source_signature::checked_receiver_results(&declaration).is_some_and(|conditions| !conditions.is_empty())
                || verum_ast::source_signature::checked_borrowed_parameter_results(&declaration).is_some_and(|conditions| !conditions.is_empty())
                || !verum_ast::source_signature::awaited_applications(&declaration).is_empty()
                || verum_ast::source_signature::checked_consumed_results(&declaration).is_some_and(|conditions| !conditions.is_empty())
                || verum_ast::source_signature::checked_consumed_applications(&declaration).is_some_and(|conditions| !conditions.is_empty()) {
                let checked = self.scheme_from_source_function(&declaration, owner.as_str())?;
                self.check_forwarded_receiver_requirements(&checked, &arguments, return_type, site)?;
            }
            let Some(expression) = Self::source_forwarding_expression(&declaration) else { break };
            let captures = super::captured_result_conditions::captured_result_calls(&declaration);
            let captured_call = crate::infer::callable_result_conditions::CaptureResultSites::for_function(&declaration).has_sites();
            let borrowed_call = super::borrowed_callback_results::BorrowedCallbackSites::for_function(self, &declaration).conditions().next().is_some();
            if (!captured_call && !borrowed_call && captures.is_empty() && !matches!(expression.kind, ExprKind::MethodCall { .. } | ExprKind::Call { .. }))
                || !visited.insert((owner.clone(), declaration.span))
            { break }
            let Some(source) = self.callable_source_module(&owner) else { break };
            let Some(next) = remaining.checked_sub(source.module().items.len().saturating_add(1)) else { break };
            remaining = next;
            let Some(mut checker) = self.prepare_callable_evidence(&owner, source.module(), &graph) else { break };
            if captured_call || borrowed_call {
                let checked = checker.scheme_from_source_function(&declaration, owner.as_str())?;
                self.check_forwarded_callable_results(&checked, &arguments, &positions, site)?;
                if captures.is_empty() { break; }
            }
            if !captures.is_empty() {
                let checked = checker.scheme_from_source_function(&declaration, owner.as_str())?;
                self.check_forwarded_receiver_requirements(&checked, &arguments, return_type, site)?;
                self.check_captured_receiver_results(&declaration, &arguments, &captures,
                    &mut checker, &graph, &mut remaining, site)?;
                break;
            }
            if checker.check_function(&declaration).is_err() || !checker.take_deferred_errors().is_empty()
                || !checker.diagnostic_sources().is_empty() || checker.diagnostics().iter().any(|d| d.is_error())
            { break }
            match &expression.kind {
                ExprKind::MethodCall { receiver, args, .. } if args.is_empty() => {
                    let Some(index) = forwarded_parameter_index(&declaration, receiver) else { break };
                    let Some(actual) = arguments.get(index) else { break };
                    let Some(member) = checker.type_registry.bound_member(expression.span) else { break };
                    if self.protocol_dispatch_type_is_known(actual)
                        && member.kind == crate::core_metadata::ReceiverKind::SelfValue && member.arguments.is_empty() {
                        self.check_consumed_default_result(actual, &Self::text_to_path(&member.protocol), &member.name, &signature, site)?;
                    }
                    break;
                }
                ExprKind::Call { func, args, .. } => {
                    let Some(target) = checker.type_registry.callable_declaration(func.span)
                        .or_else(|| checker.type_registry.callable_declaration(expression.span))
                    else { break };
                    let next: Option<List<_>> = args.iter().map(|arg| {
                        let input = forwarded_parameter_index(&declaration, arg)?;
                        Some((arguments.get(input)?.clone(),*positions.get(input)?))
                    }).collect();
                    let Some(next) = next else { break };
                    (owner, declaration) = target.clone();
                    (arguments, positions) = next.into_iter().unzip();
                }
                _ => break,
            }
        }
        Ok(())
    }

    /// A consuming default can receive an item from another, borrowed protocol
    /// method. Check that implementation in the default's lexical environment.
    pub(in crate::infer) fn check_consumed_default_result(
        &mut self,
        receiver: &Type,
        path: &verum_ast::Path,
        name: &Text,
        signature: &Type,
        site: Span,
    ) -> crate::Result<bool> {
        use crate::core_metadata::ReceiverKind;
        if !self.protocol_dispatch_type_is_known(receiver) {
            return self.defer_applied_consumption(receiver, path, name, signature, site);
        }
        if self.source_type_registration.checking_callable_evidence
            && self.source_type_registration.consume_discovery.is_none()
        {
            return Ok(false);
        }
        let Type::Function { return_type, .. } = signature else { return Ok(false) };
        let output = self.resolve_method_output_projections(return_type, receiver, path);
        let closed_output = !self.carries_stored_loan(&output);
        let (body, selected_impl, conditions, checked_borrows, protocol_name) = {
            let protocols = self.protocol_checker.read();
            let Some(protocol) = protocols.lookup_protocol(path) else { return Ok(false) };
            let Some(method) = protocol.methods.get(name) else { return Ok(false) };
            if !method.has_default || method.receiver_kind() != Some(ReceiverKind::SelfValue) || method.is_async
                || !method.context_requirements.is_empty() || method.scope.as_ref().is_none_or(|scope|
                    scope.requires_unsafe || scope.is_generator || scope.is_variadic || scope.extern_abi.is_some())
                || !method.scope.as_ref().is_some_and(|scope| scope.checks_consumed_result)
                || !protocol.source_parameters.as_ref().is_some_and(|parameters| parameters.is_empty())
            { return Ok(false) }
            if matches!(receiver, Type::DynProtocol { .. } | Type::Exists { .. }) {
                return Err(crate::TypeError::OtherWithCodeSpanned {
                    code: "E312".into(),
                    msg: format!("cannot select the implementation of {}.{name} for {receiver}", protocol.name).into(),
                    span: site,
                });
            }
            let implementation = protocols.find_impl_for_instantiation(receiver, path, &[])
                .and_then(|(implementation, _)| protocols.source_member_for_implementation(implementation, name));
            (self.protocol_default_source(protocol, name), implementation,
                method.scope.as_ref().and_then(|scope| scope.consumed_results.clone()),
                method.scope.as_ref().is_some_and(|scope| scope.checked_receiver_borrows), protocol.name.clone())
        };
        if let Some((owner, block, Some(index))) = &selected_impl {
            let Some(verum_ast::decl::ImplItemKind::Function(function)) = block.items.get(*index).map(|item| &item.kind)
            else { return Ok(false) };
            if let Some(proved) = self.prove_delegated_receiver_result(receiver, owner, block, function, signature, site)? {
                return Ok(proved);
            }
            if function.params.len() == 1 {
                // The selected concrete override owns its only parameter. Its
                // body was checked for this concrete receiver independently
                // of the protocol default. A reference-free receiver cannot
                // retain a borrow, and a declared empty variant carries none.
                if function.generics.is_empty() && self.footprint_cleanup(receiver, site) {
                    let checked_override = verum_ast::source_signature::has_checked_consumed_receiver_borrows(function)
                        && verum_ast::source_signature::checked_consumed_results(function).is_some_and(<[_]>::is_empty);
                    if closed_output && !self.carries_stored_loan(receiver)
                        && (block.generics.is_empty() || checked_override)
                    {
                        return Ok(true);
                    }
                    if block.generics.is_empty() && owner == &self.current_module_path
                        && Self::source_forwarding_expression(function).is_some_and(|value|
                            super::returned_values::is_empty_source_variant(self, value, &output))
                    {
                        return Ok(true);
                    }
                }
                let mut scheme = crate::TypeScheme::mono(signature.clone());
                scheme.receiver_kind = Some(ReceiverKind::SelfValue);
                scheme.callable_source = Some((owner.clone(), Shared::new(function.clone())));
                return Ok(self.consumed_source_field_result(&scheme, receiver, &output, site));
            }
            return self.checked_consuming_parameter_return(owner, block, function);
        }
        if closed_output && !checked_borrows && body.is_none() {
            return Err(crate::TypeError::OtherWithCodeSpanned { code: "E312".into(),
                msg: format!("{protocol_name}.{name} lacks checked borrows for its consuming receiver").into(), span: site });
        }
        let (Some((owner, selected, declaration)), Some((implementation_owner, selected_impl, None))) = (body, selected_impl) else {
            self.check_inherited_result_conditions(receiver, &protocol_name, name, conditions.as_deref(), site)?;
            return Ok(true);
        };
        if !verum_ast::source_signature::needs_checked_consumed_default(&declaration) { return Ok(false) }
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        // The concrete argument can be declared by the importer of this default.
        // Its own selected implementations remain available during specialization.
        for source_owner in [&implementation_owner, &self.current_module_path] {
            if graph.read().get_by_path(source_owner).is_some() {
                continue;
            }
            let Some(local) = self.callable_source_module(source_owner) else {
                continue;
            };
            let module = local.module();
            let mut registry = graph.write();
            let id = registry.allocate_id();
            let path = verum_modules::ModulePath::from_str(source_owner);
            let mut info = verum_modules::ModuleInfo::new(id, path.clone(), module.clone(), module.file_id, Text::new());
            info.exports = verum_modules::extract_exports_from_module(module, id, &path)
                .map_err(|error| crate::TypeError::OtherWithCodeSpanned { code: "E405".into(), msg: error.to_string().into(), span: site })?;
            registry.register(info);
        }
        let unavailable = || crate::TypeError::OtherWithCodeSpanned {
            code: "E312".into(), msg: format!("cannot establish the source of the result returned by {protocol_name}.{name} for {receiver}").into(), span: site,
        };
        let mut checker = self.prepare_callable_evidence(&owner, selected.source.module(), &graph).ok_or_else(unavailable)?;
        let protocol = checker.protocol_checker.read().get_protocol_definition(&protocol_name).cloned().ok_or_else(unavailable)?;
        let bound = crate::protocol::ProtocolBound::simple(Self::text_to_path(&protocol_name));
        self.load_selected_result_prerequisites(&mut checker, receiver, &bound, site)?;
        {
            let protocols = checker.protocol_checker.read();
            let same_implementation = protocols.find_impl_for_instantiation(receiver, &bound.protocol, &[])
                .and_then(|(implementation, _)| protocols.source_member_for_implementation(implementation, name))
                .is_some_and(|(owner, implementation, member)| owner == implementation_owner
                    && implementation == selected_impl && member.is_none());
            if !same_implementation {
                return Err(unavailable());
            }
        }
        // A method-generic default was checked for every value operand. Its
        // universal judgement and the selected receiver premises can be reused
        // without assigning a fresh, unrelated type to its local accumulator.
        if declaration.params.len() == 1 && declaration.generics.is_empty() && !closed_output {
            checker.check_concrete_protocol_default(&protocol, &declaration, receiver)?;
        }
        // The default body can carry a borrowed result into a record beside
        // the moved receiver. Its concrete return type alone cannot detect
        // a clone that took the address of an inline field. Discharge the
        // same declaration-owned premises used by a body-free importer.
        if verum_ast::source_signature::needs_checked_consumed_default(&declaration) {
            let conditions = if let Some(known) = conditions {
                known
            } else if let Some(known) = self.type_registry.consumed_result_conditions(declaration.span) {
                List::from(known)
            } else {
                checker.check_selected_protocol_default(&protocol, &[], &declaration)?;
                checker.type_registry.consumed_result_conditions(declaration.span)
                    .map(List::from).ok_or_else(unavailable)?
            };
            checker.check_inherited_result_conditions(receiver, &protocol_name, name, Some(&conditions), site)?;
        }
        if let Some(error) = checker.take_deferred_errors().into_iter().next() { return Err(error) }
        if let Some(error) = checker.diagnostic_sources().first() {
            return Err(crate::TypeError::OtherWithCodeSpanned {
                code: error.to_diagnostic().code().unwrap_or("E405").into(), msg: error.to_string().into(), span: site,
            });
        }
        if checker.diagnostics().iter().any(|diagnostic| diagnostic.is_error()) { return Err(unavailable()) }
        Ok(true)
    }

    pub(in crate::infer) fn selected_consuming_parameter_return(
        &self, scheme: &crate::TypeScheme, receiver: &Type, site: Span,
    ) -> crate::Result<bool> {
        let Some((owner, method)) = &scheme.callable_source else { return Ok(false) };
        if scheme.receiver_kind != Some(crate::core_metadata::ReceiverKind::SelfValue)
            || Self::consuming_returned_parameter(method).is_none()
        { return Ok(false) }
        let Some(selected) = self.selected_callable_source_in(site, owner, method, None, Some(receiver)) else { return Ok(false) };
        let Some(ItemKind::Impl(block)) = selected.source.module().items.get(selected.item).map(|item| &item.kind)
        else { return Ok(false) };
        self.checked_consuming_parameter_return(owner, block, method)
    }

    pub(in crate::infer) fn consuming_returned_parameter(method: &FunctionDecl) -> Option<usize> {
        if !super::callable_properties::has_explicit_source_semantics(method)
            || !verum_ast::source_signature::needs_checked_consumed_default(method)
        { return None; }
        let value = Self::source_forwarding_expression(method)?;
        forwarded_parameter_index(method, value)?.checked_sub(1)
    }

    /// A consuming override can forward an ordinary value parameter even when
    /// another member would borrow the receiver. Its selected body owns that
    /// fact; the inherited default supplies no evidence about this case.
    pub(in crate::infer) fn checked_consuming_parameter_return(
        &self, owner: &Text, implementation: &verum_ast::decl::ImplDecl, method: &FunctionDecl,
    ) -> crate::Result<bool> {
        if self.source_type_registration.checking_callable_evidence { return Ok(false); }
        self.check_consuming_parameter_body(owner, implementation, method)
    }

    pub(in crate::infer) fn check_consuming_parameter_body(
        &self, owner: &Text, implementation: &verum_ast::decl::ImplDecl, method: &FunctionDecl,
    ) -> crate::Result<bool> {
        // This proof admits only an immediate return of one named parameter.
        // Rechecking it cannot open another method through its return expression.
        if Self::consuming_returned_parameter(method).is_none() { return Ok(false); }
        self.selected_consuming_body_is_checked(owner, implementation, method, MAX_SOURCE_CALL_STEPS)
    }

    pub(in crate::infer) fn selected_consuming_body_is_checked(
        &self, owner: &Text, implementation: &verum_ast::decl::ImplDecl, method: &FunctionDecl, remaining: usize,
    ) -> crate::Result<bool> {
        let Some(source) = self.callable_source_module(owner) else { return Ok(false) };
        if source.module().items.len().saturating_add(implementation.items.len()) > remaining {
            return Ok(false);
        }
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let Some(mut checker) = self.prepare_callable_evidence(owner, source.module(), &graph) else { return Ok(false) };
        checker.check_selected_impl_member(implementation, method)?;
        Ok(checker.take_deferred_errors().is_empty()
            && checker.diagnostic_sources().is_empty()
            && !checker.diagnostics().iter().any(|diagnostic| diagnostic.is_error()))
    }

    /// Check the declaration chosen at a free call in its own module. The
    /// caller still verifies how each evaluated argument supplies its loans.
    pub(in crate::infer) fn selected_free_body_is_checked(
        &self, call: Span, graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
        remaining: &mut usize,
    ) -> bool {
        let Some((owner, declaration)) = self.type_registry.callable_declaration(call) else { return false };
        if declaration.is_method() || declaration.is_async || !declaration.contexts.is_empty()
            || !has_explicit_source_semantics(declaration) { return false; }
        let Some(selected) = self.selected_callable_source(call, owner, declaration) else { return false };
        let module = selected.source.module();
        let Some(budget) = remaining.checked_sub(module.items.len()) else { return false };
        *remaining = budget;
        let Some(item) = module.items.get(selected.item) else { return false };
        if selected.member.is_some() || !matches!(&item.kind, ItemKind::Function(_)) { return false; }
        let Some(mut checker) = self.prepare_callable_evidence(owner, module, graph) else { return false };
        checker.check_item(item).is_ok() && checker.evidence_has_no_diagnostics()
    }

    /// Resolve the exact visible source member before checking its mapper
    /// contract. Opening every sibling body here nests unrelated inference
    /// under the caller's active method-call frame (T3285).
    pub(in crate::infer) fn selected_mapper_checker(&self, call: Span) -> Option<Box<TypeChecker>> {
        let (owner, declaration) = self.type_registry.callable_declaration(call)?;
        let selected = self.selected_callable_source(call, owner, declaration)?;
        let module = selected.source.module();
        let ItemKind::Impl(block) = &module.items.get(selected.item)?.kind else {
            return None;
        };
        if block.is_unsafe || module.items.len().saturating_add(block.items.len()) > MAX_SOURCE_CALL_STEPS {
            return None;
        }
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut checker = self.prepare_callable_evidence(owner, module, &graph)?;
        checker.check_selected_impl_member(block, selected.declaration()).ok()?;
        checker.evidence_has_no_diagnostics().then_some(checker)
    }

    /// Check a selected method in its declaring module. Its body can
    /// then supply the resolved inner calls and field types to a client.
    pub(in crate::infer) fn checked_projection_owner(
        &self,
        call: Span,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
        remaining: &mut usize,
        include_protocol_impl: bool,
    ) -> Option<TypeChecker> {
        let prepared = self.projection_context(call, graph, remaining, include_protocol_impl, None)?;
        Some(*prepared.checker)
    }

    pub(in crate::infer) fn projection_context(
        &self,
        call: Span,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
        remaining: &mut usize,
        include_protocol_impl: bool,
        previous: Option<CheckedProjection>,
    ) -> Option<CheckedProjection> {
        let (owner, declaration) = self.type_registry.callable_declaration(call)?;
        let selected = self.selected_callable_source(call, owner, declaration)?;
        let module = selected.source.module();
        *remaining = remaining.checked_sub(module.items.len())?;
        let item = if let Some(item) = selected.inherent_method_item() {
            item
        } else {
            // An implementation selected by protocol dispatch needs its
            // associated types and sibling requirements during conformance.
            if !include_protocol_impl { return None; }
            let item = module.items.get(selected.item)?;
            let ItemKind::Impl(implementation) = &item.kind else { return None };
            *remaining = remaining.checked_sub(implementation.items.len())?;
            item.clone()
        };
        // Selection, visibility, protocol admission and budget charges still
        // apply to each use. Identity includes the observer and the exact
        // immutable AST, even for declarations sharing a name and span.
        let registry = graph.read().clone();
        self.check_analysis_control().ok()?;
        if let Some(prior) = previous
            && prior.owner == *owner
            && prior.selected.item == selected.item
            && prior.selected.member == selected.member
            && std::ptr::eq(prior.selected.source.module(), module)
            && prior.registry.shares_read_context(&registry)
            && prior.checker.module_registry.read().shares_read_context(&registry)
            && prior.checker.cfg_evaluator.config() == self.cfg_evaluator.config()
            && {
                // Protocol policy is shared and may change without updating
                // the module registry or the implementation cache revision.
                let current = self.protocol_checker.read();
                let prepared = prior.checker.protocol_checker.read();
                current.resolution_strategy() == prepared.resolution_strategy()
                    && current.blanket_impls_allowed() == prepared.blanket_impls_allowed()
                    && current.coherence_mode() == prepared.coherence_mode()
            }
        {
            return Some(prior);
        }
        let mut checker = self.prepare_callable_evidence(owner, module, graph)?;
        checker.check_item(&item).ok()?;
        (checker.take_deferred_errors().is_empty()
            && checker.diagnostic_sources().is_empty()
            && !checker.diagnostics().iter().any(|error| error.is_error()))
        .then(|| CheckedProjection {
            checker, registry, selected, owner: owner.clone(),
        })
    }

    pub(in crate::infer) fn schedule_evidence_receiver(
        &self,
        receiver: &Type,
        owner: &Text,
        implementation: &std::sync::Arc<verum_ast::decl::ImplDecl>,
        site: Span,
    ) -> crate::Result<bool> {
        let Some(active) = self.source_type_registration.evidence_declarations.as_deref() else {
            return Ok(false);
        };
        if !active.preparing {
            return Ok(false);
        }
        let mut pending = active.pending.lock();
        if pending.iter().any(|entry| {
            entry.site == site
                && &entry.receiver == receiver
                && &entry.implementation_owner == owner
                && entry.implementation.span == implementation.span
                && entry.scope.matches(&active.scope)
                && entry.implementation == *implementation
        }) {
            return Ok(true);
        }
        if pending.len() >= MAX_SOURCE_CALL_STEPS {
            return Err(crate::TypeError::OtherWithCodeSpanned {
                code: "E312".into(),
                msg: "too many associated receiver prerequisites".into(),
                span: site,
            });
        }
        pending.push(EvidenceReceiver {
            scope: active.scope.clone(),
            site,
            receiver: receiver.clone(),
            implementation_owner: owner.clone(),
            implementation: implementation.clone(),
        });
        Ok(true)
    }

    fn evidence_has_no_diagnostics(&mut self) -> bool {
        self.take_deferred_errors().is_empty() && self.diagnostic_sources().is_empty()
            && !self.diagnostics().iter().any(|diagnostic| diagnostic.is_error())
    }

    fn evidence_declaration_source(
        &self,
        owner: &Text,
        source: &verum_ast::Module,
        graph: &verum_modules::ModuleRegistry,
    ) -> CallableSource {
        let state = &self.source_type_registration;
        if let Some(active) = state.evidence_declarations.as_deref()
            && &active.scope.owner == owner
            && (std::ptr::eq(active.scope.source.module(), source)
                || state.prepared_source.as_ref().is_some_and(|(path, ast)| {
                    path == owner && std::ptr::eq(&**ast, source)
                }))
        {
            return active.scope.source.clone();
        }
        if let Some((_, local)) = state.local_declarations.iter().rev()
            .chain(state.prepared_source.iter())
            .find(|(path, ast)| path == owner && std::ptr::eq(&**ast, source))
        {
            return CallableSource::Lexical(local.clone());
        }
        if let Some(module) = graph.get_by_path_aliased(owner)
            && std::ptr::eq(&module.ast, source)
        {
            return CallableSource::Registered(module);
        }
        CallableSource::Lexical(Shared::new(source.clone()))
    }

    fn discharge_evidence_declarations(&mut self, active: &EvidenceDeclarations) -> crate::Result<()> {
        // A selected body can prepare another scope, adding prerequisites to
        // this same list. Keep the checked prefix until the entire proof ends.
        let mut index = 0;
        loop {
            let Some(entry) = active.pending.lock().get(index).cloned() else { return Ok(()); };
            self.check_analysis_control()?;
            index += 1;
            if entry.scope.matches(&active.scope) {
                self.prove_selected_implementation_applications(
                    &entry.receiver, &entry.implementation_owner, &entry.implementation, entry.site,
                )?;
            } else {
                let graph = Shared::new(parking_lot::RwLock::new(entry.scope.registry.clone()));
                let mut checker = self.prepare_callable_evidence(&entry.scope.owner, entry.scope.source.module(), &graph)
                    .ok_or_else(|| crate::TypeError::OtherWithCodeSpanned {
                        code: "E312".into(), msg: "cannot prepare an associated receiver prerequisite".into(), span: entry.site,
                    })?;
                checker.source_type_registration.checking_callable_evidence = false;
                checker.prove_selected_implementation_applications(
                    &entry.receiver, &entry.implementation_owner, &entry.implementation, entry.site,
                )?;
                if !checker.evidence_has_no_diagnostics() {
                    return Err(crate::TypeError::OtherWithCodeSpanned {
                        code: "E312".into(), msg: "invalid associated receiver prerequisite".into(), span: entry.site,
                    });
                }
            }
        }
    }

    #[inline(never)]
    fn new_cold_evidence_checker(
        &self,
        active: &EvidenceDeclarations,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
    ) -> Box<TypeChecker> {
        let mut fresh = Box::new(match &self.core_metadata {
            Some(metadata) => TypeChecker::new_with_core_index(metadata.clone()),
            None => TypeChecker::with_minimal_context(),
        });
        fresh.source_type_registration.checking_callable_evidence = true;
        fresh.source_type_registration.evidence_declarations =
            Some(verum_common::Heap::new(active.clone()));
        fresh.set_cfg_target(self.cfg_evaluator.config().clone());
        fresh.analysis_control = self.analysis_control.clone();
        fresh.set_cubical_enabled(self.unifier.cubical_enabled());
        fresh.set_dependent_enabled(self.dependent_enabled);
        fresh.set_higher_kinded_enabled(self.higher_kinded_enabled);
        fresh.set_universe_poly_enabled(self.universe_poly_enabled);
        fresh.set_coinductive_enabled(self.coinductive_enabled);
        fresh.set_quotient_enabled(self.quotient_enabled);
        fresh.set_instance_search_enabled(self.instance_search_enabled);
        fresh.set_coherence_check_depth(self.coherence_check_depth);
        fresh.set_higher_kinded_protocols_enabled(self.higher_kinded_protocols_enabled());
        fresh.set_generic_associated_types_enabled(self.generic_associated_types_enabled());
        {
            let policy = self.protocol_checker.read();
            fresh.set_protocol_resolution_strategy(policy.resolution_strategy().clone());
            fresh.set_protocol_blanket_impls(policy.blanket_impls_allowed());
            fresh.set_protocol_coherence_mode(policy.coherence_mode());
        }
        fresh.register_builtins();
        fresh.set_prelude_seed(self.prelude_seed.clone());
        fresh.set_module_registry(graph.clone());
        fresh
    }

    pub(in crate::infer) fn prepare_callable_evidence(
        &self,
        owner: &Text,
        source: &verum_ast::Module,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
    ) -> Option<Box<TypeChecker>> {
        let outer = self.source_type_registration.evidence_declarations.as_deref();
        let registry = graph.read().clone();
        let active = EvidenceDeclarations {
            scope: Shared::new(EvidenceScope {
                owner: owner.clone(),
                source: self.evidence_declaration_source(owner, source, &registry),
                registry,
            }),
            pending: outer.map(|parent| parent.pending.clone())
                .unwrap_or_else(|| Shared::new(parking_lot::Mutex::new(List::new()))),
            preparing: true,
        };
        let prior_count = active.pending.lock().len();
        let mut parents = List::new();
        if let CallableSource::Registered(source) = &active.scope.source {
            let mut cursor = source.clone();
            while let Some(parent) = active.scope.registry.inline_parent(&cursor) {
                parents.push(parent.clone());
                cursor = parent;
            }
        }
        // M2C-4 (T5591): Fork from the immutable PreludeSeed whenever the callee
        // is a top-level file in the exact same registry snapshot that uses the
        // implicit prelude and is not itself a prelude owner.
        let use_prelude_seed = self.core_metadata.is_none()
            && parents.is_empty()
            && self.prelude_seed.as_ref().is_some_and(|seed| {
                seed.matches_registry(&active.scope.registry)
                    && !seed.is_prelude_owner(owner.as_str())
                    && verum_ast::prelude::implicit_prelude_path(source)
                        == Some(verum_ast::prelude::IMPLICIT_PRELUDE)
            });
        let mut checker = if use_prelude_seed {
            let seed = self.prelude_seed.as_ref().expect("checked above");
            let mut forked = TypeChecker::fork_from_prelude_seed(seed);
            forked.source_type_registration.checking_callable_evidence = true;
            forked.source_type_registration.evidence_declarations =
                Some(verum_common::Heap::new(active.clone()));
            forked.analysis_control = self.analysis_control.clone();
            forked.set_module_registry(graph.clone());
            forked
        } else {
            self.new_cold_evidence_checker(&active, graph)
        };
        for parent in parents.into_iter().rev() {
            let name = Text::from(parent.path.to_string());
            let scope = EvidenceDeclarations {
                scope: Shared::new(EvidenceScope {
                    owner: name.clone(),
                    source: CallableSource::Registered(parent.clone()),
                    registry: active.scope.registry.clone(),
                }),
                pending: active.pending.clone(),
                preparing: true,
            };
            checker.source_type_registration.evidence_declarations = Some(verum_common::Heap::new(scope));
            checker.set_current_module_path(name.clone());
            checker.register_stdlib_types_for_module(&parent.ast);
            let inject_prelude = verum_ast::prelude::implicit_prelude_path(&parent.ast)
                .is_some_and(|path| active.scope.registry.get_by_path(path).is_some());
            let errors = checker.prepare_evidence_declarations(&parent.ast, inject_prelude);
            if !errors.is_empty() || !checker.evidence_has_no_diagnostics() {
                active.pending.lock().truncate(prior_count);
                return None;
            }
            let prepared = checker.source_type_registration.prepared_source.clone()?;
            checker.source_type_registration.local_declarations.push(prepared);
        }
        checker.source_type_registration.evidence_declarations = Some(verum_common::Heap::new(active.clone()));
        checker.set_current_module_path(owner.clone());
        checker.register_stdlib_types_for_module(source);
        let inject_prelude = !use_prelude_seed
            && verum_ast::prelude::implicit_prelude_path(source)
                .is_some_and(|path| graph.read().get_by_path(path).is_some());
        let valid = checker.prepare_evidence_declarations(source, inject_prelude).is_empty()
            && checker.evidence_has_no_diagnostics();
        let prepared = &checker.source_type_registration.prepared_source;
        let Some(prepared) = prepared.as_ref().filter(|_| valid).cloned() else {
            // This scope cannot supply evidence. Discard its provisional work.
            active.pending.lock().truncate(prior_count);
            return None;
        };
        // Preparation retained the exact target-filtered lexical module and its mounts.
        // Its item identities must also be the ones used while checking the selected body.
        checker.source_type_registration.local_declarations.push(prepared);
        checker.source_type_registration.evidence_declarations.as_deref_mut()?.preparing = false;
        if outer.is_none() {
            // Each queued method now has its complete declaring environment.
            // It is the root of its own body proof. Its callees retain the usual
            // checks for nested evidence, including cyclic and rejected bodies.
            checker.source_type_registration.checking_callable_evidence = false;
            checker.discharge_evidence_declarations(&active).ok()?;
            if !checker.evidence_has_no_diagnostics() {
                return None;
            }
            checker.source_type_registration.checking_callable_evidence = true;
            checker.source_type_registration.evidence_declarations = None;
        }
        Some(checker)
    }

    pub(in crate::infer) fn callable_source_module(&self, owner: &Text) -> Option<CallableSource> {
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

    /// A checked method builds a single-field record with its own shared
    /// receiver. Its stored reference addresses that actual input place.
    pub(in crate::infer) fn returned_receiver_slot(
        &mut self, span: verum_ast::Span, expression: &Expr, result: &Type,
    ) -> Option<(Text, crate::ty::RecordReceiver)> {
        use crate::context::ReturnedValueNode;

        if self.deref_adjustments.contains_key(&expression.span) {
            return None;
        }
        let (owner, method) = self.type_registry.callable_declaration(span)?;
        if !has_explicit_source_semantics(method)
            || !matches!(method.params.as_slice(), [parameter]
                if matches!(parameter.kind, verum_ast::FunctionParamKind::SelfRef))
            || !method.contexts.is_empty() || method.is_async
        {
            return None;
        }
        let expected = self.type_registry.declared_receiver(span)?.clone();
        let Type::Reference { mutable: false, inner } = &expected else { return None; };
        let body = self.type_registry.returned_value(span)?;
        let ReturnedValueNode::Record { owner: record, fields, case: None } = body.nodes.get(body.result)? else { return None; };
        let [(field, input)] = fields.as_slice() else { return None; };
        if !body.writes.is_empty() || !matches!(body.nodes.get(*input), Some(ReturnedValueNode::Receiver)) {
            return None;
        }
        let actual_fields = self.resolve_to_record_type(result)?;
        if self.conversion_nominal_head(result)?.0 != *record || actual_fields.len() != 1
            || !self.types_equivalent(actual_fields.get(field)?, &expected)
        {
            return None;
        }
        self.selected_callable_source(span, owner, method)?;
        let field = field.clone();
        let (place, actual) = self.call_input_place(expression)?;
        let input = self.place_reference_head(&actual, expression.span).ok()?;
        let value = input.reference_parts().map_or(&input, |(referent, _, _)| referent);
        self.types_equivalent(value, inner).then_some((field, place))
    }

    pub(in crate::infer) fn selected_indexed_list_operation(
        &self,
        site: Span,
        method: &verum_ast::Ident,
        arity: usize,
    ) -> Option<(verum_vbc::intrinsics::registry::IndexedListOperation, Type)> {
        use verum_common::well_known_types::WellKnownType;
        use verum_vbc::intrinsics::registry::IndexedListOperation;
        let operation = IndexedListOperation::select(WellKnownType::List, method.as_str(), arity)?;
        let (module, function) = self.type_registry.callable_declaration(site)?;
        if WellKnownType::from_declaration(WellKnownType::List.as_str(), module)
            != Some(WellKnownType::List)
        {
            return None;
        }
        let verum_ast::expr::ResolvedCallTarget::StaticCall {
            source_method: Some((selected, location)),
            ..
        } = self.resolved_call_targets.get(&site)?
        else {
            return None;
        };
        if selected != module
            || *location != function.span
            || function.name.name != method.name
        {
            return None;
        }
        if function.body.is_none() {
            // A body-free header has a projection receiver, never a general
            // proof of receiver provenance. Only the registered runtime
            // operation can recover the origins stored in its slots.
            // Keep the ordinary declared_receiver boundary intact.
            if operation != IndexedListOperation::Remove || function.span.is_empty() {
                return None;
            }
            let inner = self.type_registry.projection_receiver(site)?;
            let (owner, [element]) = self.conversion_nominal_head(inner)? else { return None };
            if owner.rsplit_once('.')?.0 != module.as_str()
                || self.declared_runtime_storage_carrier(&owner) != Some(WellKnownType::List)
            {
                return None;
            }
            let metadata = self.core_metadata.as_deref()?;
            let key = verum_common::qualified_name::qualify_module_name(&owner, method.as_str());
            let descriptor = metadata.get_function(key.as_str())?;
            if metadata.version() != crate::core_metadata::CORE_METADATA_VERSION
                || descriptor.name.as_str().rsplit('.').next() != Some(method.as_str())
                || descriptor.intrinsic_id.is_some() || descriptor.is_const
                || descriptor.source_signature.as_deref() != Some(&**function)
                || descriptor.origin_module_path.as_ref().unwrap_or(&descriptor.module_path) != module
                || Self::metadata_declaring_key(Self::metadata_function_owner(descriptor, metadata)?) != owner
            {
                return None;
            }
            let mut found = false;
            for (position, source) in metadata.get_inherent_implementations(owner.as_str())?.iter().enumerate() {
                if source.origin_module() != module.as_str() { continue; }
                let declaration = source.declaration_ref().ok()?;
                for item in &declaration.items {
                    let verum_ast::decl::ImplItemKind::Function(candidate) = &item.kind else { continue };
                    if candidate.span != function.span { continue; }
                    if found || !self.cfg_evaluator.should_include(&item.attributes) || candidate != &**function
                        || !self.metadata_inherent_receipts.contains(&(owner.clone(), position))
                        || IndexedListOperation::declaration(module, declaration, candidate) != Some(operation)
                    {
                        return None;
                    }
                    found = true;
                }
            }
            return found.then(|| (operation, element.clone()));
        }
        let source = self.selected_callable_source(site, module, function)?;
        let ItemKind::Impl(owner) = &source.source.module().items[source.item].kind else {
            return None;
        };
        let Type::Reference { mutable: true, inner } = self.type_registry.declared_receiver(site)?
        else { return None };
        (IndexedListOperation::declaration(module, owner, function) == Some(operation))
            .then_some((operation, self.declared_list_element(inner)?))
    }

    /// Resolve in the checker's call-site environment before traversing a
    /// provider's body. Generated declarations can share names and spans.
    pub(super) fn selected_callable_source(
        &self,
        span: Span,
        owner: &Text,
        selected: &FunctionDecl,
    ) -> Option<SourceFunction> {
        self.selected_callable_source_in(span, owner, selected, None, None)
    }

    fn selected_callable_source_in(
        &self,
        span: Span,
        owner: &Text,
        selected: &FunctionDecl,
        matcher: Option<&crate::unify::Unifier>,
        consumed_receiver: Option<&Type>,
    ) -> Option<SourceFunction> {
        use verum_ast::decl::{ImplItemKind, ImplKind};
        let source = self.callable_source_module(owner)?;
        let mut found = None;
        for (item, entry) in source.module().items.iter().enumerate() {
            if !self.cfg_evaluator.should_include_item(entry) {
                continue;
            }
            match &entry.kind {
                ItemKind::Function(function)
                    if std::ptr::eq(function, selected)
                        || (function.span == selected.span && function == selected) =>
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
                            && (std::ptr::eq(function, selected)
                                || (function.span == selected.span && function == selected))
                            && self.cfg_evaluator.should_include(&entry.attributes)
                        {
                            if !matches!(implementation.kind, ImplKind::Inherent(_))
                                && !self.selected_protocol_implementation(span, owner, implementation, &function.name.name, matcher, consumed_receiver)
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

    pub(in crate::infer) fn protocol_dispatch_type_is_known(&self, ty: &Type) -> bool {
        !ty.contains_type(|part| matches!(part,
            Type::Unknown | Type::Var(_) | Type::RecordField { .. } | Type::Array { size: None, .. }
            | Type::Meta { value: crate::ty::ValueTerm::Parameter(_) | crate::ty::ValueTerm::Inference(_), .. }
        )) && !self.contains_unresolved_projection(ty)
    }

    fn selected_protocol_implementation(
        &self,
        span: Span,
        owner: &Text,
        source: &verum_ast::decl::ImplDecl,
        method: &Text,
        matcher: Option<&crate::unify::Unifier>,
        consumed_receiver: Option<&Type>,
    ) -> bool {
        let actual = if let Some(owned) = consumed_receiver {
            owned
        } else if let Some(Type::Reference { inner, .. }) = self.type_registry.declared_receiver(span) {
            inner
        } else {
            return false;
        };
        let receiver = self.unifier.apply(actual);
        let receiver = match matcher {
            Some(matcher) => matcher.apply(&receiver),
            None => receiver,
        };
        let receiver = self.unifier.normalize_aliases(&receiver);
        let protocols = self.protocol_checker.read();
        let Ok(Some(selected)) = protocols.source_impl(owner, source) else { return false };
        // An open receiver can acquire further applicable implementations after
        // substitution. For a closed receiver, use ordinary dispatch below: it
        // instantiates the implementation and proves its where clauses.
        if matches!(receiver, Type::DynProtocol { .. } | Type::Exists { .. })
            || !self.protocol_dispatch_type_is_known(&receiver)
        {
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
