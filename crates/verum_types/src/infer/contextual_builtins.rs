//! Context can select a builtin's result type, but cannot supply the value
//! that introduces an indexed Glue. Check inferred contextual results at
//! declaration sites and preserve witness obligations across generic calls.
use super::super::{
    MAX_INFERENCE_DEPTH, TypeChecker,
    callable_properties::MAX_SOURCE_CALL_STEPS,
    source_type_registration::{DeferredForwardGlueTransfer, PendingGenericGlueTransfer},
};
use crate::context::InstantiatedScheme;
use crate::{Result, Type, TypeError, TypeVar};
use std::ops::ControlFlow::{Break, Continue};
use verum_ast::Span;
use verum_common::{List, Map, Set, Text};

struct ContextualCheckOutcome {
    unresolved: bool,
    saw_deferred_rigid: bool,
}

impl TypeChecker {
    pub(super) fn check_contextual_builtin_results(&mut self, start: usize) -> Result<()> {
        let mut unresolved = List::new();
        let mut saw_deferred_rigid = false;
        let entries: List<_> = self
            .source_type_registration
            .pending_contextual_results
            .iter()
            .skip(start)
            .copied()
            .collect();
        for entry in entries {
            let result = self.unifier.try_apply(&Type::Var(entry.slot), entry.span)?;
            let outcome = self.check_contextual_result(result, entry.span, entry.defer_rigid)?;
            if outcome.saw_deferred_rigid {
                saw_deferred_rigid = true;
            }
            if outcome.unresolved {
                // A standalone statement can leave a local slot open. Its next
                // checked use may select the actual type in a later statement.
                unresolved.push(entry);
            }
        }
        if saw_deferred_rigid
            && let Some(owner) = self.source_type_registration.current_contextual_owner
        {
            self.source_type_registration
                .deferred_transport_spans
                .insert(owner);
        }
        self.source_type_registration
            .pending_contextual_results
            .truncate(start);
        self.source_type_registration
            .pending_contextual_results
            .extend(unresolved);
        Ok(())
    }

    /// Record a generic instantiation whose return type unconditionally exposes
    /// a quantified type variable that never appears in any input parameter.
    pub(super) fn record_generic_glue_transfer(
        &mut self,
        instance: &InstantiatedScheme,
        span: Span,
    ) {
        if instance.fresh_vars.is_empty() {
            return;
        }
        let Type::Function {
            params,
            return_type,
            ..
        } = &instance.ty
        else {
            return;
        };
        let normalized_ret = self.unifier.normalize_aliases(return_type);
        if matches!(normalized_ret, Type::Never) {
            return;
        }
        // Lawful uninhabited elimination (e.g. `Void -> A`, `! -> A`) can
        // produce any result type without fabricating a runtime witness.
        for param in params {
            if self.is_uninhabited_input(param) {
                return;
            }
        }
        let mut input_vars: Set<TypeVar> = Set::new();
        for param in params {
            // Free-variable collection includes the types in equality
            // endpoints. Those are needed for substitution, but a path
            // between A and B in Type does not store an inhabitant of B.
            // Walk the carrier (including nested paths), not its indices.
            // Fresh scheme variables are disjoint from nested binders.
            param.find_type::<()>(|ty| {
                if let Type::Var(var) = ty {
                    input_vars.insert(*var);
                }
                Continue(!matches!(ty, Type::Neutral(_) | Type::Meta { .. }))
            });
        }
        let mut output_vars = List::new();
        self.collect_unconditional_output_vars(return_type, &mut output_vars);
        let untransferred: List<TypeVar> = output_vars
            .into_iter()
            .filter(|var| instance.fresh_vars.contains(var) && !input_vars.contains(var))
            .collect();
        if untransferred.is_empty() {
            return;
        }
        self.source_type_registration
            .pending_generic_glue_transfers
            .push(PendingGenericGlueTransfer {
                source_body_span: instance.source_body_span,
                untransferred_vars: untransferred,
                span,
            });
    }

    pub(super) fn check_generic_glue_transfers(&mut self, start: usize) -> Result<()> {
        let entries: List<_> = self
            .source_type_registration
            .pending_generic_glue_transfers
            .iter()
            .skip(start)
            .cloned()
            .collect();
        self.source_type_registration
            .pending_generic_glue_transfers
            .truncate(start);
        let owner = self.source_type_registration.current_contextual_owner;
        for entry in entries {
            if let Some(body_span) = entry.source_body_span {
                if !self
                    .source_type_registration
                    .checked_contextual_bodies
                    .contains(&body_span)
                {
                    let mut actual_types = List::new();
                    for var in &entry.untransferred_vars {
                        actual_types.push(self.unifier.try_apply(&Type::Var(*var), entry.span)?);
                    }
                    self.source_type_registration
                        .deferred_forward_glue_transfers
                        .entry(body_span)
                        .or_default()
                        .push(DeferredForwardGlueTransfer {
                            actual_types,
                            caller_span: owner,
                            span: entry.span,
                        });
                    continue;
                }
                if !self
                    .source_type_registration
                    .deferred_transport_spans
                    .contains(&body_span)
                {
                    continue;
                }
            }
            for var in &entry.untransferred_vars {
                let actual = self.unifier.try_apply(&Type::Var(*var), entry.span)?;
                let outcome = self.check_contextual_result(actual, entry.span, true)?;
                if outcome.saw_deferred_rigid
                    && let Some(caller) = owner
                {
                    self.source_type_registration
                        .deferred_transport_spans
                        .insert(caller);
                }
            }
        }
        Ok(())
    }

    /// Complete contextual checks for a source function body and validate any
    /// forward calls that targeted it before its body was inspected.
    pub(in crate::infer) fn finish_contextual_function_body(&mut self, body_span: Span) {
        self.source_type_registration
            .checked_contextual_bodies
            .insert(body_span);
        let mut worklist = List::from_single(body_span);
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        while let Some(callee) = worklist.pop() {
            let Some(left) = remaining.checked_sub(1) else {
                break;
            };
            remaining = left;
            let Some(deferred) = self
                .source_type_registration
                .deferred_forward_glue_transfers
                .remove(&callee)
            else {
                continue;
            };
            if !self
                .source_type_registration
                .deferred_transport_spans
                .contains(&callee)
            {
                continue;
            }
            for call in deferred {
                for actual in call.actual_types {
                    match self.check_contextual_result(actual, call.span, true) {
                        Ok(outcome) => {
                            if outcome.saw_deferred_rigid
                                && let Some(caller) = call.caller_span
                                && self
                                    .source_type_registration
                                    .deferred_transport_spans
                                    .insert(caller)
                            {
                                worklist.push(caller);
                            }
                        }
                        Err(error) => {
                            self.deferred_soundness_errors.push(error);
                        }
                    }
                }
            }
        }
    }

    fn is_uninhabited_input(&self, param: &Type) -> bool {
        let normalized = self.unifier.normalize_aliases(&self.unifier.apply(param));
        if matches!(normalized, Type::Never) {
            return true;
        }
        if let Some((name, _)) = self.conversion_nominal_head(&normalized)
            && self.unifier.declared_variant_template(&name).is_some()
            && let Ok(Type::Variant(variants)) = self.expand_generic_to_variant(&normalized)
        {
            return variants.is_empty();
        }
        false
    }

    fn collect_unconditional_output_vars(&self, root: &Type, out: &mut List<TypeVar>) {
        let mut pending = List::from_single((root.clone(), 0u32));
        let mut visited: Map<Text, List<Type>> = Map::new();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        while let Some((ty, depth)) = pending.pop() {
            if depth > MAX_INFERENCE_DEPTH {
                return;
            }
            let Some(left) = remaining.checked_sub(1) else {
                return;
            };
            remaining = left;
            match &ty {
                Type::Var(var) => {
                    if !out.contains(var) {
                        out.push(*var);
                    }
                }
                Type::Tuple(elements) => {
                    for element in elements {
                        pending.push((element.clone(), depth + 1));
                    }
                }
                Type::Array { element, size }
                    if !matches!(size, Some(crate::ty::ArrayLength::Known(0))) =>
                {
                    pending.push(((**element).clone(), depth + 1));
                }
                Type::Reference { inner, .. } | Type::CheckedReference { inner, .. } => {
                    pending.push(((**inner).clone(), depth + 1));
                }
                Type::Function { return_type, .. } | Type::Pi { return_type, .. } => {
                    pending.push(((**return_type).clone(), depth + 1));
                }
                Type::PathType { .. }
                | Type::Eq { .. }
                | Type::Neutral(_)
                | Type::Meta { .. }
                | Type::Variant(_)
                | Type::UnsafeReference { .. }
                | Type::Pointer { .. }
                | Type::Never => {}
                _ => {
                    let Some((name, args)) = self.conversion_nominal_head(&ty) else {
                        continue;
                    };
                    let seen = visited.entry(name.clone()).or_default();
                    if seen.contains(&ty) {
                        continue;
                    }
                    seen.push(ty.clone());
                    if let Some(target) = self.ctx.type_aliases.get(&name) {
                        pending.push((
                            self.substitute_with_params(name.as_str(), target, args),
                            depth + 1,
                        ));
                    } else if let Some(fields) = self.resolve_to_record_type(&ty) {
                        pending.extend(fields.into_values().map(|field| (field, depth + 1)));
                    }
                }
            }
        }
    }

    fn check_contextual_result(
        &self,
        result: Type,
        span: Span,
        defer_rigid: bool,
    ) -> Result<ContextualCheckOutcome> {
        let limit = || TypeError::InvalidCubicalDeclaration {
            message: "contextual builtin result exceeded the type traversal limit".into(),
            span,
        };
        let mut pending = List::from_single((result, 0u32));
        let mut visited: Map<Text, List<Type>> = Map::new();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let mut unresolved = false;
        let mut saw_deferred_rigid = false;
        while let Some((root, depth)) = pending.pop() {
            if depth > MAX_INFERENCE_DEPTH {
                return Err(limit());
            }
            let failure = root.find_type(|ty| {
                let Some(left) = remaining.checked_sub(1) else {
                    return Break(limit());
                };
                remaining = left;
                if Self::glue_signature(ty).is_some() {
                    return Break(TypeError::InvalidCubicalDeclaration {
                        message: "a contextual builtin result cannot supply a checked Glue witness"
                            .into(),
                        span,
                    });
                }
                match ty {
                    Type::Var(var) if self.unifier.is_rigid(*var) => {
                        if defer_rigid {
                            saw_deferred_rigid = true;
                            return Continue(false);
                        }
                        return Break(TypeError::InvalidCubicalDeclaration {
                            message: "a contextual builtin result cannot supply a checked Glue witness through an unconstrained generic parameter"
                                .into(),
                            span,
                        });
                    }
                    Type::Generic { name, args }
                        if args.is_empty() && self.lookup_decl_param(name).is_some() =>
                    {
                        if defer_rigid {
                            saw_deferred_rigid = true;
                            return Continue(false);
                        }
                        return Break(TypeError::InvalidCubicalDeclaration {
                            message: "a contextual builtin result cannot supply a checked Glue witness through an unconstrained generic parameter"
                                .into(),
                            span,
                        });
                    }
                    Type::Var(_) => unresolved = true,
                    // A proof over an existing value and an input supplied by
                    // the caller do not introduce the types they mention.
                    Type::PathType { .. }
                    | Type::Eq { .. }
                    | Type::Neutral(_)
                    | Type::Meta { .. } => return Continue(false),
                    Type::Function { return_type, .. } | Type::Pi { return_type, .. } => {
                        pending.push(((**return_type).clone(), depth + 1));
                        return Continue(false);
                    }
                    _ => {}
                }
                let Some((name, args)) = self.conversion_nominal_head(ty) else {
                    return Continue(true);
                };
                // A recursive declaration can grow its arguments at every
                // instantiation. Charge their size before cloning or expanding
                // them. An argument alone does not provide a stored witness.
                for arg in args {
                    if arg
                        .find_type(|_| {
                            let Some(left) = remaining.checked_sub(1) else {
                                return Break(());
                            };
                            remaining = left;
                            Continue(true)
                        })
                        .is_some()
                    {
                        return Break(limit());
                    }
                }
                let seen = visited.entry(name.clone()).or_default();
                if seen.contains(ty) {
                    return Continue(false);
                }
                seen.push(ty.clone());
                // Resolve the selected declaration, including records with no
                // generic parameters whose fields still contain indexed data.
                if let Some(target) = self.ctx.type_aliases.get(&name) {
                    pending.push((
                        self.substitute_with_params(name.as_str(), target, args),
                        depth + 1,
                    ));
                    return Continue(false);
                }
                if let Some(fields) = self.resolve_to_record_type(ty) {
                    pending.extend(fields.into_values().map(|field| (field, depth + 1)));
                    return Continue(false);
                }
                if self.unifier.declared_variant_template(&name).is_some() {
                    match self.expand_generic_to_variant(ty) {
                        Ok(variant @ Type::Variant(_)) => {
                            pending.push((variant, depth + 1));
                            return Continue(false);
                        }
                        Err(error) => return Break(error),
                        _ => {}
                    }
                }
                Continue(true)
            });
            if let Some(error) = failure {
                return Err(error);
            }
        }
        Ok(ContextualCheckOutcome {
            unresolved,
            saw_deferred_rigid,
        })
    }
}
