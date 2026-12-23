//! Instantiation and discharge of declaration-owned call obligations.

use super::TypeChecker;
use crate::context::{InstantiatedScheme, TypeEquality, TypeScheme};
use crate::protocol::{ProtocolBound, WhereClause};
use crate::ty::{Substitution, Type, TypeVar};
use crate::{Result, TypeError};
use verum_ast::Span;
use verum_common::{List, Map, Text, ToText};

#[path = "concrete_callable_inputs.rs"]
mod concrete_callable_inputs;
#[path = "contextual_builtins.rs"]
mod contextual_builtins;

pub(super) struct PendingValueObligation {
    /// Exact fresh slots of this selected declaration instantiation.
    inference_variables: List<TypeVar>,
    value_parameters: List<Type>,
    type_bounds: Map<TypeVar, List<Type>>,
    protocol_bounds: Map<TypeVar, List<ProtocolBound>>,
    where_clauses: List<WhereClause>,
    type_equalities: List<TypeEquality>,
    nominal_applications: List<crate::context::NominalApplication>,
    referent_overwrites: List<crate::context::ReferentOverwrite>,
    receiver_results: List<crate::context::ReceiverResultRequirement>,
    callable_results: List<crate::context::CallableResultRequirement>,
    forwarded_result: Option<(Text, verum_common::Shared<verum_ast::FunctionDecl>, Type, bool)>,
    span: Span,
}

pub(super) struct CallProjectionScope<'a> {
    pub declaration: &'a [WhereClause],
    /// At proof boundaries, an unresolved family must still denote the same
    /// declaring protocol after substitution into the caller.
    pub caller: Option<&'a [WhereClause]>,
    pub arguments: &'a Substitution,
    pub span: Span,
}

pub(super) fn declaration_premises(
    bounds: &Map<TypeVar, List<ProtocolBound>>,
    clauses: &[WhereClause],
) -> List<WhereClause> {
    bounds.iter()
        .map(|(variable, bounds)| WhereClause { ty: Type::Var(*variable), bounds: bounds.clone() })
        .chain(clauses.iter().cloned())
        .collect()
}

impl TypeChecker {
    pub(super) fn required_callable_inputs(&self, call: Span, callee: Span) -> List<verum_ast::ty::CallableResultInput> {
        self.pending_value_obligations.iter()
            .filter(|entry| entry.span == call || entry.span == callee)
            .flat_map(|entry| &entry.callable_results)
            .filter_map(|requirement| requirement.condition.source.clone())
            .collect()
    }

    pub(super) fn may_forward_callable_inputs(&self, call: Span, callee: Span) -> bool {
        self.pending_value_obligations.iter().any(|entry| (entry.span == call || entry.span == callee)
            && entry.forwarded_result.as_ref().is_some_and(|(_, source, _, static_member)|
                !*static_member && (verum_ast::source_signature::needs_checked_callable_results(source)
                    || !verum_ast::source_signature::borrowed_callback_parameters(source).is_empty())))
    }

    /// The signature and its premises form one declaration-owned object.
    /// Select projection owners in that object before applying call arguments.
    pub(super) fn resolve_call_output(
        &self,
        ty: &Type,
        bounds: &Map<TypeVar, List<ProtocolBound>>,
        clauses: &[WhereClause],
        arguments: &Substitution,
        span: Span,
    ) -> Result<Type> {
        let mut assumptions = declaration_premises(bounds, clauses);
        // Captured generic function values retain the same fresh declaration
        // variables in their pending obligations and their callable signature.
        let variables = ty.free_vars();
        if !variables.is_empty() {
            for pending in &self.pending_value_obligations {
                assumptions.extend(pending.protocol_bounds.iter()
                    .filter(|(variable, _)| variables.contains(variable))
                    .map(|(variable, bounds)| WhereClause {
                        ty: Type::Var(*variable), bounds: bounds.clone(),
                    }));
                assumptions.extend(pending.where_clauses.iter()
                    .filter(|clause| clause.ty.free_vars().iter().any(|v| variables.contains(v)))
                    .cloned());
            }
        }
        self.resolve_call_output_projections(ty, &CallProjectionScope { declaration: &assumptions, arguments, caller: None, span })
    }

    /// Only declaration premises and rigid caller binders can witness a
    /// universally quantified call. Callee inference variables add no evidence.
    pub(super) fn caller_protocol_premises(&self) -> List<WhereClause> {
        let mut caller = self.source_type_registration.projection_assumptions.clone();
        for (variable, bounds) in &self.type_var_bounds {
            if self.unifier.is_rigid(*variable) {
                let premise = WhereClause { ty: Type::Var(*variable), bounds: bounds.clone() };
                if !caller.contains(&premise) { caller.push(premise); }
            }
        }
        caller.into()
    }

    /// Both method selection and inspection of a selected implementation must
    /// use the caller's instantiated premises, including rigid callable bounds.
    pub(super) fn method_dispatch_premises(
        &self, span: Span,
    ) -> Result<(List<WhereClause>, Map<TypeVar, Type>)> {
        let substitution = self.unifier.save_substitution();
        let bind_error = |message| TypeError::UniverseBinding { message, span };
        let protocols = self.caller_protocol_premises().iter()
            .map(|clause| clause.try_apply_subst(&substitution).map_err(bind_error))
            .collect::<Result<_>>()?;
        let callables = self.unifier.rigid_callable_bounds()
            .map(|(variable, contract)| Ok((variable, contract.try_apply_subst(&substitution).map_err(bind_error)?)))
            .collect::<Result<_>>()?;
        Ok((protocols, callables))
    }

    pub(super) fn check_callable_contexts(
        &self, contexts: &crate::di::requirement::ContextExpr, span: Span,
    ) -> Result<()> {
        use crate::context_check::{ContextRequirement, ContextSet};
        let mut required = ContextSet::new();
        for context in contexts.iter().filter(|context| !context.is_negative) {
            required.add(ContextRequirement::new(context.name.clone(), span));
        }
        self.context_checker.check_context_satisfaction(
            &required, &self.current_function_contexts.clone().unwrap_or_default(), span,
        )?;

        // A callee requiring an unqualified context receives its entire
        // interface. The operation's spelling cannot narrow that contract.
        for context in required.iter() {
            self.context_checker.check_call_authority(&context.name, span)?;
        }
        Ok(())
    }

    /// Retain construction, storage and callback result obligations until contextual inference completes.
    pub(super) fn retain_instance_domains(
        &mut self,
        parameters: List<Type>,
        nominal_applications: List<crate::context::NominalApplication>,
        referent_overwrites: List<crate::context::ReferentOverwrite>,
        callable_results: List<crate::context::CallableResultRequirement>,
        receiver_results: List<crate::context::ReceiverResultRequirement>,
        span: Span,
    ) -> Result<()> {
        if parameters.is_empty() && nominal_applications.is_empty() && referent_overwrites.is_empty() && callable_results.is_empty() && receiver_results.is_empty() { return Ok(()); }
        if self.value_obligation_scope_depth == 0 {
            return Err(TypeError::UniverseBinding { message: "domain checking requires an inference obligation scope".into(), span });
        }
        self.pending_value_obligations.push(PendingValueObligation {
            inference_variables: List::new(),
            value_parameters: parameters, type_bounds: Map::new(), protocol_bounds: Map::new(),
            where_clauses: List::new(), type_equalities: List::new(), nominal_applications, referent_overwrites, receiver_results, callable_results, forwarded_result: None, span,
        });
        Ok(())
    }

    /// Nested entry points reuse a frame; a named function owns a fresh one.
    /// Restore the parent even when inference or obligation checking fails.
    pub(super) fn with_value_obligation_scope<T>(
        &mut self,
        force_nested: bool,
        infer: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        if !force_nested && self.value_obligation_scope_depth != 0 {
            return infer(self);
        }
        let previous_depth = self.value_obligation_scope_depth;
        let depth = previous_depth
            .checked_add(1)
            .ok_or_else(|| TypeError::Other("value-obligation scope depth exhausted".into()))?;
        let parent = std::mem::take(&mut self.pending_value_obligations);
        let transfers = std::mem::take(&mut self.source_type_registration.pending_scalar_calls);
        // A named body owns only its own slots. Separate standalone
        // statements can constrain the same earlier, still-open local.
        let prior_results = self.source_type_registration.pending_contextual_results.len();
        let first_result = if force_nested { prior_results } else { 0 };
        let prior_transfers = self.source_type_registration.pending_generic_glue_transfers.len();
        let first_transfer = if force_nested { prior_transfers } else { 0 };
        self.value_obligation_scope_depth = depth;
        let result = infer(self).and_then(|value| {
            self.discharge_value_obligations()?;
            self.check_scalar_transfers()?;
            if self.source_type_registration.pending_contextual_results.len() > first_result {
                self.check_contextual_builtin_results(first_result)?;
            }
            if self.source_type_registration.pending_generic_glue_transfers.len() > first_transfer {
                self.check_generic_glue_transfers(first_transfer)?;
            }
            Ok(value)
        });
        if force_nested || result.is_err() {
            self.source_type_registration.pending_contextual_results.truncate(prior_results);
            self.source_type_registration.pending_generic_glue_transfers.truncate(prior_transfers);
        }
        self.source_type_registration.pending_scalar_calls = transfers;
        self.pending_value_obligations = parent;
        self.value_obligation_scope_depth = previous_depth;
        result
    }

    /// Instantiate a value once, retaining its obligations until the
    /// surrounding inference frame has constrained its arguments and result.
    pub(super) fn instantiate_value_scheme(
        &mut self,
        scheme: &TypeScheme,
        span: Span,
    ) -> Result<Type> {
        let mut instance = self.instantiate_value_instance(scheme, span)?;
        self.check_named_callable_contract(scheme, span, &mut instance, None)?;
        Ok(instance.ty)
    }

    /// A closed function annotation fixes the arguments of the named
    /// initializer. Keep its result derivation without re-generalizing that
    /// annotation. The value expression already admitted the actual bounds.
    pub(super) fn monomorphic_source_alias(
        &self,
        source: &TypeScheme,
        annotation: &Type,
        span: Span,
    ) -> Option<TypeScheme> {
        let constructor = source.is_constructor_callable();
        if source.callable_source.as_ref().map_or(!constructor, |declaration| declaration.1.is_method())
            || source.impl_self_type.is_some()
            || !self.protocol_dispatch_type_is_known(annotation)
        {
            return None;
        }
        let Type::Function { params, return_type, contexts, type_params, .. } = annotation else {
            return None;
        };
        let Type::Function { params: inputs, return_type: output, contexts: required, .. } =
            source.try_instantiate().ok()?.ty else {
                return None;
            };
        if !type_params.is_empty() || inputs.len() != params.len() || &required != contexts {
            return None;
        }
        let mut inputs = inputs;
        let mut selected = constructor.then(|| params.clone());
        if let Some(selected) = &mut selected {
            for slot in inputs.iter_mut().chain(selected.iter_mut()) {
                self.expand_callable_reference_alias(slot);
            }
        }
        let params = selected.as_ref().unwrap_or(params);
        let operands = inputs.iter().zip(params).map(|(input, chosen)| {
            // The selected constructor can accept a checked reference in
            // a managed slot of identical permission. The alias retains
            // its narrower domain and the original storage obligation.
            // Compare the complete pointee types under the same matcher
            // as the result; never relax a result or nested reference.
            if constructor
                && let (Type::Reference { mutable: a, inner: slot },
                        Type::CheckedReference { mutable: b, inner: provided }) = (input, chosen)
                && a == b
            {
                return (slot.as_ref(), provided.as_ref());
            }
            (input, chosen)
        });
        let types = operands.chain(std::iter::once((output.as_ref(), return_type.as_ref())));
        let mut matcher = crate::unify::Unifier::new();
        for (input, chosen) in types.clone() {
            matcher.unify(input, chosen, span).ok()?;
        }
        if !types.into_iter().all(|(input, chosen)| {
            let matched = matcher.apply(input);
            // Constructor schemes store a fully qualified owner in one
            // identifier. An annotation can use several segments and its
            // own spans. Compare the complete resolved heads and arguments,
            // retaining reference tier and mutability. Unification or a
            // matching case name alone cannot establish this identity.
            matched == *chosen
                || constructor && self.protocol_checker.read().resolved_heads_equal(&matched, chosen)
        }) {
            return None;
        }
        let mut alias = TypeScheme::mono(annotation.clone());
        alias.callable_source = source.callable_source.clone();
        if constructor {
            // The checked closed inputs and exact result retain their owner
            // even though the annotation fixes a fresh callable scheme.
            alias.value_declaration = source.value_declaration.clone();
        }
        alias.returned_value = source.returned_value.clone();
        Some(alias)
    }

    /// An unannotated immutable alias retains the complete declaration
    /// scheme. Its initializer's provisional instantiation is discarded.
    /// Check the receiver on each actual instantiation of the alias.
    pub(super) fn retain_polymorphic_alias_receiver_results(
        &mut self,
        scheme: &TypeScheme,
        initializer: Span,
    ) {
        let Some((owner, function)) = &scheme.callable_source else {
            return;
        };
        if scheme.vars.is_empty() {
            return;
        }
        for obligation in self
            .pending_value_obligations
            .iter_mut()
            .filter(|entry| entry.span == initializer && !entry.inference_variables.is_empty())
        {
            obligation.receiver_results.retain(|pending| {
                !scheme.receiver_results.iter().any(|retained| {
                    retained.binding == pending.binding
                        && retained.consuming_arguments == pending.consuming_arguments
                        && retained.protocol == pending.protocol
                        && retained.method == pending.method
                })
            });
            obligation.callable_results.retain(|pending| {
                !scheme.callable_results.iter().any(|retained| retained.condition == pending.condition)
            });
            if obligation
                .forwarded_result
                .as_ref()
                .is_some_and(|(source_owner, source, _, static_member)| {
                    !*static_member && source_owner == owner
                        && source.span == function.span
                        && source.name == function.name
                })
            {
                obligation.forwarded_result = None;
            }
        }
    }

    pub(super) fn instantiate_value_instance(
        &mut self,
        scheme: &TypeScheme,
        span: Span,
    ) -> Result<InstantiatedScheme> {
        self.check_value_declaration_visibility(scheme, span)?;
        let instance = scheme
            .try_instantiate()
            .map_err(|message| TypeError::UniverseBinding { message, span })?;
        self.retain_value_instance_obligations(&instance, span)?;
        Ok(instance)
    }

    pub(super) fn check_value_declaration_visibility(&self, scheme: &TypeScheme, span: Span) -> Result<()> {
        if let Some(declaration) = &scheme.value_declaration {
            self.check_declared_member_visibility(
                &declaration.owner, &declaration.name,
                &Some(declaration.visibility.clone()), span, || None,
            )?;
            if let Some(crate::context::ConstructorIdentity::Case(owner)) = &declaration.constructor {
                self.check_variant_construction_visibility(
                    &Type::Named { path: Self::text_to_path(owner), args: List::new() },
                    declaration.name.as_str(), span,
                )?;
            }
        }
        Ok(())
    }

    /// A selected method candidate retains the same fresh signature and
    /// requirements that participated in overload resolution.
    pub(super) fn retain_value_instance_obligations(
        &mut self,
        instance: &InstantiatedScheme,
        span: Span,
    ) -> Result<()> {
        self.record_generic_glue_transfer(instance, span);
        if !instance.type_bounds.is_empty()
            || !instance.protocol_bounds.is_empty()
            || !instance.where_clauses.is_empty()
            || !instance.type_equalities.is_empty()
            || !instance.nominal_applications.is_empty()
            || !instance.receiver_results.is_empty()
            || !instance.callable_results.is_empty()
            || !instance.referent_overwrites.is_empty()
            || instance.result_forwarder.is_some()
            || !instance.value_parameters.is_empty()
        {
            if self.value_obligation_scope_depth == 0 {
                return Err(TypeError::UniverseBinding {
                    message: "bounded value instantiation requires an inference obligation scope"
                        .into(),
                    span,
                });
            }
            for (var, bounds) in &instance.type_bounds {
                for bound in bounds {
                    self.register_type_var_type_bound(*var, bound.clone());
                }
            }
            self.pending_value_obligations.push(PendingValueObligation {
                inference_variables: instance.fresh_vars.clone(),
                value_parameters: instance.value_parameters.clone(),
                type_bounds: instance.type_bounds.clone(),
                protocol_bounds: instance.protocol_bounds.clone(),
                where_clauses: instance.where_clauses.clone(),
                type_equalities: instance.type_equalities.clone(),
                nominal_applications: instance.nominal_applications.clone(),
                referent_overwrites: instance.referent_overwrites.clone(),
                receiver_results: instance.receiver_results.clone(),
                callable_results: instance.callable_results.clone(),
                forwarded_result: instance.result_forwarder.as_ref().map(|(owner, declaration)|
                    (owner.clone(), declaration.clone(), instance.ty.clone(), instance.impl_self_type.is_some())),
                span,
            });
        }
        Ok(())
    }

    /// Use only the selected callable's fresh slots. A same-named binder or
    /// another pending value cannot supply this call's expected argument type.
    pub(super) fn seed_pending_call_equalities(&mut self, callable: &Type, span: Span) -> Result<()> {
        let variables = callable.free_vars();
        let selected: List<_> = self.pending_value_obligations.iter()
            .filter(|pending| !pending.type_equalities.is_empty()
                && pending.inference_variables.iter().any(|variable| variables.contains(variable)))
            .map(|pending| (pending.type_equalities.clone(), pending.inference_variables.clone()))
            .collect();
        for (equalities, variables) in selected {
            self.seed_call_type_equalities(&equalities, &variables, span)?;
        }
        Ok(())
    }

    pub(super) fn discharge_value_obligations(&mut self) -> Result<()> {
        // Resolution may lazily check another declaration. Its forced frame
        // is isolated; any obligations added to this frame must also be checked.
        while !self.pending_value_obligations.is_empty() {
            let pending = std::mem::take(&mut self.pending_value_obligations);
            for obligation in pending {
                for parameter in &obligation.value_parameters {
                    let argument = self.unifier.try_apply(parameter, obligation.span)?;
                    // Instantiate the domain, keeping the declaration's own
                    // predicate. Substituting the entire binder here would
                    // let the supplied argument certify its own obligation.
                    let mut required = parameter.clone();
                    let Type::Meta { ty: expected_sort, .. } = &mut required else {
                        return Err(TypeError::UniverseBinding { message: "invalid value parameter roster".into(), span: obligation.span });
                    };
                    **expected_sort = self.unifier.try_apply(expected_sort, obligation.span)?;
                    let Type::Meta { ty: actual_sort, value, .. } = &argument else {
                        return Err(TypeError::UniverseBinding { message: "a value parameter was instantiated with a type".into(), span: obligation.span });
                    };
                    let same_carrier = self.types_equivalent(expected_sort.base(), actual_sort.base());
                    if matches!(value, crate::ty::ValueTerm::Inference(_))
                        || !same_carrier || !self.meta_argument_satisfies_domain(&required, &argument) {
                        let reason = if matches!(value, crate::ty::ValueTerm::Inference(_)) {
                            "the value remains unresolved"
                        } else if !same_carrier {
                            "the carrier types differ"
                        } else {
                            "the value does not establish the required domain"
                        };
                        return Err(TypeError::OtherWithCodeSpanned {
                            code: "E405".into(),
                            msg: format!("call value argument does not establish its declared domain: expected {required}, found {argument}; {reason}").into(),
                            span: obligation.span,
                        });
                    }
                }
                self.enforce_call_type_bounds(&obligation.type_bounds, obligation.span)?;
                self.enforce_call_protocol_bounds(&obligation.protocol_bounds, obligation.span)?;
                self.enforce_call_where_clauses(&obligation.where_clauses, &obligation.protocol_bounds, obligation.span)?;
                self.enforce_call_type_equalities(&obligation.type_equalities,
                    &obligation.protocol_bounds, &obligation.where_clauses, obligation.span)?;
                for write in &obligation.referent_overwrites {
                    self.check_instantiated_referent_overwrite(write, obligation.span)?;
                }
                for condition in &obligation.receiver_results {
                    self.prove_receiver_result(condition, obligation.span)?;
                }
                for condition in &obligation.callable_results {
                    self.prove_callable_result(condition, obligation.span)?;
                }
                if let Some((owner, function, signature, static_member)) = &obligation.forwarded_result {
                    self.check_forwarded_consuming_result(owner, function, signature, *static_member, obligation.span)?;
                }
                for application in &obligation.nominal_applications {
                    let arguments: List<_> = application.arguments.iter()
                        .map(|argument| self.unifier.apply(argument)).collect();
                    self.check_nominal_application_bounds(&application.owner, &arguments, obligation.span)?;
                }

            }
        }
        Ok(())
    }

    pub(super) fn instantiate_call_scheme(
        &mut self,
        scheme: &TypeScheme,
        span: Span,
    ) -> Result<InstantiatedScheme> {
        self.check_value_declaration_visibility(scheme, span)?;
        let instance = scheme
            .try_instantiate()
            .map_err(|message| TypeError::UniverseBinding { message, span })?;
        self.record_generic_glue_transfer(&instance, span);
        let needs_call_conditions = !instance.where_clauses.is_empty() || !instance.value_parameters.is_empty()
            || !instance.receiver_results.is_empty()
            || !instance.callable_results.is_empty()
            || !instance.type_equalities.is_empty()
            || !instance.nominal_applications.is_empty()
            || !instance.referent_overwrites.is_empty();
        if needs_call_conditions || instance.result_forwarder.is_some() {
            if self.value_obligation_scope_depth == 0 {
                return Err(TypeError::UniverseBinding {
                    message: "conditional call requires an inference obligation scope".into(),
                    span,
                });
            }
            self.pending_value_obligations.push(PendingValueObligation {
                inference_variables: instance.fresh_vars.clone(),
                value_parameters: instance.value_parameters.clone(),
                type_bounds: Map::new(),
                // Ordinary call inference already checks standalone protocol bounds.
                // A returned-call obligation does not impose them a second time.
                protocol_bounds: if needs_call_conditions { instance.protocol_bounds.clone() } else { Map::new() },
                where_clauses: instance.where_clauses.clone(),
                type_equalities: instance.type_equalities.clone(),
                nominal_applications: instance.nominal_applications.clone(),
                referent_overwrites: instance.referent_overwrites.clone(),
                receiver_results: instance.receiver_results.clone(),
                callable_results: instance.callable_results.clone(),
                forwarded_result: instance.result_forwarder.as_ref().map(|(owner, declaration)|
                    (owner.clone(), declaration.clone(), instance.ty.clone(), instance.impl_self_type.is_some())),
                span,
            });
        }
        // These are hints for checking closures. They do not discharge the
        // obligations, which are checked after all arguments have been inferred.
        for (var, bounds) in &instance.type_bounds {
            for bound in bounds {
                self.register_type_var_type_bound(*var, bound.clone());
            }
        }
        Ok(instance)
    }

    /// Normalize the subject and every family inside the bound under the same
    /// declaration. Substituting first would conflate equal member names.
    fn instantiate_call_clause(&self, clause: &WhereClause, scope: &CallProjectionScope<'_>) -> Result<WhereClause> {
        let mut bounds = clause.bounds.clone();
        for bound in &mut bounds {
            for ty in bound.args.iter_mut().chain(bound.associated_types.values_mut()) {
                *ty = self.resolve_call_output_projections(ty, scope)?;
            }
        }
        Ok(WhereClause { ty: self.resolve_call_output_projections(&clause.ty, scope)?, bounds })
    }

    /// Conditional requirements remain obligations of this call. They
    /// are proved from the caller's declared assumptions and actual impls, not
    /// introduced as new assumptions or attached to every implementation.
    pub(super) fn enforce_call_where_clauses(
        &mut self,
        clauses: &[WhereClause],
        declaration_bounds: &Map<TypeVar, List<ProtocolBound>>,
        span: Span,
    ) -> Result<()> {
        if clauses.is_empty() {
            return Ok(());
        }
        let substitution = self.unifier.save_substitution();
        let caller = self.caller_protocol_premises();
        let caller_scope = CallProjectionScope {
            declaration: &caller,
            caller: Some(&caller),
            arguments: &substitution,
            span,
        };
        let assumptions: List<_> = caller.iter()
            .map(|premise| self.instantiate_call_clause(premise, &caller_scope))
            .collect::<Result<_>>()?;
        let declaration = declaration_premises(declaration_bounds, clauses);
        let required_scope = CallProjectionScope {
            declaration: &declaration,
            caller: Some(&caller),
            arguments: &substitution,
            span,
        };
        let callables = self.unifier.rigid_callable_bounds()
            .map(|(variable, contract)| Ok((variable, self.resolve_call_output_projections(contract, &caller_scope)?)))
            .collect::<Result<Map<_, _>>>()?;
        for clause in clauses {
            let WhereClause { ty: subject, bounds } = self.instantiate_call_clause(clause, &required_scope)?;
            if let Some(owner) = self.get_type_name(&subject) {
                self.ensure_stdlib_type_loaded_transitive(&owner);
            }
            for bound in &bounds {
                self.ensure_stdlib_type_loaded_transitive(&self.path_to_string(&bound.protocol));
            }
            self.prove_associated_bounds(&subject, &bounds, &assumptions, &callables, span)
                .map_err(|reason| TypeError::OtherWithCodeSpanned {
                    code: "E405".into(),
                    msg: format!(
                        "cannot establish call requirement for `{subject}`: {reason}"
                    )
                    .into(),
                    span,
                })?;
        }
        Ok(())
    }

    /// Shared legacy protocol-bound check for calls and value instances.
    /// Inference holes defer checking until their arguments are resolved.
    /// Universally quantified caller variables require declaration evidence.
    pub(super) fn enforce_call_protocol_bounds(
        &mut self,
        protocol_bounds: &Map<TypeVar, List<ProtocolBound>>,
        span: Span,
    ) -> Result<()> {
        for (type_var, bounds) in protocol_bounds {
            let resolved_ty = self.unifier.apply(&Type::Var(*type_var));
            if self.concrete_callable_proves_bounds(&resolved_ty, bounds, span)? {
                continue;
            }
            let variables = resolved_ty.free_vars();
            let universal_receiver = !variables.is_empty()
                && variables.iter().all(|variable| self.unifier.is_rigid(*variable));
            let needs_inference = bounds.iter().any(|bound| {
                bound.args.iter().chain(bound.associated_types.values()).any(|argument| {
                    self.unifier.apply(argument).free_vars().iter()
                        .any(|variable| !self.unifier.is_rigid(*variable))
                })
            });
            // A completed universal goal selects conditional implementations in
            // the caller's proof environment. Inferring its projections without
            // that environment can reject an established caller premise.
            if !universal_receiver || needs_inference {
                self.enforce_protocol_bound_evidence(&resolved_ty, bounds, span)?;
            }
            let substitution = self.unifier.save_substitution();
            let resolved_bounds: List<_> = bounds
                .iter()
                .map(|bound| bound.apply_subst(&substitution))
                .collect();
            let bounds = &resolved_bounds;
            self.check_instantiated_receiver_conditions(&resolved_ty, bounds, span)?;
            if universal_receiver {
                // A universally bound caller chooses its arguments. Check the
                // complete type, including any reference or nominal constructor,
                // before the surrounding function leaves its declaration scope.
                self.enforce_call_where_clauses(
                    &[WhereClause {
                        ty: resolved_ty.clone(),
                        bounds: bounds.clone(),
                    }],
                    &Map::new(), span,
                )?;
                continue;
            }
            // Checking for an inference variable has to look THROUGH reference
            // layers. `&_` is `Reference { inner: Var }`, which is not
            // `Type::Var(_)`, so a top-level-only test let it past and
            // the checker announced that `&_` does not implement `Fn`
            // — a verdict about a type it does not know. Five such
            // diagnostics appeared in `core/math/calculus.vr` the
            // moment `where`-clause bounds started reaching this
            // check, all of them on `&_`, none of them a real
            // conformance gap. Saying "does not implement" about an
            // unknown type is the same error as saying it about a
            // module path nobody recognises: absence of evidence.
            let mut unresolved_core = &resolved_ty;
            loop {
                match unresolved_core {
                    Type::Reference { inner, .. }
                    | Type::CheckedReference { inner, .. }
                    | Type::UnsafeReference { inner, .. }
                    | Type::Pointer { inner, .. }
                    | Type::VolatilePointer { inner, .. }
                    | Type::Ownership { inner, .. } => unresolved_core = inner,
                    _ => break,
                }
            }
            // HKT-BOUND-ASKS-THE-CONSTRUCTOR (T1075).  A bound on
            // `F<_>` resolves to a TYPE CONSTRUCTOR (`Bad`, arity 1),
            // not to an inhabited type.  `check_bounds` keys impls by
            // the WHOLE type, and a constructor's key is `tycon:Bad`,
            // which never equals the key of
            // `implement<T> Mappable for Good<T>` — so it answered
            // "does not implement" for EVERY constructor, the
            // satisfying ones included.  Measured: once the bound was
            // merely recorded, BOTH the valid and the violating call
            // were refused, which is not a bound check.
            //
            // A `F<_>` bound can only ever be about the constructor's
            // NAME, and `type_constructor_implements_protocol` is the
            // authority that compares by name across `TypeConstructor`,
            // `Named` and `Generic` impl heads.  Load first, then ask:
            // a constructor reaching a bound has usually never been a
            // method receiver, so its impls are not registered yet
            // (the receiver-oriented lazy load, T0701).
            if let Type::TypeConstructor { name, .. } = unresolved_core {
                self.ensure_stdlib_type_loaded_transitive(name);
                for b in bounds.iter() {
                    let Some(proto_ident) = b.protocol.as_ident() else {
                        continue;
                    };
                    let proto: Text = proto_ident.as_str().into();
                    self.ensure_stdlib_type_loaded_transitive(&proto);
                    let holds = self
                        .protocol_checker
                        .read()
                        .type_constructor_implements_protocol(name, &proto);
                    if holds != b.is_negative {
                        continue;
                    }
                    let msg = if b.is_negative {
                        format!(
                            "type constructor `{}` must NOT implement `{}` here, but it does",
                            name, proto
                        )
                    } else {
                        format!(
                            "type constructor `{}` does not implement `{}`, required by \
                             this call's bound",
                            name, proto
                        )
                    };
                    self.push_diagnostic_for(TypeError::OtherWithCodeSpanned {
                        code: Text::from("E405"),
                        msg: Text::from(msg),
                        span: span,
                    });
                }
                continue;
            }
            if matches!(unresolved_core, Type::Var(_)) {
                continue;
            }
            // A positive closed goal may already have a witness. A negative
            // one needs all source candidates before it can establish absence.
            if !bounds.iter().any(|bound| bound.is_negative)
                && self.protocol_checker.read().check_bounds(&resolved_ty, bounds).is_ok()
            {
                continue;
            }
            if let Some(name) = self.get_type_name(&resolved_ty) {
                self.ensure_stdlib_type_loaded_transitive(&name);
            }
            let callables = Map::new();
            self.load_protocol_bound_sources(&resolved_ty, bounds, &[], &callables, span)?;
            for bound in bounds {
                let requirement = std::slice::from_ref(bound);
                let protocol = &bound.protocol;
                let checked = self.protocol_checker.read().check_bounds(&resolved_ty, requirement);
                if let Err(error) = checked {
                    use crate::protocol::ProtocolError;
                    let message = match error {
                        ProtocolError::NegativeBoundViolated { protocol, .. } =>
                            format!("type `{resolved_ty}` must NOT implement `{protocol}` here, but it does"),
                        ProtocolError::BoundNotSatisfied { protocol, .. } if bound.is_negative =>
                            format!("cannot establish negative call requirement `{resolved_ty}: !{protocol}`"),
                        ProtocolError::BoundNotSatisfied { protocol, .. } => {
                            // The closed solver decides applicability (including
                            // concrete negation). Report the missing nested premise
                            // when the declaration proof can identify it.
                            let expanded = self.staged_proof_receiver(&resolved_ty, span)?;
                            let environment = self.source_type_registration.proof_environment(&[], &callables);
                            let proof = self.protocol_checker.read().check_universal_bounds_in(
                                expanded.as_ref().unwrap_or(&resolved_ty), requirement, environment,
                            );
                            let mut message = format!("cannot establish call requirement `{resolved_ty}: {protocol}`");
                            if let Err(reason) = proof {
                                message.push_str(": ");
                                message.push_str(&reason);
                            }
                            message
                        }
                        error => format!("cannot establish call requirement `{resolved_ty}: {protocol}`: {error}"),
                    };
                    self.push_diagnostic_for(TypeError::OtherWithCodeSpanned {
                        code: "E405".into(), msg: message.into(), span,
                    });
                }
            }
        }
        Ok(())
    }

    pub(super) fn enforce_call_type_bounds(
        &mut self,
        bounds: &Map<TypeVar, List<Type>>,
        span: Span,
    ) -> Result<()> {
        let saved = self.unifier.save_substitution();
        for (var, obligations) in bounds {
            for obligation in obligations {
                if let Err(error) =
                    self.check_call_type_bound(&Type::Var(*var), obligation, span, 0)
                {
                    self.unifier.restore_substitution(saved);
                    return Err(error);
                }
            }
        }
        Ok(())
    }

    /// Check only the declared callable contract. Parameter and result value
    /// conversions belong to the surrounding relation; this judgment cannot
    /// authorize a structural coercion or infer a missing body footprint.
    pub(super) fn check_callable_header(
        &self,
        actual: &Type,
        bound: &Type,
        span: Span,
    ) -> Result<()> {
        if !self.subtyping.callable_header_is_subtype(actual, bound) {
            return Err(TypeError::Mismatch {
                expected: bound.diagnostic_text(),
                actual: actual.diagnostic_text(),
                span,
            });
        }
        Ok(())
    }

    /// Source annotations can preserve a primitive spelling (e.g. USize)
    /// where a declaration interface carries its canonical identity (UInt64).
    /// Resolve exact equality through the declaration registry, including
    /// scalar occurrences inside references and other type applications.
    /// Numeric unification alone also accepts changes of width or signedness.
    fn call_type_bound_holds(&self, actual: &Type, bound: &Type) -> bool {
        self.subtyping.is_subtype(actual, bound)
            || self.check_protocol_coercion(actual, bound)
            || self.protocol_checker.read().types_structurally_equal(actual, bound)
    }

    pub(super) fn check_call_type_bound(
        &mut self,
        actual: &Type,
        bound: &Type,
        span: Span,
        depth: usize,
    ) -> Result<()> {
        if depth >= 64 {
            return Err(TypeError::Other(
                "call-bound checking exceeds its depth budget".into(),
            ));
        }
        let actual = self.unifier.try_apply(actual, span)?;
        let bound = self.unifier.try_apply(bound, span)?;
        if actual == bound {
            return Ok(());
        }
        let actual = if let Type::Var(var) = &actual {
            self.unifier.rigid_fn_bound(*var).unwrap_or(actual)
        } else {
            actual
        };
        let actual = self.resolve_assoc_projections_deep(&actual);
        let actual = self.normalize_type(&actual);
        let bound = self.resolve_assoc_projections_deep(&bound);
        let bound = self.normalize_type(&bound);
        // Invocation uses the concrete environment's callable signature. Its
        // other type constraints still refer to the distinct environment.
        let actual = match (&actual, &bound) {
            (Type::Neutral(term), Type::Function { .. })
                if matches!(term.head, crate::ty::NeutralHead::Callable { .. }) =>
            {
                term.operands.first().cloned().unwrap_or(actual)
            }
            _ => actual,
        };
        if let (
            Type::Function {
                params: actual_params,
                return_type: actual_return,
                ..
            },
            Type::Function {
                params: bound_params,
                return_type: bound_return,
                ..
            },
        ) = (&actual, &bound)
        {
            self.check_callable_header(&actual, &bound, span)?;
            if actual_params.len() != bound_params.len() {
                return Err(TypeError::Mismatch {
                    expected: bound.diagnostic_text(),
                    actual: actual.diagnostic_text(),
                    span,
                });
            }
            for (actual_param, bound_param) in actual_params.iter().zip(bound_params) {
                self.check_call_type_bound(bound_param, actual_param, span, depth + 1)?;
            }
            // A callable constraint with no result consumes the invocation,
            // discarding its value; this does not change F's actual type.
            if !matches!(**bound_return, Type::Unit) {
                self.check_call_type_bound(actual_return, bound_return, span, depth + 1)?;
            }
            return Ok(());
        }
        if self.call_type_bound_holds(&actual, &bound) {
            return Ok(());
        }
        // A callable bound permits invoking F, not identifying universal F
        // with a particular function carrier. Only inference variables may
        // be solved while checking this directional obligation.
        let rigid = self.unifier.rigid_snapshot();
        self.unifier.enter_rigid_scope(
            rigid
                .iter()
                .map(|(var, info)| (*var, info.name.clone(), false, None)),
        );
        let inferred = self.unifier.unify(&actual, &bound, span);
        self.unifier.exit_rigid_scope(rigid);
        inferred?;
        // Unification solves inference variables; it is not independently a
        // proof of compatibility (e.g. nested callable property contracts).
        let actual = self.unifier.try_apply(&actual, span)?;
        let bound = self.unifier.try_apply(&bound, span)?;
        if self.call_type_bound_holds(&actual, &bound) {
            Ok(())
        } else {
            Err(TypeError::Mismatch {
                expected: bound.diagnostic_text(),
                actual: actual.diagnostic_text(),
                span,
            })
        }
    }
}
