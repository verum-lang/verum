//! Default methods are checked as universally quantified declaration bodies.
use super::TypeChecker;
use crate::{
    Result, Type, TypeError,
    context::TypeScheme,
    protocol::{Protocol, ProtocolBound, ProtocolConstraints},
    ty::{Substitution, TypeVar},
};
use verum_ast::{
    FunctionDecl, GenericParam, Ident, Path, PathSegment, Span,
    decl::{ProtocolItem, ProtocolItemKind},
    ty::GenericParamKind,
};
use verum_common::{List, Map, Text};

fn invalid(span: Span, message: impl Into<Text>) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E405".into(),
        msg: message.into(),
        span,
    }
}

impl TypeChecker {
    pub(super) fn check_protocol_default_bodies(
        &mut self,
        name: &Ident,
        parameters: &List<GenericParam>,
        items: &[ProtocolItem],
    ) -> Result<()> {
        if !items.iter().any(|item| matches!(&item.kind, ProtocolItemKind::Function { decl, default_impl } if decl.body.is_some() || default_impl.is_some())) {
            return Ok(());
        }
        let identity = self.declared_type_key(&name.name);
        let protocol = self
            .protocol_checker
            .read()
            .get_protocol_definition(&identity)
            .cloned()
            .ok_or_else(|| invalid(name.span, "default body has no exact declaring protocol"))?;
        for item in items {
            let ProtocolItemKind::Function { decl, default_impl } = &item.kind else {
                continue;
            };
            if decl.body.is_none() && default_impl.is_none() {
                continue;
            }
            if !self.cfg_evaluator.should_include(&decl.attributes) {
                continue;
            }
            let mut function = decl.clone();
            if function.body.is_none() {
                function.body = default_impl.clone();
            }
            self.check_selected_protocol_default(&protocol, parameters, &function)?;
        }
        Ok(())
    }

    /// Return the exact owner variables used to check this body. A concrete
    /// default invocation specializes them with its selected protocol arguments.
    pub(super) fn check_selected_protocol_default(
        &mut self,
        protocol: &Protocol,
        parameters: &[GenericParam],
        function: &FunctionDecl,
    ) -> Result<List<Type>> {
        self.with_protocol_body_environment(parameters, function, |checker| {
            let arguments = checker.install_protocol_body_owner(protocol, parameters, function, None)?;
            let consuming = parameters.is_empty() && verum_ast::source_signature::needs_checked_consumed_default(function);
            let previous = checker.source_type_registration.consumed_default_scope.take();
            let factory = function.body.as_ref()
                .and_then(|body| super::result_factories::source_forward(function, body))
                .map(|forward| (function.span, forward));
            let previous_factory = std::mem::replace(&mut checker.source_type_registration.result_factory_site, factory);
            let mutating = function.return_type.as_ref()
                .filter(|_| consuming)
                .map(|output| (function.span, output.span));
            let previous_mutation = std::mem::replace(
                &mut checker.source_type_registration.consumed_mutation_scope,
                mutating,
            );
            let previous_projections = std::mem::take(&mut checker.source_type_registration.projected_result_rechecks);
            let previous_reborrows =
                std::mem::take(&mut checker.source_type_registration.consumed_receiver_reborrows);
            let diagnostics = (checker.diagnostics.len(), checker.deferred_soundness_errors.len());
            let source_errors = checker.diagnostic_sources().len();
            let mut result = checker.check_function(function);
            if consuming {
                let receiver_origin = |error: &TypeError| match error {
                    TypeError::DanglingReference { var, ref_span, .. } => {
                        var.as_str() == "self"
                            || checker.source_type_registration.consumed_receiver_reborrows.contains(ref_span)
                            || checker.source_type_registration.projected_result_rechecks
                                .values().any(|binding| binding.as_ref() == Some(var))
                    }
                    TypeError::OtherWithCodeSpanned { code, span, .. } if code.as_str() == "E312" => {
                        checker.source_type_registration.projected_result_rechecks.contains_key(span)
                            || checker.type_registry.bound_member(*span).is_some_and(|member|
                            member.kind == crate::core_metadata::ReceiverKind::SelfValue
                                && checker.current_self_type.as_ref() == Some(&member.receiver))
                    }
                    TypeError::MoveWhileBorrowed { var, .. } => checker.source_type_registration
                        .projected_result_rechecks.values().any(|binding| binding.as_ref() == Some(var)),
                    TypeError::BorrowConflict { var, .. } => var.as_str() == "self"
                        && (!checker.source_type_registration.projected_result_rechecks.is_empty()
                            || function.return_type.as_ref().is_some_and(|ty| matches!(ty.kind, verum_ast::TypeKind::Bool))),
                    _ => false,
                };
                let recovered = &checker.diagnostic_sources().as_slice()[source_errors..];
                // A propagated residual is checked when the early return is
                // encountered. The enclosing function may still infer its
                // declared type after recording the lifetime diagnostic.
                let needs_receiver = match &result {
                    Err(error) => receiver_origin(error),
                    Ok(_) => recovered.iter().any(receiver_origin),
                };
                if let Some(output) = &function.return_type
                    && needs_receiver
                    && diagnostics.1 == checker.deferred_soundness_errors.len()
                    && checker.diagnostics.len() - diagnostics.0 == checker.diagnostic_sources().len() - source_errors
                    && recovered.iter().all(|error| receiver_origin(error)
                        || matches!(error, TypeError::UnverifiedPayloadLoan { .. }))
                {
                    // A callback write may have used the same unproved borrowed
                    // item. Re-evaluate those writes with its conditional origin.
                    // Other diagnostics cannot enter this retry.
                    checker.diagnostic_sources.truncate(source_errors);
                    checker.diagnostics.truncate(diagnostics.0);
                    // Reuse the declaring Self binder. These are two judgements
                    // on the same body and their selected call facts must agree.
                    checker.source_type_registration.consumed_default_scope = Some((function.span, output.span));
                    result = checker.check_function(function);
                }
                checker.type_registry.complete_consumed_result_check(function.span, result.is_ok()
                    && diagnostics.1 == checker.deferred_soundness_errors.len()
                    && !checker.diagnostics.iter().skip(diagnostics.0).any(|entry| entry.is_error()));
            }
            checker.source_type_registration.consumed_mutation_scope = previous_mutation;
            checker.source_type_registration.projected_result_rechecks = previous_projections;
            checker.source_type_registration.consumed_receiver_reborrows = previous_reborrows;
            checker.source_type_registration.consumed_default_scope = previous;
            checker.source_type_registration.result_factory_site = previous_factory;
            if verum_ast::source_signature::result_factory_parameter(function).is_some() {
                let valid = result.is_ok()
                    && diagnostics.1 == checker.deferred_soundness_errors.len()
                    && !checker.diagnostics.iter().skip(diagnostics.0).any(|entry| entry.is_error());
                checker.type_registry.finish_result_factory(function.span, valid);
            }
            result.map(|_| arguments)
        })
    }

    pub(super) fn check_concrete_protocol_default(
        &mut self,
        protocol: &Protocol,
        function: &FunctionDecl,
        receiver: &Type,
    ) -> Result<()> {
        self.with_protocol_body_environment(&[], function, |checker| {
            checker.install_protocol_body_owner(protocol, &[], function, Some(receiver))?;
            let previous = std::mem::replace(
                &mut checker.source_type_registration.concrete_consuming_result,
                true,
            );
            let checked = checker.check_function(function);
            checker.source_type_registration.concrete_consuming_result = previous;
            checked.map(|_| ())
        })
    }

    fn install_protocol_body_owner(
        &mut self,
        protocol: &Protocol,
        parameters: &[GenericParam],
        function: &FunctionDecl,
        concrete: Option<&Type>,
    ) -> Result<List<Type>> {
        let ProtocolConstraints::Declared {
            self_type,
            parameters: variables,
            parameter_bounds,
            callable_bounds,
            ..
        } = &protocol.constraints
        else {
            return Err(invalid(
                function.span,
                "default body requires a represented protocol owner telescope",
            ));
        };
        if parameters.len() != variables.len() {
            return Err(invalid(
                function.span,
                "default body owner telescope differs from its declaration",
            ));
        }
        let receiver = concrete.cloned().unwrap_or_else(|| Type::Var(TypeVar::fresh()));
        let mut substitution = Substitution::new();
        substitution.insert(*self_type, receiver.clone());
        let mut frame = indexmap::IndexMap::new();
        let mut arguments = List::new();
        let mut rigid = List::new();
        for (parameter, original) in parameters.iter().zip(variables) {
            let (name, ty) = match (&parameter.kind, original) {
                (GenericParamKind::Type { name, .. }, crate::context::GenericBinder::Type(_)) => {
                    let variable = TypeVar::fresh();
                    rigid.push((variable, name.name.clone(), false, None));
                    let ty = Type::Var(variable);
                    original.bind_argument(&ty, &mut substitution)
                        .map_err(|message| invalid(function.span, message))?;
                    self.ctx.env.insert_type_parameter_mirror(name.name.clone(), TypeScheme::mono(ty.clone()));
                    (name, ty)
                }
                (GenericParamKind::Meta { name, .. } | GenericParamKind::Const { name, .. }, crate::context::GenericBinder::Value(declared)) => {
                    let ty = declared.try_apply_subst(&substitution)
                        .map_err(|message| invalid(function.span, message))?;
                    self.ctx.env.insert_meta_parameter(name.name.clone(), TypeScheme::mono(ty.clone()));
                    (name, ty)
                }
                _ => return Err(invalid(parameter.span, "default body owner parameter differs from its declared role")),
            };
            frame.insert(name.name.clone(), ty.clone());
            self.ctx.define_type(name.name.clone(), ty.clone());
            arguments.push(ty);
        }
        self.push_decl_param_frame(frame);
        self.set_current_self_type(Some(receiver.clone()));
        // The canonical owner comes from the selected declaration, never its
        // last path component or a sibling's same-spelled protocol.
        let path = Path::new(
            protocol
                .name
                .as_str()
                .split('.')
                .map(|part| PathSegment::Name(Ident::new(part, function.span)))
                .collect(),
            function.span,
        );
        if let Type::Var(variable) = receiver {
            self.register_type_var_bounds(variable, List::from_iter([ProtocolBound {
                protocol: path,
                args: arguments.clone(),
                associated_types: Map::new(),
                is_negative: false,
            }]));
            rigid.push((variable, "Self".into(), true, None));
        }
        for (subject, contract) in callable_bounds {
            let subject = subject.try_apply_subst(&substitution).map_err(|m| invalid(function.span, m))?;
            let contract = contract.try_apply_subst(&substitution).map_err(|m| invalid(function.span, m))?;
            self.source_type_registration.callable_assumptions.push((subject, contract));
        }
        for clause in parameter_bounds {
            let clause = clause
                .try_apply_subst(&substitution)
                .map_err(|message| invalid(function.span, message))?;
            if let Type::Var(variable) = &clause.ty {
                let mut bounds = self.get_type_var_bounds(variable);
                bounds.extend(clause.bounds.iter().cloned());
                self.register_type_var_bounds(*variable, bounds);
            }
            self.source_type_registration
                .projection_assumptions
                .push(clause);
        }
        for (variable, _, bounded, callable) in &mut rigid {
            for (subject, contract) in &self.source_type_registration.callable_assumptions {
                if subject != &Type::Var(*variable) {
                    continue;
                }
                if callable.as_ref().is_some_and(|existing| existing != contract) {
                    return Err(invalid(function.span, "default body requires a represented callable intersection"));
                }
                *callable = Some(contract.clone());
            }
            *bounded = callable.is_some() || !self.get_type_var_bounds(variable).is_empty();
        }
        self.unifier.enter_rigid_scope(rigid);
        Ok(arguments)
    }

    /// Isolate method-local state on every Result path, without undoing source
    /// dependency registrations performed by the ordinary body checker.
    fn with_protocol_body_environment<T>(
        &mut self,
        owner: &[GenericParam],
        function: &FunctionDecl,
        operation: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let mut names = List::new();
        for parameter in owner.iter().chain(&function.generics) {
            let name = match &parameter.kind {
                GenericParamKind::Type { name, .. }
                | GenericParamKind::Meta { name, .. }
                | GenericParamKind::Const { name, .. }
                | GenericParamKind::HigherKinded { name, .. }
                | GenericParamKind::KindAnnotated { name, .. } => &name.name,
                _ => continue,
            };
            if !names.iter().any(|(previous, _)| previous == name) {
                names.push((name.clone(), self.ctx.type_defs.get(name).cloned()));
            }
        }
        let env_depth = self.ctx.env.scope_depth();
        self.ctx.enter_scope();
        let rigid = self.unifier.rigid_snapshot();
        let projection_assumptions =
            std::mem::take(&mut self.source_type_registration.projection_assumptions);
        let callables = std::mem::take(&mut self.source_type_registration.callable_assumptions);
        let equalities = std::mem::take(&mut self.source_type_registration.type_equalities);
        let frames = std::mem::take(&mut self.decl_param_frames);
        let context = self
            .context_checker
            .body_scope_snapshot(&function.name.name);
        let stage = self.stage_checker.body_scope_snapshot(&function.name.name);
        let properties = self
            .property_inferrer
            .context()
            .body_scope_snapshot(&function.name.name);
        let contract = self.function_contracts.get(&function.name.name).cloned();
        let ambiguity = self.pending_ambiguity.len();
        let statics = self.pending_protocol_static_calls.len();
        let overloads = self.pending_method_overloads.len();
        let saved = (
            self.current_self_type.clone(),
            self.in_impl_block,
            self.in_inherent_impl,
            self.type_var_bounds.clone(),
            self.hkt_type_var_by_name.clone(),
            self.type_var_type_bounds.clone(),
            self.ctx.type_var_bounds.clone(),
            self.current_function_return_type.clone(),
            self.current_function_name.clone(),
            self.current_function_return_span,
            self.current_function_params.clone(),
            self.current_function_throws.clone(),
            self.generator_context.clone(),
            self.in_async_context,
            self.current_function_contexts.clone(),
            self.current_function_call_sites.clone(),
            self.current_function_being_checked.clone(),
            self.current_function_stage,
            self.current_function_is_transparent,
            self.affine_tracker.clone(),
            self.borrow_tracker.clone(),
            self.init_tracker.clone(),
            self.refinement_evidence.clone(),
            self.mutable_bindings.clone(),
        );
        self.in_impl_block = true;
        self.in_inherent_impl = false;
        let result = operation(self);
        (
            self.current_self_type,
            self.in_impl_block,
            self.in_inherent_impl,
            self.type_var_bounds,
            self.hkt_type_var_by_name,
            self.type_var_type_bounds,
            self.ctx.type_var_bounds,
            self.current_function_return_type,
            self.current_function_name,
            self.current_function_return_span,
            self.current_function_params,
            self.current_function_throws,
            self.generator_context,
            self.in_async_context,
            self.current_function_contexts,
            self.current_function_call_sites,
            self.current_function_being_checked,
            self.current_function_stage,
            self.current_function_is_transparent,
            self.affine_tracker,
            self.borrow_tracker,
            self.init_tracker,
            self.refinement_evidence,
            self.mutable_bindings,
        ) = saved;
        self.set_current_self_type(self.current_self_type.clone());
        self.ctx.env.restore_scope_depth(env_depth);
        for (name, ty) in names {
            match ty {
                Some(ty) => {
                    self.ctx.type_defs.insert(name, ty);
                }
                None => {
                    self.ctx.type_defs.remove(&name);
                }
            }
        }
        self.unifier.exit_rigid_scope(rigid);
        self.decl_param_frames = frames;
        self.source_type_registration.projection_assumptions = projection_assumptions;
        self.source_type_registration.type_equalities = equalities;
        self.source_type_registration.callable_assumptions = callables;
        self.context_checker
            .restore_body_scope(&function.name.name, context);
        self.stage_checker
            .restore_body_scope(&function.name.name, stage);
        self.property_inferrer
            .context_mut()
            .restore_body_scope(&function.name.name, properties);
        match contract {
            Some(contract) => {
                self.function_contracts
                    .insert(function.name.name.clone(), contract);
            }
            None => {
                self.function_contracts.remove(&function.name.name);
            }
        }
        self.pending_ambiguity.truncate(ambiguity);
        self.pending_protocol_static_calls.truncate(statics);
        self.pending_method_overloads.truncate(overloads);
        result
    }
}
