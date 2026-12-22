//! Lexical parameter identities shared by ordinary and method body checking.
use super::TypeChecker;
use crate::Result;
use verum_ast::{FunctionDecl, ty::GenericParamKind};
use verum_common::List;

impl TypeChecker {
    pub(super) fn allows_unsafe_operation(&self) -> bool {
        self.in_unsafe_context || self.source_type_registration.unsafe_function_body
            == Some(self.borrow_tracker.current_closure_id())
    }

    pub(super) fn require_unsafe_callable(&self, name: &str, span: verum_ast::Span) -> Result<()> {
        if self.allows_unsafe_operation() {
            return Ok(());
        }
        Err(crate::TypeError::OtherWithCodeSpanned {
            code: "E707".into(),
            msg: format!("using unsafe function `{name}` requires an unsafe block").into(),
            span,
        })
    }

    pub(super) fn runtime_stub<'a>(
        function: &'a FunctionDecl, span: verum_ast::Span,
    ) -> Result<Option<&'a verum_common::Text>> {
        verum_ast::source_signature::runtime_stub_operation(function).map_err(|msg| {
            crate::TypeError::OtherWithCodeSpanned { code: "E434".into(), msg, span }
        })
    }

    fn require_available(function: &FunctionDecl, span: verum_ast::Span) -> Result<()> {
        if let Some(operation) = Self::runtime_stub(function, span)? {
            return Err(crate::TypeError::UnavailableRuntimeOperation {
                name: function.name.name.clone(),
                operation: operation.clone(),
                span,
            });
        }
        Ok(())
    }

    /// Taking a reference selects a declaration immediately. A direct callee
    /// must first be applied so that invalid arguments keep their own errors.
    /// The callee may be parenthesized or a method bound to a receiver.
    pub(super) fn check_callable_availability(
        &mut self, scheme: &crate::TypeScheme, span: verum_ast::Span,
    ) -> Result<()> {
        if let Some((_, function)) = &scheme.callable_source
            && let Err(error) = Self::require_available(function, span)
        {
            if self.source_type_registration.direct_callee != Some(span) {
                return Err(error);
            }
            self.source_type_registration.direct_stub = Some(Box::new(error));
        }
        Ok(())
    }

    pub(super) fn check_selected_call_contract(&self, span: verum_ast::Span) -> Result<()> {
        if let Some(name) = self.type_registry.unsafe_callable_name(span) {
            self.require_unsafe_callable(name, span)?;
        }
        if let Some((_, function)) = self.type_registry.callable_declaration(span) {
            Self::require_available(function, span)?;
        }
        Ok(())
    }

    /// Named bodies have independent move/borrow and callable state. Moving
    /// this state preserves the enclosing body without cloning its trackers.
    /// Declaration registries and the unifier remain shared across the check.
    pub(super) fn with_function_body_context<T>(
        &mut self,
        operation: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let env_depth = self.ctx.env.scope_depth();
        let context_scope = self.context_checker.enter_function_scope();
        let stage_scope = self.stage_checker.take_body_context();
        let affine = self.affine_tracker.new_scope();
        let saved = (
            std::mem::replace(&mut self.affine_tracker, affine),
            std::mem::replace(
                &mut self.borrow_tracker,
                crate::aliasing::BorrowTracker::new(),
            ),
            std::mem::take(&mut self.init_tracker),
            std::mem::take(&mut self.evaluated_value_origins),
            std::mem::take(&mut self.payload_loops),
            std::mem::take(&mut self.source_type_registration.abstract_operator_outputs),
            self.residual_loan_target.take(),
            self.closure_return_scope.take(),
            self.current_function_return_type.take(),
            self.current_function_name.take(),
            self.current_function_return_span.take(),
            std::mem::take(&mut self.current_function_params),
            self.current_function_throws.take(),
            self.generator_context.take(),
            std::mem::replace(&mut self.in_async_context, false),
            std::mem::replace(&mut self.in_unsafe_context, false),
            std::mem::replace(&mut self.in_call_arg_context, false),
            self.current_function_contexts.take(),
            std::mem::take(&mut self.current_source_contexts),
            std::mem::take(&mut self.current_function_call_sites),
            self.current_function_being_checked.take(),
            std::mem::take(&mut self.current_function_stage),
            std::mem::replace(&mut self.current_function_is_transparent, false),
        );
        let pending = (
            self.pending_ambiguity.len(),
            self.pending_protocol_static_calls.len(),
            self.pending_method_overloads.len(),
        );
        self.affine_tracker.begin_inferred_inputs();
        let result = operation(self).and_then(|value| {
            self.check_inferred_inputs()?;
            Ok(value)
        });
        self.ctx.env.restore_scope_depth(env_depth);
        self.context_checker.exit_function_scope(context_scope);
        self.stage_checker.restore_body_context(stage_scope);
        (
            self.affine_tracker,
            self.borrow_tracker,
            self.init_tracker,
            self.evaluated_value_origins,
            self.payload_loops,
            self.source_type_registration.abstract_operator_outputs,
            self.residual_loan_target,
            self.closure_return_scope,
            self.current_function_return_type,
            self.current_function_name,
            self.current_function_return_span,
            self.current_function_params,
            self.current_function_throws,
            self.generator_context,
            self.in_async_context,
            self.in_unsafe_context,
            self.in_call_arg_context,
            self.current_function_contexts,
            self.current_source_contexts,
            self.current_function_call_sites,
            self.current_function_being_checked,
            self.current_function_stage,
            self.current_function_is_transparent,
        ) = saved;
        if result.is_err() {
            self.pending_ambiguity.truncate(pending.0);
            self.pending_protocol_static_calls.truncate(pending.1);
            self.pending_method_overloads.truncate(pending.2);
        }
        result
    }

    /// The same solved declaration must impose the same ownership
    /// constraints whether it was known at binding time or inferred later.
    fn check_inferred_inputs(&mut self) -> Result<()> {
        for input in self.affine_tracker.take_inferred_inputs() {
            if input.violation.get().is_none() && input.unconsumed.is_none() {
                continue;
            }
            let ty = self.unifier.try_apply(&crate::ty::Type::Var(input.variable), input.site)?;
            let linear = self.declared_linear_obligation(&ty, input.site)? != Some(false);
            if let Some(error) = input.violation.into_inner()
                && (linear || self.type_contains_affine(&ty) || self.affine_tracker.is_type_affine(&ty))
            {
                return Err((*error).into());
            }
            if linear && let Some(scope_end) = input.unconsumed {
                return Err(crate::TypeError::LinearNotConsumed {
                    name: input.name, binding_span: input.site, scope_end,
                });
            }
        }
        Ok(())
    }

    pub(super) fn with_function_parameter_scope<T>(
        &mut self,
        function: &FunctionDecl,
        operation: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let mut saved = List::new();
        for parameter in &function.generics {
            let name = match &parameter.kind {
                GenericParamKind::Type { name, .. }
                | GenericParamKind::Meta { name, .. }
                | GenericParamKind::Const { name, .. }
                | GenericParamKind::HigherKinded { name, .. }
                | GenericParamKind::KindAnnotated { name, .. } => &name.name,
                _ => continue,
            };
            saved.push((name.clone(), self.ctx.type_defs.get(name).cloned()));
        }
        let inherited = self.decl_param_frames.last().cloned().unwrap_or_default();
        self.push_decl_param_frame(inherited);
        let result = operation(self);
        self.pop_decl_param_frame();
        for (name, previous) in saved {
            match previous {
                Some(ty) => {
                    self.ctx.type_defs.insert(name, ty);
                }
                None => {
                    self.ctx.type_defs.remove(&name);
                }
            }
        }
        result
    }
}
