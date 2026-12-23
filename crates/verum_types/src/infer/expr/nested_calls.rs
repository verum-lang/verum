//! Suspend direct calls while a nested argument is checked. Each step owns
//! the same depth guards and operand scopes as the recursive checker. Unwind
//! inside out even on an error, before returning control to the enclosing call.
use super::super::InferenceDepthGuard;
use super::*;

struct CallScope<'a> {
    expr: &'a Expr,
    previous_argument: bool,
    depth: InferenceDepthGuard,
    global: GlobalDepthGuard,
}

enum Pending<'a> {
    Check(CallScope<'a>, Type),
    Synthesize(CallScope<'a>),
    Apply {
        expr: &'a Expr,
        argument: &'a Expr,
        parameter: Type,
        call: PreparedCall,
        stub: Option<Heap<TypeError>>,
        outer_callback: Option<Span>,
        constructs: bool,
    },
}

impl TypeChecker {
    fn begin_call_scope<'a>(
        &mut self,
        expr: &'a Expr,
        args: &[Expr],
        depth: InferenceDepthGuard,
    ) -> Result<CallScope<'a>> {
        let global = GlobalDepthGuard::enter()?;
        let previous_argument = std::mem::replace(&mut self.in_call_arg_context, false);
        self.borrow_tracker.enter_scope();
        let operands = self.requested_place_operands(expr, args);
        // A call always observes its callee, even when there are no arguments.
        debug_assert!(!operands.is_empty());
        self.place_operands.push(operands);
        Ok(CallScope {
            expr,
            previous_argument,
            depth,
            global,
        })
    }

    fn end_call_scope(
        &mut self,
        scope: CallScope<'_>,
        expected: Option<&Type>,
        result: Result<InferResult>,
    ) -> Result<InferResult> {
        // check_expr_inner and infer_expr_inner have returned at this point.
        // Only the outer check_expr guard spans the operand observations.
        let CallScope {
            expr,
            previous_argument,
            depth,
            global,
        } = scope;
        drop(global);
        let _checking = expected.is_some().then_some(depth);
        let result = result.and_then(|value| {
            self.check_owned_place_read(expr, expected.unwrap_or(&value.ty), None)?;
            self.observe_aggregate_result_origins(expr, &value.ty)?;
            Ok(value)
        });
        self.place_operands.pop();
        self.finish_result_borrow_scope(&result);
        self.in_call_arg_context = previous_argument;
        if let Ok(value) = &result {
            self.observe_expression_type(expr, &value.ty);
        }
        result
    }

    // Keep the ordinary check for non-calls and for the leaf. A nested
    // synthesis here shares the surrounding value-obligation scope.
    pub(super) fn check_call_argument(&mut self, expr: &Expr, expected: &Type) -> Result<()> {
        if self.value_obligation_scope_depth != 0 && Self::nested_direct_call(expr) {
            self.check_nested_calls(expr, expected.clone())
        } else {
            self.check_expr(expr, expected).map(|_| ())
        }
    }

    fn nested_direct_call(expr: &Expr) -> bool {
        matches!(&expr.kind, ExprKind::Call { func, args, .. }
            if matches!(func.kind, ExprKind::Path(_))
                && matches!(args.as_slice(), [Expr { kind: ExprKind::Call { .. }, .. }]))
    }

    #[inline(never)]
    fn check_nested_calls(&mut self, mut expr: &Expr, mut expected: Type) -> Result<()> {
        let mut pending = List::new();
        // Every descent consumes both inference and global depth. On failure,
        // unwind all suspended scopes in the same order as on success.
        let mut result = (|| -> Result<InferResult> {
            loop {
                if !Self::nested_direct_call(expr) {
                    return self.check_expr(expr, &expected);
                }
                let ExprKind::Call { func, args, .. } = &expr.kind else {
                    unreachable!()
                };
                let depth = self.inc_inference_depth("check_expr")?;
                let normalized = self.type_under_caller_equalities(&expected, expr.span)?;
                let normalized = self.resolve_assoc_projections_deep(&normalized);
                let scope = self.begin_call_scope(expr, args, depth)?;
                pending.push(Pending::Check(scope, normalized.clone()));
                self.metrics.check_count += 1;
                if let Some(result) =
                    self.try_check_path_call_expr(expr, &normalized, func, args)?
                {
                    return Ok(result);
                }

                self.metrics.synth_count += 1;
                let depth = self.inc_inference_depth("infer_expr")?;
                let scope = self.begin_call_scope(expr, args, depth)?;
                pending.push(Pending::Synthesize(scope));
                let (preparation, stub) = self.prepare_selected_call(expr)?;
                let mut call = match preparation {
                    CallPreparation::Apply(prepared)
                        if matches!(&prepared.callable,
                            Type::Function { params, return_type, .. }
                                if params.len() == 1 &&
                                   self.integer_address_operation(expr.span, params, return_type).is_none()
                        ) =>
                    {
                        prepared
                    }
                    other => return self.apply_selected_call(expr, other, stub),
                };
                self.prepare_function_application(expr, &mut call)?;
                let Type::Function { params, .. } = &call.callable else {
                    unreachable!()
                };
                let argument = &args[0];
                // The sole argument is a call (never a closure or a named
                // callback). Position zero has no earlier dependent inputs.
                let outer_callback = self.source_type_registration.unwind_callback.take();
                self.in_call_arg_context = true;
                let parameter = self.specialize_call_parameter(&params[0], 0, args, &[]);
                if let Err(error) = parameter {
                    self.in_call_arg_context = false;
                    self.source_type_registration.unwind_callback = outer_callback;
                    return Err(error);
                }
                expected = parameter?;
                pending.push(Pending::Apply {
                    expr,
                    argument,
                    parameter: expected.clone(),
                    call,
                    stub,
                    outer_callback,
                    constructs: self.type_registry.constructed_value(expr.span).is_some(),
                });
                expr = argument;
            }
        })();

        while let Some(step) = pending.pop() {
            result = match step {
                Pending::Apply {
                    expr,
                    argument,
                    parameter,
                    call,
                    stub,
                    outer_callback,
                    constructs,
                } => {
                    let checked = result.and_then(|_| {
                        if constructs {
                            self.transfer_constructor_handle(argument, &parameter)?;
                        }
                        Ok(())
                    });
                    self.in_call_arg_context = false;
                    self.source_type_registration.unwind_callback = outer_callback;
                    checked
                        .and_then(|_| self.finish_function_call(expr, call))
                        .and_then(|value| self.finish_selected_call(expr, value, stub))
                }
                Pending::Synthesize(scope) => {
                    let synthesized = self.end_call_scope(scope, None, result);
                    let Some(Pending::Check(check, expected)) = pending.last() else {
                        unreachable!()
                    };
                    synthesized
                        .and_then(|value| self.check_inferred_result(check.expr, expected, value))
                }
                Pending::Check(scope, expected) => {
                    self.end_call_scope(scope, Some(&expected), result)
                }
            };
        }
        result.map(|_| ())
    }
}
