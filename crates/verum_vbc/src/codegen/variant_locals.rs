//! Close the type of an empty sum constructor before the local acquires
//! replacement, copy or unwind obligations. The emitted owner and tag establish
//! the constructor. Later uses may only instantiate that same declaration.
use crate::codegen::{CodegenError, CodegenErrorKind, CodegenResult, VbcCodegen};
use crate::types::{TypeKind, TypeRef};
use verum_ast::{BinOp, Block, Expr, ExprKind, Pattern, PatternKind, StmtKind};
use verum_common::{List, Maybe};

impl VbcCodegen {
    pub(in crate::codegen) fn resolve_variant_local(
        &mut self,
        block: &Block,
        index: usize,
        returned: Maybe<&TypeRef>,
        argument: Maybe<&Maybe<TypeRef>>,
    ) -> CodegenResult<()> {
        let StmtKind::Let {
            pattern,
            ty: None,
            value: Some(value),
        } = &block.stmts[index].kind
        else {
            return Ok(());
        };
        let value = Self::normalized_place(value);
        if !matches!(value.kind, ExprKind::Field { .. } | ExprKind::Path(_)) {
            return Ok(());
        }
        let PatternKind::Ident {
            name,
            by_ref: false,
            subpattern: None,
            ..
        } = &pattern.kind
        else {
            return Ok(());
        };
        let Some(&(owner, tag)) = self.ctx.nullary_result_variants.get(&value.span) else {
            return Ok(());
        };
        let name = name.as_str();
        let failure = |reason: &str| {
            CodegenError::with_span(
                CodegenErrorKind::TypeInference(format!(
                    "{reason} type arguments for the empty variant bound to '{name}'"
                )),
                value.span,
            )
        };
        let mut required = returned.cloned();
        let mut require = |ty: TypeRef| {
            if required.as_ref().is_some_and(|prior| prior != &ty) {
                return Err(failure("conflicting"));
            }
            required = Some(ty);
            Ok(())
        };
        if let Some(expected) = argument {
            require(expected.clone().ok_or_else(|| failure("conflicting"))?)?;
        }
        // A known field or formal parameter can type a numeric literal. Only
        // fall back to a payload's own declaration if no such context exists.
        // Every assignment is checked again at its actual point of emission.
        let mut assigned = None;
        enum Work<'a> {
            Statements(&'a Block, usize),
            Visit(&'a Expr),
            Bind(&'a Pattern),
            Restore(usize),
        }
        let mut pending = List::from_iter([Work::Statements(block, index + 1)]);
        let mut patterns = List::<&Pattern>::new();
        let mut remaining = crate::types::MAX_TYPE_REF_NODES;
        while let Some(work) = pending.pop() {
            remaining = remaining
                .checked_sub(1)
                .ok_or_else(|| failure("too many uses to infer"))?;
            match work {
                Work::Restore(count) => patterns.truncate(count),
                Work::Bind(pattern) => patterns.push(pattern),
                Work::Statements(scope, pos) => {
                    let Some(stmt) = scope.stmts.get(pos) else {
                        if let Some(tail) = scope.expr.as_deref() {
                            pending.push(Work::Visit(tail));
                        }
                        continue;
                    };
                    if !self.should_compile_stmt(stmt) {
                        pending.push(Work::Statements(scope, pos + 1));
                        continue;
                    }
                    let (binding, expr) = match &stmt.kind {
                        StmtKind::Let { pattern, value, .. } => (Some(pattern), value.as_ref()),
                        StmtKind::LetElse { pattern, value, .. } => (Some(pattern), Some(value)),
                        StmtKind::Expr { expr, .. } => (None, Some(expr)),
                        _ => (None, None),
                    };
                    // The initializer can read the old binding. Everything
                    // following a shadow in this scope refers to the new one.
                    if !binding.is_some_and(|p| p.binds_name(name)) {
                        pending.push(Work::Statements(scope, pos + 1));
                        if let Some(pattern) = binding {
                            pending.push(Work::Bind(pattern));
                        }
                    }
                    if let Some(expr) = expr {
                        pending.push(Work::Visit(expr));
                    }
                }
                Work::Visit(expr) => {
                    let expr = Self::normalized_place(expr);
                    let visible = |id: &str| !patterns.iter().any(|p| p.binds_name(id));
                    match &expr.kind {
                        ExprKind::If {
                            condition,
                            then_branch,
                            else_branch,
                        } => {
                            if let Some(other) = else_branch.as_deref() {
                                pending.push(Work::Visit(other));
                            }
                            pending.push(Work::Restore(patterns.len()));
                            if condition.conditions.len() > remaining {
                                return Err(failure("too many conditions to infer"));
                            }
                            remaining -= condition.conditions.len();
                            for item in &condition.conditions {
                                if let verum_ast::expr::ConditionKind::Let { pattern, .. } = item {
                                    patterns.push(pattern);
                                }
                            }
                            if !patterns.iter().any(|p| p.binds_name(name)) {
                                pending.push(Work::Statements(then_branch, 0));
                            }
                        }
                        ExprKind::Block(child) | ExprKind::Unsafe(child) => {
                            pending.push(Work::Restore(patterns.len()));
                            pending.push(Work::Statements(child, 0));
                        }
                        ExprKind::Return(Some(inner)) => pending.push(Work::Visit(inner)),
                        ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => {
                            if args.len() > remaining.saturating_sub(pending.len()) {
                                return Err(failure("too many arguments to infer"));
                            }
                            pending.extend(args.iter().map(Work::Visit));
                        }
                        ExprKind::Record { path, fields, .. } => {
                            if fields.len() > remaining.saturating_sub(pending.len()) {
                                return Err(failure("too many fields to infer"));
                            }
                            pending.extend(
                                fields
                                    .iter()
                                    .filter(|field| field.attributes.is_empty())
                                    .filter_map(|f| f.value.as_ref())
                                    .map(Work::Visit),
                            );
                            let Some(record) = self.path_type_in_current_scope(path) else {
                                continue;
                            };
                            let Some(decl) =
                                record.base_type_id().and_then(|id| self.type_by_id(id))
                            else {
                                continue;
                            };
                            let arity = match &record {
                                TypeRef::Instantiated { args, .. } => args.len(),
                                TypeRef::Concrete(_) => 0,
                                _ => continue,
                            };
                            if decl.kind != TypeKind::Record || decl.type_params.len() != arity {
                                continue;
                            }
                            if let Some(mut uses) = self.direct_result_locals(block, expr, &record)
                                && let Some(ty) = uses.remove(&name)
                            {
                                require(ty.ok_or_else(|| failure("conflicting"))?)?;
                            }
                        }
                        ExprKind::Binary {
                            op: BinOp::Assign,
                            left,
                            right,
                        } if Self::named_place_binding(left) == Some(name)
                            && assigned.is_none() =>
                        {
                            // Only consult names already in scope at this declaration.
                            // A later binding could shadow an outer argument or qualifier.
                            let rhs = Self::normalized_place(right);
                            let independent = match &rhs.kind {
                                ExprKind::MethodCall { receiver, args, .. } => {
                                    Self::named_place_binding(receiver).is_some_and(visible)
                                        && args.iter().all(|arg| {
                                            matches!(arg.kind, ExprKind::Literal(_))
                                                || Self::named_place_binding(arg)
                                                    .is_some_and(visible)
                                        })
                                }
                                ExprKind::Path(_) => {
                                    Self::named_place_binding(rhs).is_some_and(visible)
                                }
                                _ => false,
                            };
                            if independent {
                                let actual = self.source_expression_declaration(rhs, None, 0);
                                assigned = actual.filter(|ty| {
                                    matches!(ty, TypeRef::Instantiated { base, .. } if *base == owner)
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
            if pending.len() > remaining {
                return Err(failure("too many uses to infer"));
            }
        }
        let expected = required
            .or(assigned)
            .ok_or_else(|| failure("unconstrained"))?;
        let ty = self
            .selected_variant_declaration(owner, tag, &[], Some(&expected))
            .filter(|ty| ty == &expected && self.declared_type_in_scope(ty))
            .ok_or_else(|| failure("incompatible"))?;
        let binding = self
            .ctx
            .lookup_var_mut(name)
            .ok_or_else(|| failure("missing local for"))?;
        binding.inferred_variant = true;
        self.publish_resolved_binding_type(name, &ty);
        self.ctx.nullary_result_variants.remove(&value.span);
        self.ctx.declared_result_types.insert(value.span, Some(ty));
        Ok(())
    }
}
