use super::*;
use verum_vbc::intrinsics::{
    lookup_intrinsic,
    registry::{CodegenStrategy, InlineSequenceId},
};

/// The selected primitive lends storage without changing its contents. Its
/// operand must be the receiver's own pointer field. The statements preceding
/// this expression are checked separately in their declaring module.
pub(super) fn projection(declaration: &FunctionDecl) -> Option<(&Expr, &[verum_ast::Stmt])> {
    let (tail, statements) = match declaration.body.as_ref()? {
        FunctionBody::Block(body) => (body.expr.as_deref()?, body.stmts.as_slice()),
        FunctionBody::Expr(value) => (value, &[][..]),
    };
    let tail = match &tail.kind {
        ExprKind::Unsafe(block) if block.stmts.is_empty() => block.expr.as_deref()?,
        _ => tail,
    };
    let ExprKind::MetaFunction {
        name,
        args,
        parenthesized: true,
    } = &tail.kind
    else {
        return None;
    };
    let [_, address] = args.as_slice() else {
        return None;
    };
    let operation = super::super::callable_properties::intrinsic_operation_name(&name.name, args)?;
    if !matches!(
        lookup_intrinsic(&operation)?.intrinsic.strategy,
        CodegenStrategy::InlineSequence(InlineSequenceId::HeapSlotBorrow { mutable: true })
    ) {
        return None;
    }
    matches!(&address.kind, ExprKind::Field { expr, .. } if is_receiver(expr))
        .then_some((address, statements))
}

impl TypeChecker {
    pub(super) fn slot_borrow_guards(
        &mut self,
        declaration: &FunctionDecl,
        remaining: &mut usize,
    ) -> Option<List<(Span, Type)>> {
        let (address, statements) = projection(declaration)?;
        *remaining = remaining.checked_sub(statements.len())?;
        if self.deref_adjustments.contains_key(&address.span)
            || !matches!(
                self.type_registry.lookup_expr(address.span)?,
                Type::UnsafeReference { mutable: true, .. } | Type::Pointer { mutable: true, .. }
            )
        {
            return None;
        }
        let mut guards = List::new();
        for statement in statements {
            let StmtKind::Expr { expr: guard, .. } = &statement.kind else {
                return None;
            };
            let ExprKind::MethodCall {
                receiver,
                args,
                type_args,
                ..
            } = &guard.kind
            else {
                return None;
            };
            if !statement.attributes.is_empty()
                || !is_receiver(receiver)
                || !args.is_empty()
                || !type_args.is_empty()
                || self.deref_adjustments.contains_key(&receiver.span)
                || !matches!(self.type_registry.lookup_call_target(guard.span)?,
                    Type::Function { params, return_type, .. } if params.is_empty() && **return_type == Type::Unit)
            {
                return None;
            }
            let Type::Reference {
                mutable: false,
                inner,
            } = self.type_registry.declared_receiver(guard.span)?
            else {
                return None;
            };
            guards.push((guard.span, inner.as_ref().clone()));
        }
        Some(guards)
    }

    /// Validate the complete guard on the ordinary call path. Only scalar
    /// calculations and the registry's read-only memory operations may see a
    /// pointer, including a pointer converted to a number.
    pub(super) fn slot_guard_reads_only(
        &self,
        declaration: &FunctionDecl,
        remaining: &mut usize,
    ) -> Option<()> {
        use BodyNode::{Block as Body, Expression as Value};
        let FunctionBody::Block(body) = declaration.body.as_ref()? else {
            return None;
        };
        let mut pending = List::from_single(Body(body));
        while let Some(node) = pending.pop() {
            *remaining = remaining.checked_sub(1)?;
            match node {
                Body(block) if block.stmts.len() <= *remaining => {
                    for statement in &block.stmts {
                        if !statement.attributes.is_empty() {
                            return None;
                        }
                        match &statement.kind {
                            StmtKind::Let {
                                pattern,
                                value: Some(value),
                                ..
                            } if matches!(
                                pattern.kind,
                                PatternKind::Ident {
                                    mutable: false,
                                    by_ref: false,
                                    subpattern: None,
                                    ..
                                }
                            ) && self
                                .forwarding_scalar(self.type_registry.lookup_expr(value.span)?) =>
                            {
                                pending.push(Value(value));
                            }
                            StmtKind::Expr { expr, .. } => pending.push(Value(expr)),
                            _ => return None,
                        }
                    }
                    pending.extend(block.expr.as_deref().map(Value));
                }
                Value(value) => match &value.kind {
                    ExprKind::If { .. } | ExprKind::Block(_) => {
                        if !queue_body_structure(value, &mut pending, *remaining)? {
                            return None;
                        }
                    }
                    ExprKind::Paren(inner) => pending.push(Value(inner)),
                    ExprKind::Literal(literal)
                        if matches!(
                            literal.kind,
                            verum_ast::LiteralKind::Int(_) | verum_ast::LiteralKind::Text(_)
                        ) => {}
                    ExprKind::Path(path)
                        if path.as_ident().is_some()
                            && self
                                .forwarding_scalar(self.type_registry.lookup_expr(value.span)?) => {
                    }
                    ExprKind::Field { expr, .. }
                        if is_receiver(expr)
                            && !self.deref_adjustments.contains_key(&value.span) =>
                    {
                        let ty = self.type_registry.lookup_expr(value.span)?;
                        if !self.forwarding_scalar(ty)
                            && !matches!(ty, Type::UnsafeReference { .. } | Type::Pointer { .. })
                        {
                            return None;
                        }
                    }
                    ExprKind::Binary { op, left, right }
                        if !op.is_assignment()
                            && self
                                .source_type_registration
                                .scalar_binary_operands
                                .get(&value.span)
                                == Some(&true) =>
                    {
                        // The operation records both actual operand types, including
                        // simple names inferred by the iterative expression checker.
                        // Compound operands still need their own evaluation checked.
                        for operand in [left, right] {
                            if !matches!(&operand.kind, ExprKind::Path(path) if path.as_ident().is_some())
                            {
                                pending.push(Value(operand));
                            }
                        }
                    }
                    ExprKind::Cast { expr, .. } => {
                        let target = self.type_registry.lookup_expr(value.span)?;
                        if !self.forwarding_scalar(target)
                            && !matches!(target, Type::Pointer { mutable: false, inner } if self.forwarding_scalar(inner))
                        {
                            return None;
                        }
                        pending.push(Value(expr));
                    }
                    ExprKind::InterpolatedString { handler, exprs, .. }
                        if handler.as_str() == "f" && exprs.len() <= *remaining =>
                    {
                        for item in exprs {
                            if !self.forwarding_scalar(self.type_registry.lookup_expr(item.span)?) {
                                return None;
                            }
                            pending.push(Value(item));
                        }
                    }
                    ExprKind::Call {
                        func,
                        args,
                        type_args,
                    } if type_args.is_empty() && args.len() <= *remaining => {
                        let ExprKind::Path(path) = &func.kind else {
                            return None;
                        };
                        let name = &path.as_ident()?.name;
                        let selected = self
                            .type_registry
                            .callable_declaration(value.span)
                            .map(|(_, f)| f);
                        let load = selected
                            .filter(|function| {
                                function.body.is_none() && !has_implicit_call_computation(function)
                            })
                            .and_then(|function| {
                                crate::core_pipeline::extract_intrinsic_name(function)
                            })
                            .and_then(|op| lookup_intrinsic(&op))
                            .is_some_and(|entry| {
                                matches!(
                                    entry.intrinsic.strategy,
                                    CodegenStrategy::OpcodeWithSize(
                                        verum_vbc::instruction::Opcode::AtomicLoad,
                                        _
                                    )
                                )
                            });
                        // A diverging branch cannot yield the exclusive reference.
                        // Verify evaluation of its owned diagnostic as well.
                        let builtin = self
                            .ctx
                            .env
                            .lookup(name)
                            .is_some_and(|scheme| scheme.builtin_trap_arity == Some(1))
                            && self.source_allows_builtin_trap(name);
                        let declared = selected.is_some_and(|function| {
                            function.body.is_some()
                                && !function.is_method()
                                && !function.is_unsafe
                                && !has_implicit_call_computation(function)
                        }) && matches!(self.type_registry.lookup_call_target(value.span),
                                Some(Type::Function { params, return_type, .. })
                                    if params.as_slice() == [Type::Text] && **return_type == Type::Never);
                        let terminal = args.len() == 1 && (builtin || declared);
                        if !load && !terminal {
                            return None;
                        }
                        pending.extend(args.iter().map(Value));
                    }
                    _ => return None,
                },
                _ => return None,
            }
            if pending.len() > *remaining {
                return None;
            }
        }
        Some(())
    }
}
