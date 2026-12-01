use super::*;
use crate::core_metadata::ReceiverKind;
use verum_ast::ty::TypeKind;

fn simple_annotation(ty: &verum_ast::Type) -> bool {
    matches!(ty.kind, TypeKind::Bool | TypeKind::Int | TypeKind::Float | TypeKind::Char | TypeKind::Text | TypeKind::Unit | TypeKind::Path(_))
}

struct Reborrow<'a> {
    name: &'a Text,
    field: &'a Text,
    initializer: &'a Expr,
    block: &'a Block,
}

fn first_reborrow(declaration: &FunctionDecl) -> Option<Reborrow<'_>> {
    let FunctionBody::Block(block) = declaration.body.as_ref()? else { return None };
    let first = block.stmts.first()?;
    let StmtKind::Let { pattern, ty, value: Some(initializer) } = &first.kind else { return None };
    if ty.as_ref().is_some_and(|ty| !matches!(&ty.kind,
        TypeKind::Reference { mutable: true, inner } if simple_annotation(inner))) {
        return None;
    }
    let PatternKind::Ident { name, mutable: false, by_ref: false, subpattern: None } = &pattern.kind else { return None };
    let ExprKind::Unary { op: UnOp::RefMut, expr } = &initializer.kind else { return None };
    let ExprKind::Unary { op: UnOp::Deref, expr } = &expr.kind else { return None };
    let ExprKind::Field { expr, field } = &expr.kind else { return None };
    (first.attributes.is_empty() && is_receiver(expr)).then_some(Reborrow {
        name: &name.name, field: &field.name, initializer, block,
    })
}

impl TypeChecker {
    pub(super) fn dynamic_field_reborrow(&mut self, receiver: &Type, declaration: &FunctionDecl) -> Option<Type> {
        let binding = first_reborrow(declaration)?;
        let Type::Reference { mutable: true, inner } = self.lookup_field_type(receiver, binding.field)? else { return None };
        matches!(inner.as_ref(), Type::DynProtocol { .. }).then(|| *inner)
    }

    /// Decide this in the caller, which owns the concrete type arguments.
    /// An implementation with reference-bearing storage can retain a loan it
    /// receives, even when it leaves the receiver's reference slot intact.
    pub(super) fn closed_storage_reborrow(
        &mut self, receiver: &Type, declaration: &FunctionDecl, params: &[Type],
        result: &Type, span: Span,
    ) -> bool {
        let Some(binding) = first_reborrow(declaration) else { return false; };
        let Some(Type::Reference { mutable: true, inner }) = self.lookup_field_type(receiver, binding.field) else {
            return false;
        };
        if self.may_supply_call_borrow(&inner) || !self.footprint_cleanup(&inner, span)
            || self.may_return_input_loan(result)
            || !self.footprint_cleanup(result, span)
            || declaration.generics.iter().any(|g| !matches!(g.kind, verum_ast::ty::GenericParamKind::Type { .. }))
        {
            return false;
        }
        params.iter().all(|param| {
            let value = match param {
                Type::Reference { mutable: false, inner } => inner.as_ref(),
                value => value,
            };
            !self.may_supply_call_borrow(value) && self.footprint_cleanup(value, span)
        })
    }

    // Updating a scalar field with built-in scalar operations exposes no
    // address into the receiver. A user operator or method needs its own proof.
    fn isolated_scalar_update(&self, left: &Expr, right: &Expr, remaining: &mut usize) -> Option<()> {
        let ExprKind::Field { expr: owner, .. } = &left.kind else { return None; };
        if !is_receiver(owner) { return None; }
        let mut pending = List::from_iter([left, right]);
        while let Some(value) = pending.pop() {
            *remaining = remaining.checked_sub(1)?;
            if !self.forwarding_scalar(self.type_registry.lookup_expr(value.span)?)
                || self.deref_adjustments.contains_key(&value.span) { return None; }
            match &value.kind {
                ExprKind::Literal(_) => (),
                ExprKind::Field { expr, .. } if is_receiver(expr) => (),
                ExprKind::Paren(inner) => pending.push(inner),
                ExprKind::Binary { op, left, right } if !op.is_assignment()
                    && self.source_type_registration.scalar_binary_operands.get(&value.span) == Some(&true) =>
                {
                    pending.extend([left.as_ref(), right.as_ref()]);
                }
                _ => return None,
            }
        }
        Some(())
    }

    /// Only the first reborrow can expose the receiver's borrowed storage.
    /// An open dynamic referent accepts only loan-free values. For a closed
    /// concrete referent, a checked protocol method may also receive the
    /// original loan as an explicit argument.
    pub(super) fn isolated_reborrow_body(&self, declaration: &FunctionDecl, dynamic_referent: Option<&Type>, remaining: &mut usize) -> Option<()> {
        use BodyNode::{Block as Body, Expression as Value, Pattern as Binding};
        let binding = first_reborrow(declaration)?;
        let mut pending = List::from_single(Body(binding.block));
        while let Some(node) = pending.pop() {
            *remaining = remaining.checked_sub(1)?;
            match node {
                Body(block) => {
                    if block.stmts.len() > *remaining { return None; }
                    for stmt in &block.stmts {
                        if !stmt.attributes.is_empty() { return None; }
                        match &stmt.kind {
                            StmtKind::Let { pattern, ty, value: Some(value) } => {
                                if std::ptr::eq(value, binding.initializer) { continue; }
                                if ty.as_ref().is_some_and(|ty| !simple_annotation(ty)) { return None; }
                                pending.extend([Binding(pattern), Value(value)]);
                            }
                            StmtKind::Expr { expr, .. } => pending.push(Value(expr)),
                            StmtKind::Empty => (),
                            _ => return None,
                        }
                    }
                    pending.extend(block.expr.as_deref().map(Value));
                }
                Binding(pattern) => queue_body_pattern(pattern, Some(binding.name), &mut pending, *remaining)?,
                Value(value) if queue_body_structure(value, &mut pending, *remaining)? => (),
                Value(value) => match &value.kind {
                    ExprKind::Path(path) if path.segments.iter().all(|segment| match segment {
                        PathSegment::SelfValue => false,
                        PathSegment::Name(name) => &name.name != binding.name,
                        _ => true,
                    }) => (),
                    ExprKind::Literal(_) | ExprKind::Continue { .. } => (),
                    ExprKind::Unary { expr, .. } | ExprKind::Paren(expr) | ExprKind::Try(expr)
                    | ExprKind::Field { expr, .. } => pending.push(Value(expr)),
                    ExprKind::Cast { expr, ty } if simple_annotation(ty) => pending.push(Value(expr)),
                    ExprKind::Binary { op: verum_ast::BinOp::Assign, left, right }
                        if dynamic_referent.is_none() && rooted_in_receiver(left) =>
                    {
                        self.isolated_scalar_update(left, right, remaining)?;
                    }
                    ExprKind::Binary { left, right, .. } | ExprKind::Index { expr: left, index: right } =>
                        pending.extend([Value(left), Value(right)]),
                    ExprKind::InterpolatedString { handler, exprs, .. } if handler.as_str() == "f" && exprs.len() <= *remaining =>
                        pending.extend(exprs.iter().map(Value)),
                    ExprKind::Return(value) | ExprKind::Break { value, .. } => pending.extend(value.as_deref().map(Value)),
                    ExprKind::Call { func, args, type_args } if args.len() <= *remaining && type_args.is_empty() => {
                        pending.push(Value(func));
                        pending.extend(args.iter().map(Value));
                    }
                    ExprKind::MethodCall { receiver, method, args, type_args } if args.len() <= *remaining && type_args.is_empty() => {
                        let alias = |expr: &Expr| matches!(&expr.kind, ExprKind::Path(path)
                            if path.as_ident().is_some_and(|name| &name.name == binding.name));
                        let uses_receiver = alias(receiver);
                        if !uses_receiver && !args.iter().any(alias) {
                            pending.push(Value(receiver));
                            pending.extend(args.iter().map(Value));
                            if pending.len() > *remaining { return None; }
                            continue;
                        }
                        // Reach the checked bound member. A callable captured
                        // in a local or an unrelated overload has no authority.
                        let selected = self.type_registry.bound_member(value.span)?;
                        let Type::Function { params, return_type, contexts: None, .. } =
                            self.type_registry.lookup_call_target(value.span)? else { return None; };
                        if !matches!(selected.kind, ReceiverKind::SelfRef | ReceiverKind::SelfMut)
                            || selected.name != method.name || params.len() != args.len()
                        { return None; }
                        if let Some(referent) = dynamic_referent {
                            if !uses_receiver || !self.types_equivalent(&selected.receiver, referent)
                                || params.iter().any(|ty| self.may_supply_call_borrow(&self.unifier.apply(ty)))
                                || self.may_supply_call_borrow(&self.unifier.apply(return_type))
                            { return None; }
                            pending.extend(args.iter().map(Value));
                            if pending.len() > *remaining { return None; }
                            continue;
                        }
                        let loan = self.type_registry.lookup_expr(binding.initializer.span)?;
                        let Type::Reference { mutable: true, inner } = loan else { return None; };
                        if uses_receiver {
                            if self.deref_adjustments.contains_key(&receiver.span)
                                || !self.types_equivalent(inner, &selected.receiver) { return None; }
                        } else {
                            pending.push(Value(receiver));
                        }
                        for (arg, param) in args.iter().zip(params) {
                            if alias(arg) {
                                if !self.types_equivalent(loan, param)
                                    || self.deref_adjustments.contains_key(&arg.span) { return None; }
                            } else {
                                pending.push(Value(arg));
                            }
                        }
                    }
                    _ => return None,
                },
            }
            if pending.len() > *remaining { return None; }
        }
        Some(())
    }
}
