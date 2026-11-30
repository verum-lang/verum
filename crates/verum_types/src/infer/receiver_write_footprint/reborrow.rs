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
    let StmtKind::Let { pattern, ty: None, value: Some(initializer) } = &first.kind else { return None };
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

    /// The field retains its original exclusive loan. Each dynamic call may
    /// change its referent, but can receive only owned, loan-free values and
    /// cannot lend an alias onward. No other expression can access this receiver.
    pub(super) fn isolated_reborrow_body(&self, declaration: &FunctionDecl, referent: &Type, remaining: &mut usize) -> Option<()> {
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
                        if matches!(&receiver.kind, ExprKind::Path(path) if path.as_ident().is_some_and(|name| &name.name == binding.name)) {
                            let selected = self.type_registry.bound_member(value.span)?;
                            let Type::Function { params, return_type, contexts: None, .. } = self.type_registry.lookup_call_target(value.span)? else { return None };
                            if !matches!(selected.kind, ReceiverKind::SelfRef | ReceiverKind::SelfMut)
                                || selected.name != method.name || !self.types_equivalent(&selected.receiver, referent)
                                || params.len() != args.len() || params.iter().any(|ty| self.may_supply_call_borrow(&self.unifier.apply(ty)))
                                || self.may_supply_call_borrow(&self.unifier.apply(return_type)) { return None; }
                        } else {
                            pending.push(Value(receiver));
                        }
                        pending.extend(args.iter().map(Value));
                    }
                    _ => return None,
                },
            }
            if pending.len() > *remaining { return None; }
        }
        Some(())
    }
}
