//! A guard lends exclusive access using its own lifetime. The shared
//! object that contains the protected field only has to remain alive.
use super::*;
use verum_ast::{FunctionParamKind, PathSegment, expr::UnOp};

enum GuardAccess<'a> {
    Forward(&'a Expr),
    Field {
        owner: &'a Text,
        data: &'a Text,
        place: &'a Expr,
        address: &'a Expr,
        mutable_address: &'a Expr,
    },
    IntrinsicField {
        owner: &'a Text,
        data: &'a Text,
        place: &'a Expr,
        shared_ref: &'a Expr,
        call: &'a Expr,
    },
}

fn unparen(mut expression: &Expr) -> &Expr {
    while let ExprKind::Paren(inner) = &expression.kind {
        expression = inner;
    }
    expression
}

fn is_self(expression: &Expr) -> bool {
    matches!(&unparen(expression).kind, ExprKind::Path(path)
        if matches!(path.segments.as_slice(), [PathSegment::SelfValue]))
}

fn access(declaration: &FunctionDecl) -> Option<GuardAccess<'_>> {
    if !has_explicit_source_semantics(declaration)
        || !declaration.generics.is_empty()
        || !matches!(declaration.params.as_slice(), [p] if matches!(p.kind, FunctionParamKind::SelfRefMut))
    {
        return None;
    }
    let tail = unparen(TypeChecker::source_forwarding_expression(declaration)?);
    if let ExprKind::MethodCall {
        receiver,
        args,
        type_args,
        ..
    } = &tail.kind
    {
        return (args.is_empty() && type_args.is_empty() && is_self(receiver))
            .then_some(GuardAccess::Forward(tail));
    }
    let ExprKind::Unsafe(block) = &tail.kind else {
        return None;
    };
    if !block.stmts.is_empty() {
        return None;
    }
    let inner = unparen(block.expr.as_deref()?);
    if let ExprKind::MetaFunction {
        name,
        args,
        parenthesized: true,
    } = &inner.kind
    {
        let [_, shared_ref_arg] = args.as_slice() else {
            return None;
        };
        let op_name = super::callable_properties::intrinsic_operation_name(&name.name, args)?;
        if !matches!(
            verum_vbc::intrinsics::lookup_intrinsic(&op_name)?.intrinsic.strategy,
            verum_vbc::intrinsics::registry::CodegenStrategy::InlineSequence(
                verum_vbc::intrinsics::registry::InlineSequenceId::ExclusiveMutRef
            )
        ) {
            return None;
        }
        let shared_ref = unparen(shared_ref_arg);
        let ExprKind::Unary {
            op: UnOp::Ref,
            expr,
        } = &shared_ref.kind
        else {
            return None;
        };
        let place = unparen(expr);
        let ExprKind::Field { expr, field: data } = &place.kind else {
            return None;
        };
        let ExprKind::Field { expr, field: owner } = &unparen(expr).kind else {
            return None;
        };
        return is_self(expr).then_some(GuardAccess::IntrinsicField {
            owner: &owner.name,
            data: &data.name,
            place,
            shared_ref,
            call: inner,
        });
    }
    let ExprKind::Unary {
        op: UnOp::RefMut,
        expr,
    } = &inner.kind
    else {
        return None;
    };
    let ExprKind::Unary {
        op: UnOp::Deref,
        expr,
    } = &unparen(expr).kind
    else {
        return None;
    };
    let mutable_address = unparen(expr);
    let ExprKind::Cast { expr, .. } = &mutable_address.kind else {
        return None;
    };
    let address = unparen(expr);
    let ExprKind::Cast { expr, .. } = &address.kind else {
        return None;
    };
    let ExprKind::Unary {
        op: UnOp::Ref,
        expr,
    } = &unparen(expr).kind
    else {
        return None;
    };
    let place = unparen(expr);
    let ExprKind::Field { expr, field: data } = &place.kind else {
        return None;
    };
    let ExprKind::Field { expr, field: owner } = &unparen(expr).kind else {
        return None;
    };
    is_self(expr).then_some(GuardAccess::Field {
        owner: &owner.name,
        data: &data.name,
        place,
        address,
        mutable_address,
    })
}

impl TypeChecker {
    pub(in crate::infer) fn lends_guarded_field(&self, span: Span) -> bool {
        self.checked_guard_field(span).is_some()
    }

    fn checked_guard_field(&self, span: Span) -> Option<()> {
        // The enclosing proof owns the traversal. Checking an accessor body
        // must never start a second traversal on the Rust call stack.
        if self.source_type_registration.checking_callable_evidence {
            return None;
        }
        let Type::Reference {
            mutable: true,
            inner: receiver,
        } = self.type_registry.declared_receiver(span)?
        else {
            return None;
        };
        let Type::Function {
            params,
            contexts,
            return_type,
            ..
        } = self.type_registry.lookup_call_target(span)?
        else {
            return None;
        };
        let Type::Reference {
            mutable: true,
            inner: output,
        } = return_type.as_ref()
        else {
            return None;
        };
        if !params.is_empty()
            || contexts
                .as_ref()
                .is_some_and(|required| !required.is_empty())
            || self.carries_stored_loan(output)
        {
            return None;
        }
        let (key, _) = self.conversion_nominal_head(receiver)?;
        let resource = self
            .source_type_registration
            .completed_declaration(&key)?
            .resource_discipline();
        if !matches!(
            resource,
            verum_common::ResourceDiscipline::Affine | verum_common::ResourceDiscipline::Linear
        ) {
            return None;
        }
        let fields = self.resolve_to_record_type(receiver)?;
        if !fields
            .values()
            .any(|field| matches!(field, Type::Reference { mutable: false, .. }))
        {
            return None;
        }
        let (owner, declaration) = self.type_registry.callable_declaration(span)?;
        access(declaration)?;
        let mut selected = self.selected_callable_source(span, owner, declaration)?;
        let source = selected.source.clone();
        let mut remaining = MAX_SOURCE_CALL_STEPS.checked_sub(source.module().items.len())?;
        let graph = Shared::new(parking_lot::RwLock::new(
            self.module_registry.read().clone(),
        ));
        let mut checker = self.prepare_callable_evidence(owner, source.module(), &graph)?;
        let mut visited = Set::new();
        loop {
            let declaration = selected.declaration();
            let access = access(declaration)?;
            let module = selected.source.module();
            let ItemKind::Impl(implementation) = &module.items.get(selected.item)?.kind else {
                return None;
            };
            remaining = remaining.checked_sub(1 + implementation.items.len())?;
            if !visited.insert(selected.identity()) {
                return None;
            }
            checker.type_registry.clear();
            checker.deref_adjustments.clear();
            checker
                .check_selected_impl_member(implementation, declaration)
                .ok()?;
            if !checker.take_deferred_errors().is_empty()
                || !checker.diagnostic_sources().is_empty()
                || checker.diagnostics().iter().any(|d| d.is_error())
            {
                return None;
            }
            match access {
                GuardAccess::Forward(call) => {
                    let (next_owner, next) =
                        checker.type_registry.callable_declaration(call.span)?;
                    if next_owner != owner {
                        return None;
                    }
                    remaining = remaining.checked_sub(module.items.len())?;
                    selected = checker.selected_callable_source(call.span, owner, next)?;
                }
                GuardAccess::Field {
                    owner,
                    data,
                    place,
                    address,
                    mutable_address,
                } => {
                    let Type::Reference {
                        mutable: false,
                        inner,
                    } = self.lookup_field_type(receiver, owner)?
                    else {
                        return None;
                    };
                    let field = self.lookup_field_type(&inner, data)?;
                    if !self.types_equivalent(&field, output) {
                        return None;
                    }
                    let pointee = |expression: &Expr, writable| match checker
                        .type_registry
                        .lookup_expr(expression.span)?
                    {
                        Type::Pointer { mutable, inner }
                        | Type::UnsafeReference { mutable, inner }
                            if *mutable == writable =>
                        {
                            Some(inner.as_ref())
                        }
                        _ => None,
                    };
                    let read = pointee(address, false)?;
                    let write = pointee(mutable_address, true)?;
                    let source_field = checker.type_registry.lookup_expr(place.span)?;
                    return (checker.types_equivalent(read, write)
                        && checker.types_equivalent(read, source_field))
                    .then_some(());
                }
                GuardAccess::IntrinsicField {
                    owner,
                    data,
                    place,
                    shared_ref,
                    call,
                } => {
                    let Type::Reference {
                        mutable: false,
                        inner,
                    } = self.lookup_field_type(receiver, owner)?
                    else {
                        return None;
                    };
                    let field = self.lookup_field_type(&inner, data)?;
                    if !self.types_equivalent(&field, output) {
                        return None;
                    }
                    let shared_ty = checker
                        .unifier
                        .apply(checker.type_registry.lookup_expr(shared_ref.span)?);
                    let Type::Reference {
                        mutable: false,
                        inner: read,
                    } = shared_ty
                    else {
                        return None;
                    };
                    let call_ty = checker
                        .unifier
                        .apply(checker.type_registry.lookup_expr(call.span)?);
                    let Type::Reference {
                        mutable: true,
                        inner: write,
                    } = call_ty
                    else {
                        return None;
                    };
                    let source_field = checker
                        .unifier
                        .apply(checker.type_registry.lookup_expr(place.span)?);
                    return (checker.types_equivalent(&read, &write)
                        && checker.types_equivalent(&read, &source_field))
                    .then_some(());
                }
            }
        }
    }
}
