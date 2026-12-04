use super::{
    MAX_RETURNED_VALUE_STEPS, ReturnedValue, ReturnedValueNode as Node, TypeChecker, unparen,
};
use crate::Type;
use verum_ast::{
    Expr, ExprKind, FunctionBody, FunctionParamKind, PatternKind, Span, StmtKind, TypeKind,
};
use verum_common::{List, Map, Set, Text};

fn charge(remaining: &mut usize, amount: usize) -> Option<()> {
    *remaining = remaining.checked_sub(amount)?;
    Some(())
}

// A checked shared accessor that returns its stored reference is the same
// projection as reading that field in the caller's borrowed-result proof.
fn stored_field(checker: &TypeChecker, span: Span, result: &Type, subject: &Type) -> Option<Text> {
    if !matches!(result, Type::Reference { mutable: false, .. }) {
        return None;
    }
    let body = checker.type_registry.returned_value(span)?;
    if !body.locals.is_empty() || !body.writes.is_empty() || body.result != 1 {
        return None;
    }
    let [Node::Receiver, Node::Field { source: 0, name }] = body.nodes.as_slice() else {
        return None;
    };
    let ty = checker.lookup_field_type(subject, name)?;
    checker.types_equivalent(&ty, result).then(|| name.clone())
}

// Follow only ordinary inline record fields. The only value allowed to denote
// the shared receiver itself is the base of a field read.
fn field_value(
    checker: &TypeChecker,
    expr: &Expr,
    subject: &Type,
    locals: &Map<Text, Type>,
    remaining: &mut usize,
) -> Option<Type> {
    let mut current = unparen(expr);
    let mut path = List::new();
    while let ExprKind::Field { expr, field } = &current.kind {
        charge(remaining, 1)?;
        path.push(&field.name);
        current = unparen(expr);
    }
    charge(remaining, 1)?;
    let ExprKind::Path(base) = &current.kind else {
        return None;
    };
    let mut ty = match base.segments.as_slice() {
        [verum_ast::PathSegment::SelfValue] if !path.is_empty() => subject.clone(),
        [verum_ast::PathSegment::Name(name)] => locals.get(&name.name)?.clone(),
        _ => return None,
    };
    for field in path.into_iter().rev() {
        if checker.reference_mode(&ty, current.span).ok()?.is_some() {
            return None;
        }
        ty = checker
            .unifier
            .apply(&checker.lookup_field_type(&ty, field)?);
    }
    Some(ty)
}

fn argument_data(checker: &TypeChecker, ty: &Type) -> bool {
    let scalar = |value: &Type| {
        matches!(value, Type::Bool | Type::Int | Type::Float | Type::Char)
            || checker.has_registered_scalar_storage(value) && !checker.carries_stored_loan(value)
    };
    scalar(ty) || matches!(ty, Type::UnsafeReference { mutable: false, inner } if scalar(inner))
}

// The original still holds every callable when the temporary copies retire.
// Checked references and records with custom destruction require a separate proof.
fn scoped_copy(checker: &mut TypeChecker, ty: &Type, span: Span, remaining: &mut usize) -> bool {
    let mut pending = List::from_single(ty.clone());
    let mut seen = Set::new();
    while let Some(ty) = pending.pop() {
        if charge(remaining, 1).is_none() {
            return false;
        }
        if argument_data(checker, &ty) || matches!(ty, Type::Function { .. }) {
            continue;
        }
        let Some((name, args)) = checker.conversion_nominal_head(&ty) else {
            return false;
        };
        if !args.is_empty() {
            return false;
        }
        if !seen.insert(name) {
            continue;
        }
        if !checker.write_value_has_no_selected_drop(&ty, span) {
            return false;
        }
        let Some(fields) = checker.resolve_to_record_type(&ty) else {
            return false;
        };
        if fields.len() > remaining.saturating_sub(pending.len()) {
            return false;
        }
        pending.extend(fields.into_values());
    }
    true
}

// A selected observer may invoke a stored callback with its stored scalar or
// manually managed data. Both values are copied. The callback never receives
// the address of the observed record, one of its fields or the polling input.
fn calls_stored_callback(
    checker: &mut TypeChecker,
    span: Span,
    subject: &Type,
    remaining: &mut usize,
) -> Option<()> {
    let (owner, selected) = checker.type_registry.callable_declaration(span)?.clone();
    if !crate::infer::callable_properties::has_explicit_source_semantics(&selected)
        || !selected.generics.is_empty()
        || selected.params.len() != 1
        || !matches!(selected.params[0].kind, FunctionParamKind::SelfRef)
    {
        return None;
    }
    let FunctionBody::Block(block) = selected.body.as_ref()? else {
        return None;
    };
    if block.expr.is_some() {
        return None;
    }
    charge(remaining, block.stmts.len())?;
    let (last, bindings) = block.stmts.split_last()?;
    if !last.attributes.is_empty() {
        return None;
    }
    let StmtKind::Expr { expr, .. } = &last.kind else {
        return None;
    };
    let ExprKind::Call {
        func,
        args,
        type_args,
    } = &unparen(expr).kind
    else {
        return None;
    };
    if !type_args.is_empty() {
        return None;
    }
    charge(remaining, args.len())?;
    let mut locals = Map::new();
    for binding in bindings {
        if !binding.attributes.is_empty() {
            return None;
        }
        let StmtKind::Let {
            pattern,
            ty,
            value: Some(value),
        } = &binding.kind
        else {
            return None;
        };
        let PatternKind::Ident {
            name,
            mutable: false,
            by_ref: false,
            subpattern: None,
        } = &pattern.kind
        else {
            return None;
        };
        let field = field_value(checker, value, subject, &locals, remaining)?;
        if let Some(annotation) = ty {
            let TypeKind::Path(path) = &annotation.kind else {
                return None;
            };
            let annotated =
                TypeChecker::source_type_declaration_key(&owner, path.as_ident()?.as_str());
            if checker.conversion_nominal_head(&field)?.0 != annotated {
                return None;
            }
        }
        if !scoped_copy(checker, &field, span, remaining)
            || locals.insert(name.name.clone(), field).is_some()
        {
            return None;
        }
    }
    let Type::Function {
        params,
        return_type,
        contexts,
        type_params,
        ..
    } = field_value(checker, func, subject, &locals, remaining)?
    else {
        return None;
    };
    if *return_type != Type::Unit
        || params.len() != args.len()
        || !type_params.is_empty()
        || contexts.as_ref().is_some_and(|c| !c.is_empty())
    {
        return None;
    }
    for (arg, formal) in args.iter().zip(&params) {
        let actual = field_value(checker, arg, subject, &locals, remaining)?;
        if !argument_data(checker, &actual) || !checker.types_equivalent(&actual, formal) {
            return None;
        }
    }
    Some(())
}

pub(super) fn observe(checker: &mut TypeChecker, body: &mut ReturnedValue) {
    let mut remaining = MAX_RETURNED_VALUE_STEPS;
    if charge(&mut remaining, body.locals.len()).is_none() {
        return;
    }
    let discarded: Set<_> = body.locals.iter().copied().collect();
    for index in 0..body.nodes.len() {
        if charge(&mut remaining, 1).is_none() {
            return;
        }
        let Node::SelectedCall {
            span,
            receiver: Some(input),
            arguments,
        } = &body.nodes[index]
        else {
            continue;
        };
        if !arguments.is_empty() {
            continue;
        }
        let (span, input) = (*span, *input);
        let Some(Type::Reference {
            mutable: false,
            inner,
        }) = checker.type_registry.declared_receiver(span).cloned()
        else {
            continue;
        };
        let Some(Type::Function {
            params,
            return_type,
            contexts,
            ..
        }) = checker.type_registry.lookup_call_target(span).cloned()
        else {
            continue;
        };
        if !params.is_empty() || contexts.as_ref().is_some_and(|c| !c.is_empty()) {
            continue;
        }
        if let Some(name) = stored_field(checker, span, &return_type, &inner) {
            body.nodes[index] = Node::Field {
                source: input,
                name,
            };
        } else if *return_type == Type::Unit
            && discarded.contains(&index)
            && let Some(Node::Field { source, .. }) = body.nodes.get(input)
            && matches!(body.nodes.get(*source), Some(Node::Parameter(_)))
            && calls_stored_callback(checker, span, &inner, &mut remaining).is_some()
        {
            body.nodes[index] = Node::Tuple(List::new());
        }
    }
}
