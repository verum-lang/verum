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
pub(super) fn stored_field(checker: &TypeChecker, span: Span, result: &Type, subject: &Type) -> Option<Text> {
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

// A discarded observation contributes no storage writes when its only
// operand is a literal or an ordinary scalar read. Keep that operand in the
// graph for the selected receiver's structural field checks. References,
// callbacks, conversions and nested calls still need their own derivations.
fn observes_value(checker: &TypeChecker, body: &ReturnedValue, index: usize) -> bool {
    let Node::SelectedCall { span, receiver: None, arguments } = &body.nodes[index] else {
        return false;
    };
    let [input] = arguments.as_slice() else { return false };
    let Some(formal) = checker.type_registry.builtin_value_observer_input(*span) else {
        return false;
    };
    let ty = checker.unifier.apply(formal);
    match body.nodes.get(*input) {
        Some(Node::Literal(actual)) => {
            actual == &ty && (checker.forwarding_scalar(&ty) || ty == Type::Text)
        }
        Some(Node::Field { source, .. }) => {
            matches!(body.nodes.get(*source), Some(Node::Receiver)) && checker.forwarding_scalar(&ty)
        }
        _ => false,
    }
}

pub(super) fn observe(checker: &mut TypeChecker, body: &mut ReturnedValue) {
    let mut remaining = MAX_RETURNED_VALUE_STEPS;
    if charge(&mut remaining, body.locals.len()).is_none() {
        return;
    }
    let discarded: Set<_> = body.locals.iter().copied().collect();
    let mut observations = Set::new();
    for index in 0..body.nodes.len() {
        if charge(&mut remaining, 1).is_none() {
            return;
        }
        if index != body.result && discarded.contains(&index) && observes_value(checker, body, index) {
            body.nodes[index] = Node::Literal(Type::Unit);
            observations.insert(index);
            continue;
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
    // The unit result owns no cleanup. In particular this does not erase
    // writes or any other discarded values from the borrowed-result proof.
    body.locals.retain(|index| !observations.contains(index));
}

impl TypeChecker {
    /// A raw notification's owner supplies callbacks which retain and retire
    /// the backing data. An independently retained handle can outlive the
    /// original Waker and the Context from which it was read.
    pub(in crate::infer) fn retains_owned_waker(&mut self, site: Span, result: &Type) -> bool {
        self.check_owned_waker_clone(site, result).is_some()
    }

    fn check_owned_waker_clone(&mut self, site: Span, result: &Type) -> Option<()> {
        let (name, []) = self.conversion_nominal_head(result)? else {
            return None;
        };
        if name != "core.async.waker.Waker" {
            return None;
        }
        let (owner, selected) = self.type_registry.callable_declaration(site)?.clone();
        if owner != "core.async.waker"
            || selected.name.name != "clone"
            || !selected.generics.is_empty()
            || !crate::infer::callable_properties::has_explicit_source_semantics(&selected)
            || !matches!(selected.params.as_slice(), [p] if matches!(p.kind, FunctionParamKind::SelfRef))
        {
            return None;
        }
        let Type::Reference {
            mutable: false,
            inner,
        } = self.type_registry.declared_receiver(site)?
        else {
            return None;
        };
        if !self.types_equivalent(inner, result) {
            return None;
        }
        let (module, declaration) = self.source_receiver_declaration(result)?;
        if module.path.to_string() != owner.as_str() || declaration.name.name != "Waker" {
            return None;
        }
        let verum_ast::decl::TypeDeclBody::Record(fields) = &declaration.body else {
            return None;
        };
        let [raw_slot] = fields.as_slice() else {
            return None;
        };
        if raw_slot.name.name != "raw"
            || !matches!(raw_slot.visibility, verum_ast::decl::Visibility::Private)
        {
            return None;
        }
        let mut remaining = MAX_RETURNED_VALUE_STEPS.checked_sub(module.ast.items.len())?;
        let mut boundaries = 0;
        for implementation in self.find_impl_blocks_for_type(&module.ast, "Waker") {
            if !matches!(implementation.kind, verum_ast::decl::ImplKind::Inherent(_)) {
                continue;
            }
            charge(&mut remaining, implementation.items.len())?;
            for item in &implementation.items {
                if let verum_ast::decl::ImplItemKind::Function(f) = &item.kind
                    && f.name.name == "from_raw"
                {
                    if !f.is_unsafe {
                        return None;
                    }
                    boundaries += 1;
                }
            }
        }
        if boundaries != 1 {
            return None;
        }
        let FunctionBody::Block(block) = selected.body.as_ref()? else {
            return None;
        };
        let (invoke, bindings) = block.stmts.split_last()?;
        let [read_raw, read_table, read_callback] = bindings else {
            return None;
        };
        let (raw_name, raw) = plain_local(read_raw)?;
        let (table_name, table) = plain_local(read_table)?;
        let (callback_name, callback) = plain_local(read_callback)?;
        if !reads_waker_field(raw, None, "raw")
            || !reads_waker_field(table, Some(raw_name), "vtable")
            || !reads_waker_field(callback, Some(table_name), "clone")
        {
            return None;
        }
        charge(&mut remaining, block.stmts.len())?;
        let mut locals = Map::new();
        for stmt in bindings {
            let (binding, value) = plain_local(stmt)?;
            let ty = field_value(self, value, result, &locals, &mut remaining)?;
            if !scoped_copy(self, &ty, site, &mut remaining)
                || locals.insert(binding.clone(), ty).is_some()
            {
                return None;
            }
        }
        let (fresh, value) = plain_local(invoke)?;
        let ExprKind::Call {
            func,
            args,
            type_args,
        } = &unparen(value).kind
        else {
            return None;
        };
        let ExprKind::Path(callback) = &unparen(func).kind else {
            return None;
        };
        if &callback.as_ident()?.name != callback_name {
            return None;
        }
        if !type_args.is_empty() || locals.contains_key(fresh) {
            return None;
        }
        let Type::Function {
            params,
            return_type,
            contexts,
            type_params,
            ..
        } = field_value(self, func, result, &locals, &mut remaining)?
        else {
            return None;
        };
        let ([argument], [formal]) = (args.as_slice(), params.as_slice()) else {
            return None;
        };
        if !reads_waker_field(argument, Some(raw_name), "data") {
            return None;
        }
        let input = field_value(self, argument, result, &locals, &mut remaining)?;
        if !type_params.is_empty()
            || contexts.as_ref().is_some_and(|c| !c.is_empty())
            || !matches!(&input, Type::UnsafeReference {mutable: false, inner} if self.has_registered_scalar_storage(inner))
            || !self.types_equivalent(&input, formal)
        {
            return None;
        }
        let ExprKind::Record {
            path: record,
            fields,
            base: None,
        } = &unparen(block.expr.as_deref()?).kind
        else {
            return None;
        };
        let [field] = fields.as_slice() else {
            return None;
        };
        let ExprKind::Path(path) = &unparen(field.value.as_ref()?).kind else {
            return None;
        };
        if !field.attributes.is_empty()
            || &path.as_ident()?.name != fresh
            || field.name.name != "raw"
            || record.as_ident()?.name != "Waker"
        {
            return None;
        }
        self.types_equivalent(
            &self.lookup_field_type(result, &field.name.name)?,
            &return_type,
        )
        .then_some(())
    }
}

fn reads_waker_field(expr: &Expr, local: Option<&Text>, field_name: &str) -> bool {
    let ExprKind::Field { expr: base, field } = &unparen(expr).kind else {
        return false;
    };
    let ExprKind::Path(base) = &unparen(base).kind else {
        return false;
    };
    field.name == field_name
        && match local {
            Some(local) => base.as_ident().is_some_and(|name| &name.name == local),
            None => matches!(
                base.segments.as_slice(),
                [verum_ast::PathSegment::SelfValue]
            ),
        }
}

pub(super) fn plain_local(stmt: &verum_ast::Stmt) -> Option<(&Text, &Expr)> {
    if !stmt.attributes.is_empty() {
        return None;
    }
    let StmtKind::Let {
        pattern,
        value: Some(value),
        ..
    } = &stmt.kind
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
    Some((&name.name, value))
}
