//! Computational bounds come from the callable actually selected by inference.
use super::*;
use crate::computational_properties::{ComputationalProperty, PropertyRequirement, PropertySet};
use verum_ast::visitor::{Visitor, walk_expr, walk_pattern, walk_stmt};
use verum_ast::{FunctionDecl, ItemKind, Pattern, PatternKind};
use verum_vbc::intrinsics::{lookup_intrinsic, registry::IntrinsicCallBound};

use super::atomic_access::AtomicAccess;
mod split_slices;

pub(super) fn intrinsic_operation_name(surface: &str, args: &[Expr]) -> Option<Text> {
    verum_vbc::intrinsics::source::operand_name(surface, args.first()?)
        .map(|name| Text::from(name.as_ref()))
}

/// Diagnose an invalid opcode before its arguments are lowered. Only
/// suggest a unique nearest registered name and bound work on long tokens.
pub(super) fn invalid_vbc_operation(name: Option<&str>, span: verum_ast::Span) -> crate::TypeError {
    use verum_vbc::intrinsics::{INTRINSIC_REGISTRY, source::CELL_OPERATIONS};
    let Some(name) = name.filter(|name| !name.is_empty()) else {
        return crate::TypeError::InvalidVbcOperation {
            message: "expected an operation name as the first argument of `@vbc`".into(),
            help: "Supply a registered opcode identifier without quotes.".into(),
            span,
        };
    };
    let help: Text = if name == "SUM" {
        "Use `TENSOR_REDUCE_ALL` with the sum operation and read element zero with `TENSOR_GET_SCALAR`. Rebuild old bytecode.".into()
    } else {
        let mut closest = None;
        if (3..=96).contains(&name.len()) {
            let mut distance = verum_diagnostics::name_distance::EditDistance::new(name);
            let mut bound = if name.len() < 6 { 1 } else { 2 };
            let mut tied = false;
            for candidate in INTRINSIC_REGISTRY.names().chain(CELL_OPERATIONS.iter().copied()) {
                if let Some(d) = distance.within(candidate, bound) {
                    if d < bound || closest.is_none() {
                        closest = Some(candidate);
                        bound = d;
                        tied = false;
                    } else if closest != Some(candidate) {
                        tied = true;
                    }
                }
            }
            if tied { closest = None; }
        }
        match closest {
            Some(candidate) => format!("Did you mean `{candidate}`?").into(),
            None => "Check the spelling and use an operation registered for this compiler version.".into(),
        }
    };
    let mut shown = Text::new();
    for ch in name.chars().take(96) { shown.push(ch); }
    let suffix = if shown.len() < name.len() { "…" } else { "" };
    crate::TypeError::InvalidVbcOperation {
        message: format!("unknown `@vbc` operation `{shown}{suffix}`").into(), help, span,
    }
}

/// Select an operation only when it is the complete body of this declaration.
/// Extra statements and alternate branches may change the result or write set.
pub(super) fn direct_intrinsic_body(
    declaration: &FunctionDecl,
) -> Option<(&'static verum_vbc::intrinsics::registry::Intrinsic, &[Expr])> {
    let mut expression = match declaration.body.as_ref()? {
        verum_ast::FunctionBody::Block(block) if block.stmts.is_empty() => block.expr.as_deref()?,
        verum_ast::FunctionBody::Expr(expression) => expression,
        _ => return None,
    };
    while let ExprKind::Paren(inner) = &expression.kind {
        expression = inner;
    }
    let ExprKind::MetaFunction {
        name,
        args,
        parenthesized: true,
    } = &expression.kind
    else {
        return None;
    };
    let name = intrinsic_operation_name(name.as_str(), args)?;
    let selected = lookup_intrinsic(&name)?.intrinsic;
    (args.len() == usize::from(selected.param_count) + 1).then(|| (selected, &args.as_slice()[1..]))
}

/// Resolve a forwarded value by its unique lexical parameter binding.
pub(super) fn forwarded_parameter_index(function: &FunctionDecl, mut value: &Expr) -> Option<usize> {
    while let ExprKind::Paren(inner) = &value.kind {
        value = inner;
    }
    let ExprKind::Path(path) = &value.kind else { return None };
    let name = &path.as_ident()?.name;
    let mut matches = function.params.iter().enumerate().filter(|(_, parameter)| {
        matches!(&parameter.kind,
            verum_ast::FunctionParamKind::Regular { pattern, default_value: None, .. }
                if parameter.attributes.is_empty() && matches!(&pattern.kind,
                    PatternKind::Ident { name: formal, by_ref: false, subpattern: None, .. }
                        if &formal.name == name))
    });
    let index = matches.next()?.0;
    matches.next().is_none().then_some(index)
}

/// A checked raw store transfers a whole affine input when its destination
/// and value are distinct parameters. Preparing a copyable place can still
/// invoke Clone and leave its original owner to be retired at function exit.
fn raw_store_parameters(function: &FunctionDecl) -> Option<(usize, usize)> {
    let (operation, [address, value]) = direct_intrinsic_body(function)? else { return None };
    if !operation.is_raw_pointer_store() { return None; }
    let destination = forwarded_parameter_index(function, address)?;
    let incoming = forwarded_parameter_index(function, value)?;
    (destination != incoming).then_some((destination, incoming))
}

pub(super) fn intrinsic_unit_result(declaration: &FunctionDecl) -> Option<Type> {
    if declaration.body.is_some() {
        let (operation, _) = direct_intrinsic_body(declaration)?;
        return (operation.owned_slot_write_carrier().is_some() || operation.is_raw_pointer_store())
            .then_some(Type::Unit);
    }
    let name = crate::core_pipeline::extract_intrinsic_name(declaration)?;
    let operation = lookup_intrinsic(&name)?.intrinsic;
    (operation.implicit_storage_unit()
        && usize::from(operation.param_count) == declaration.params.len()
        && !has_implicit_call_computation(declaration))
        .then_some(Type::Unit)
}

/// A function with no explicit return type whose block body has no tail
/// expression, no value-carrying `return <expr>`/`?`/`throw`, and no top-level
/// diverging statement always evaluates to `Unit`. Publishing `Unit` instead
/// of an unconstrained `Type::Var` prevents imported unit procedures (such as
/// `core.io.stdio.println`) from unifying with arbitrary caller types or
/// triggering false `E312` temporary-escape diagnostics in `match`/`if` arms.
pub(super) fn statement_only_unit_result(declaration: &FunctionDecl) -> Option<Type> {
    if declaration.return_type.is_some()
        || declaration.throws_clause.is_some()
        || declaration.is_generator
    {
        return None;
    }
    let Some(verum_ast::FunctionBody::Block(block)) = declaration.body.as_ref() else {
        return None;
    };
    if block.expr.is_some() {
        return None;
    }
    for stmt in &block.stmts {
        if let verum_ast::StmtKind::Expr { expr, .. } = &stmt.kind
            && top_level_stmt_may_diverge(expr)
        {
            return None;
        }
    }
    no_alternative_return(&block.stmts, None).then_some(Type::Unit)
}

/// A slot constructor must reach its final installation on every successful
/// exit. Earlier code cannot bind, move, or replace the incoming environment.
fn no_alternative_return(statements: &[verum_ast::Stmt], protected: Option<&Text>) -> bool {
    struct ValueReturnScan<'a> {
        protected: Option<&'a Text>,
        uncertain: bool,
        depth: usize,
        budget: usize,
    }
    impl Visitor for ValueReturnScan<'_> {
        fn visit_ident(&mut self, ident: &verum_ast::Ident) {
            if self.protected == Some(&ident.name) { self.uncertain = true; }
        }

        fn visit_item(&mut self, _item: &verum_ast::Item) {}

        fn visit_stmt(&mut self, stmt: &verum_ast::Stmt) {
            if self.uncertain || self.depth >= 64 || self.budget == 0 {
                self.uncertain = true;
                return;
            }
            self.depth += 1;
            self.budget -= 1;
            walk_stmt(self, stmt);
            self.depth -= 1;
        }

        fn visit_expr(&mut self, expr: &Expr) {
            if self.uncertain || self.depth >= 64 || self.budget == 0 {
                self.uncertain = true;
                return;
            }
            match &expr.kind {
                ExprKind::Closure { .. } | ExprKind::Async(_) | ExprKind::Spawn { .. } => {
                    self.uncertain = self.protected.is_some();
                    return;
                }
                ExprKind::Path(path) if self.protected.is_some_and(|input|
                    path.as_ident().is_some_and(|ident| &ident.name == input)) => {
                    self.uncertain = true;
                    return;
                }
                ExprKind::Return(Maybe::Some(_))
                | ExprKind::Throw(_)
                | ExprKind::Try(_)
                | ExprKind::Yield(_) => {
                    self.uncertain = true;
                    return;
                }
                _ => {}
            }
            self.depth += 1;
            self.budget -= 1;
            walk_expr(self, expr);
            self.depth -= 1;
        }
    }
    let mut scan = ValueReturnScan {
        protected,
        uncertain: false,
        depth: 0,
        budget: 2048,
    };
    for stmt in statements {
        scan.visit_stmt(stmt);
        if scan.uncertain { return false; }
    }
    true
}

fn top_level_stmt_may_diverge(mut expr: &Expr) -> bool {
    let mut steps = 0usize;
    while let ExprKind::Paren(inner) = &expr.kind {
        steps += 1;
        if steps > 64 {
            return true;
        }
        expr = inner;
    }
    match &expr.kind {
        ExprKind::Loop { .. } | ExprKind::Return(_) | ExprKind::Throw(_) => true,
        ExprKind::Call { func, .. } => matches!(
            &func.kind,
            ExprKind::Path(path)
                if path.as_ident().is_some_and(|id| matches!(
                    id.name.as_str(),
                    "panic" | "unreachable" | "todo" | "unimplemented" | "abort" | "exit"
                ))
        ),
        _ => false,
    }
}

/// A registered volatile load returns the pointed-to value directly. Its
/// implementation cannot select a mutating method on the result parameter.
pub(super) fn is_volatile_pointee_load(function: &FunctionDecl) -> bool {
    use verum_ast::TypeKind;
    use verum_vbc::intrinsics::registry::{CodegenStrategy, InlineSequenceId};

    if function.body.is_some() || has_implicit_call_computation(function)
        || function.is_variadic || function.is_meta || function.throws_clause.is_some()
    {
        return false;
    }
    let [address] = function.params.as_slice() else { return false };
    let verum_ast::FunctionParamKind::Regular { ty, default_value: None, .. } = &address.kind
        else { return false };
    let TypeKind::VolatilePointer { inner, .. } = &ty.kind else { return false };
    let (TypeKind::Path(pointee), Some(TypeKind::Path(output))) =
        (&inner.kind, function.return_type.as_ref().map(|ty| &ty.kind)) else { return false };
    address.attributes.is_empty()
        && pointee.as_ident().zip(output.as_ident()).is_some_and(|(a, b)| a.name == b.name)
        && crate::core_pipeline::extract_intrinsic_name(function)
            .and_then(|name| lookup_intrinsic(&name))
            .is_some_and(|entry| matches!(entry.intrinsic.strategy,
                CodegenStrategy::InlineSequence(InlineSequenceId::VolatileLoad | InlineSequenceId::VolatileLoadAcquire)))
}

pub(super) fn intrinsic_requirement(name: &str) -> Option<PropertyRequirement> {
    intrinsic_requirement_for_operands(name, &[])
}

fn intrinsic_requirement_for_operands(name: &str, operands: &[verum_vbc::types::TypeId]) -> Option<PropertyRequirement> {
    match lookup_intrinsic(name).map(|info| info.intrinsic.call_bound_for_operands(operands)) {
        Some(IntrinsicCallBound::Pure) => Some(PropertyRequirement::AtMost(PropertySet::pure())),
        Some(IntrinsicCallBound::ValueConstruction) => Some(PropertyRequirement::value_construction()),
        Some(IntrinsicCallBound::Synchronous) => Some(PropertyRequirement::source_callable(false)),
        _ => AtomicAccess::from_intrinsic(name).map(AtomicAccess::properties),
    }
}

/// Only a bodyless declaration can inherit its implementation's bound.
/// Defaults, guards and context lookup can execute additional operations.
fn intrinsic_declaration_bound(function: &FunctionDecl) -> Option<PropertyRequirement> {
    if function.body.is_some() {
        return None;
    }
    let name = crate::core_pipeline::extract_intrinsic_name(function)?;
    if has_implicit_call_computation(function) {
        return Some(PropertyRequirement::Unrestricted);
    }
    Some(intrinsic_requirement(&name).unwrap_or(PropertyRequirement::Unrestricted))
}

/// A bodyless `@intrinsic` declaration supplies checked pure write evidence
/// only when its registry bound is strictly `Pure` (with no implicit call
/// computation) and every declared parameter and return type carries only
/// immutable primitive or slice/array/tuple values (no mutable references,
/// raw pointers, nominal interior-mutable handles, or callbacks).
pub(super) fn checked_pure_intrinsic_declaration(
    function: &FunctionDecl,
    param_types: &[Type],
    return_type: &Type,
) -> bool {
    if !function.is_pure || function.is_meta || function.body.is_some() {
        return false;
    }
    let Some(bound) = intrinsic_declaration_bound(function) else {
        return false;
    };
    if !bound.implies(&PropertyRequirement::declared_function(true, false)) {
        return false;
    }
    param_types.iter().all(is_strictly_immutable_scalar_view)
        && is_strictly_immutable_scalar_view(return_type)
}

fn is_strictly_immutable_scalar_view(ty: &Type) -> bool {
    let mut stack: verum_common::List<&Type> = verum_common::List::new();
    stack.push(ty);
    let mut steps = 0usize;
    while let Some(current) = stack.pop() {
        steps += 1;
        if steps > 128 {
            return false;
        }
        match current {
            Type::Unit | Type::Bool | Type::Int | Type::Float | Type::Char | Type::Text => {}
            Type::Named { path, args } if args.is_empty() => {
                let is_primitive_scalar = path.as_ident().is_some_and(|ident| {
                    matches!(
                        ident.name.as_str(),
                        "Byte"
                            | "UInt8"
                            | "UInt16"
                            | "UInt32"
                            | "UInt64"
                            | "USize"
                            | "Int8"
                            | "Int16"
                            | "Int32"
                            | "Int64"
                            | "ISize"
                            | "Float32"
                            | "Float64"
                            | "u8"
                            | "u16"
                            | "u32"
                            | "u64"
                            | "usize"
                            | "i8"
                            | "i16"
                            | "i32"
                            | "i64"
                            | "isize"
                            | "f32"
                            | "f64"
                    )
                });
                if !is_primitive_scalar {
                    return false;
                }
            }
            Type::Reference { mutable: false, inner }
            | Type::CheckedReference { mutable: false, inner }
            | Type::UnsafeReference { mutable: false, inner }
            | Type::Slice { element: inner }
            | Type::Array { element: inner, .. } => stack.push(inner),
            Type::Refined { base, .. } => stack.push(base),
            Type::Tuple(items) => {
                for item in items.iter() {
                    stack.push(item);
                }
            }
            _ => return false,
        }
    }
    true
}

fn has_implicit_call_computation(function: &FunctionDecl) -> bool {
    has_implicit_call_boundary(function) || function.params.iter().any(|param| matches!(
        &param.kind, verum_ast::FunctionParamKind::Regular { default_value: Some(_), .. }
    ))
}

fn has_implicit_call_boundary(function: &FunctionDecl) -> bool {
    function.is_async || function.is_generator || function.extern_abi.is_some()
        || !function.contexts.is_empty() || function.std_attr.is_some()
        || !function.requires.is_empty() || !function.ensures.is_empty()
}

/// A registered volatile store writes the pointed-to value directly and
/// returns Unit without invoking any protocol method on the stored type.
pub(super) fn is_volatile_pointee_store(function: &FunctionDecl) -> bool {
    use verum_ast::TypeKind;
    use verum_vbc::intrinsics::registry::{CodegenStrategy, InlineSequenceId};

    if function.body.is_some()
        || has_implicit_call_computation(function)
        || function.is_variadic
        || function.is_meta
        || function.throws_clause.is_some()
    {
        return false;
    }
    let [address, value] = function.params.as_slice() else {
        return false;
    };
    let (
        verum_ast::FunctionParamKind::Regular {
            ty: ptr_ty,
            default_value: None,
            ..
        },
        verum_ast::FunctionParamKind::Regular {
            ty: val_ty,
            default_value: None,
            ..
        },
    ) = (&address.kind, &value.kind)
    else {
        return false;
    };
    if !address.attributes.is_empty() || !value.attributes.is_empty() {
        return false;
    }
    let TypeKind::VolatilePointer { inner, .. } = &ptr_ty.kind else {
        return false;
    };
    let (TypeKind::Path(pointee), TypeKind::Path(stored)) = (&inner.kind, &val_ty.kind) else {
        return false;
    };
    let unit_return = function
        .return_type
        .as_ref()
        .is_none_or(|ty| matches!(ty.kind, TypeKind::Unit));
    unit_return
        && pointee
            .as_ident()
            .zip(stored.as_ident())
            .is_some_and(|(a, b)| a.name == b.name)
        && crate::core_pipeline::extract_intrinsic_name(function)
            .and_then(|name| lookup_intrinsic(&name))
            .is_some_and(|entry| {
                matches!(
                    entry.intrinsic.strategy,
                    CodegenStrategy::InlineSequence(
                        InlineSequenceId::VolatileStore | InlineSequenceId::VolatileStoreRelease
                    )
                )
            })
}

/// A registered `catch_unwind` intrinsic (sync or async) invokes its single
/// callback immediately without returning a closure that captures it.
pub(super) fn is_unwind_callback_intrinsic(function: &FunctionDecl) -> bool {
    use verum_ast::TypeKind;
    use verum_vbc::intrinsics::registry::{CodegenStrategy, InlineSequenceId};

    let has_extra_computation = function.is_generator
        || function.extern_abi.is_some()
        || !function.contexts.is_empty()
        || function.std_attr.is_some()
        || !function.requires.is_empty()
        || !function.ensures.is_empty()
        || function.params.iter().any(|param| {
            matches!(
                &param.kind,
                verum_ast::FunctionParamKind::Regular {
                    default_value: Some(_),
                    ..
                }
            )
        });
    if function.params.len() != 1
        || function.body.is_some()
        || has_extra_computation
        || function.is_variadic
        || function.is_unsafe
        || function.is_meta
        || function.throws_clause.is_some()
    {
        return false;
    }
    let returns_result = function.return_type.as_ref().is_some_and(|ty| {
        matches!(
            &ty.kind,
            TypeKind::Generic { base, args }
                if args.len() == 2
                    && matches!(
                        &base.kind,
                        TypeKind::Path(path)
                            if path.segments.last().is_some_and(|seg| matches!(
                                seg,
                                verum_ast::ty::PathSegment::Name(id) if id.name.as_str() == "Result"
                            ))
                    )
        )
    });
    returns_result
        && crate::core_pipeline::extract_intrinsic_name(function)
            .and_then(|name| lookup_intrinsic(&name))
            .is_some_and(|entry| {
                matches!(
                    entry.intrinsic.strategy,
                    CodegenStrategy::InlineSequence(InlineSequenceId::CatchUnwind)
                )
            })
}

/// Registered VM scripting boundary marshalers operate on dynamic script
/// values without invoking Verum protocol methods or returning slot borrows.
pub(super) fn is_scripting_marshal_intrinsic(function: &FunctionDecl) -> bool {
    use verum_vbc::instruction::ExtendedSubOpcode;
    use verum_vbc::intrinsics::registry::CodegenStrategy;

    if function.body.is_some()
        || has_implicit_call_computation(function)
        || function.is_variadic
        || function.is_meta
        || function.throws_clause.is_some()
    {
        return false;
    }
    crate::core_pipeline::extract_intrinsic_name(function)
        .and_then(|name| lookup_intrinsic(&name))
        .is_some_and(|entry| {
            usize::from(entry.intrinsic.param_count) == function.params.len()
                && matches!(
                    entry.intrinsic.strategy,
                    CodegenStrategy::ExtendedSubOp(
                        ExtendedSubOpcode::ScriptEngineCallArgs
                            | ExtendedSubOpcode::ScriptGlobalMap
                            | ExtendedSubOpcode::ScriptSetMap
                    )
                )
        })
}

/// Typed async runtime driver intrinsics (`async_spawn`,
/// `async_executor_spawn`, `async_block_on`) consume a single `F: Future`
/// parameter and drive its `Future.poll` method to completion. Returns the
/// generic telescope ordinal of `F` so its `Future.poll` borrowed-parameter
/// obligation is retained for call-site loan checking.
pub(super) fn future_driver_intrinsic_param(function: &FunctionDecl) -> Option<u16> {
    use verum_ast::ty::{GenericParamKind, PathSegment, TypeBoundKind, TypeKind};

    if function.body.is_some()
        || has_implicit_call_computation(function)
        || function.is_variadic
        || function.is_meta
        || function.throws_clause.is_some()
    {
        return None;
    }
    let intrinsic = crate::core_pipeline::extract_intrinsic_name(function)?;
    if !matches!(
        intrinsic.as_str(),
        "async_spawn" | "async_executor_spawn" | "async_block_on"
    ) {
        return None;
    }
    let future_name = verum_common::well_known_types::WellKnownProtocol::Future.as_str();
    let mut found = None;
    for (index, param) in function.generics.iter().enumerate() {
        let GenericParamKind::Type { name, bounds, .. } = &param.kind else {
            continue;
        };
        let is_future = bounds.iter().any(|bound| match &bound.kind {
            TypeBoundKind::Protocol(path) => path
                .segments
                .last()
                .is_some_and(|seg| matches!(seg, PathSegment::Name(id) if id.name.as_str() == future_name)),
            _ => false,
        });
        if !is_future {
            continue;
        }
        let passed_by_value = function.params.iter().any(|p| {
            matches!(
                &p.kind,
                verum_ast::FunctionParamKind::Regular { ty, default_value: None, .. }
                    if matches!(&ty.kind, TypeKind::Path(path) if path.as_ident().is_some_and(|id| id.name == name.name))
            )
        });
        if passed_by_value {
            if found.is_some() {
                return None;
            }
            found = u16::try_from(index).ok();
        }
    }
    found
}

/// This registered operation consumes its only callback and invokes it once.
/// A guard, default, or context lookup can run before or after that call.
pub(super) fn consumes_unwind_callback_once(function: &FunctionDecl) -> bool {
    use verum_vbc::intrinsics::registry::{CodegenStrategy, InlineSequenceId};

    function.params.len() == 1
        && function.body.is_none()
        && !has_implicit_call_computation(function)
        && !function.is_variadic
        && !function.is_unsafe
        && !function.is_meta
        && function.throws_clause.is_none()
        && crate::core_pipeline::extract_intrinsic_name(function)
            .and_then(|name| lookup_intrinsic(&name))
            .is_some_and(|entry| matches!(entry.intrinsic.strategy,
                CodegenStrategy::InlineSequence(InlineSequenceId::CatchUnwind)))
}

/// Only the source body and the cleanup of its inputs may execute. An
/// inline hint changes placement of that code without introducing a call.
pub(super) fn has_explicit_source_semantics(function: &FunctionDecl) -> bool {
    use verum_ast::attr::{FromAttribute, InlineAttr};
    !has_implicit_call_computation(function) && !function.is_unsafe && !function.is_meta
        && !function.is_variadic && function.throws_clause.is_none()
        && function.attributes.iter().all(|attr| InlineAttr::from_attribute(attr).is_ok())
}

#[derive(Default)]
struct SourceCalls {
    unresolved: List<verum_ast::Path>,
    bindings: Set<Text>,
    rebound: Set<Text>,
    nested_item: bool,
}

impl SourceCalls {
    fn binding(&mut self, name: &Text) {
        if !self.bindings.insert(name.clone()) {
            self.rebound.insert(name.clone());
        }
    }
}

/// A parameter's declared callable type constrains every value accepted at
/// application. A local shadow must never inherit that parameter's contract.
fn synchronous_parameters(function: &FunctionDecl) -> Set<Text> {
    use verum_ast::ty::{GenericParamKind, TypeBound, TypeBoundKind, WherePredicateKind};
    use verum_ast::{FunctionParamKind, TypeKind};

    fn synchronous(ty: &verum_ast::Type) -> bool {
        matches!(ty.kind.callable_form(),
            TypeKind::Function { is_async: false, contexts, .. }
            | TypeKind::Rank2Function { is_async: false, contexts, .. } if contexts.is_empty())
    }
    fn callable_bound(bounds: &[TypeBound]) -> bool {
        bounds.iter().any(|bound| matches!(&bound.kind,
            TypeBoundKind::Callable(ty) if synchronous(ty)))
    }
    let mut declared = Set::new();
    let mut generics = Set::new();
    for generic in &function.generics {
        if let GenericParamKind::Type { name, bounds, .. } = &generic.kind {
            declared.insert(name.name.clone());
            if callable_bound(bounds) {
                generics.insert(name.name.clone());
            }
        }
    }
    if let Some(clause) = &function.generic_where_clause {
        for predicate in &clause.predicates {
            if let WherePredicateKind::Type { ty, bounds } = &predicate.kind
                && let TypeKind::Path(path) = &ty.kind
                && let Some(name) = path.as_ident()
                && declared.contains(&name.name)
                && callable_bound(bounds)
            {
                generics.insert(name.name.clone());
            }
        }
    }
    function.params.iter().filter_map(|parameter| {
        let FunctionParamKind::Regular { pattern, ty, .. } = &parameter.kind else { return None; };
        let PatternKind::Ident { name, by_ref: false, subpattern: None, .. } = &pattern.kind else { return None; };
        (synchronous(ty) || matches!(&ty.kind, TypeKind::Path(path)
            if path.as_ident().is_some_and(|name| generics.contains(&name.name))))
            .then(|| name.name.clone())
    }).collect()
}

// This is a work budget for preliminary evidence, not a semantic call-depth
// limit. Exhaustion leaves the callable's contract open for ordinary checking.
pub(super) const MAX_SOURCE_CALL_STEPS: usize = 4096;

use super::source_declarations::SourceModule as CallableSource;

/// The extra receiver contracts of a closed associated assignment can require
/// a method body from the same declarations currently being registered.
#[derive(Clone, Debug)]
pub(super) struct EvidenceDeclarations {
    scope: Shared<EvidenceScope>,
    pending: Shared<parking_lot::Mutex<List<EvidenceReceiver>>>,
    preparing: bool,
}

#[derive(Debug)]
struct EvidenceScope {
    owner: Text,
    source: CallableSource,
    registry: verum_modules::ModuleRegistry,
}

impl EvidenceScope {
    fn matches(&self, other: &Self) -> bool {
        self.owner == other.owner && std::ptr::eq(self.source.module(), other.source.module())
            && self.registry.shares_read_context(&other.registry)
    }
}

#[derive(Clone, Debug)]
struct EvidenceReceiver {
    scope: Shared<EvidenceScope>,
    site: Span,
    receiver: Type,
    implementation_owner: Text,
    implementation: std::sync::Arc<verum_ast::decl::ImplDecl>,
}

// Retain the immutable snapshot and the selected declaration's location.
// Generated functions may share a name and span; neither identifies a node.
#[derive(Clone, Debug)]
struct SourceFunction {
    source: CallableSource,
    item: usize,
    member: Option<usize>,
}

/// One fully checked method, held only within a caller item. The projection
/// walk can borrow the checked environment, but must consume it before a
/// mutable query. Caller-owned substitutions and field paths never enter it.
pub(in crate::infer) struct CheckedProjection {
    owner: Text,
    selected: SourceFunction,
    registry: verum_modules::ModuleRegistry,
    pub(in crate::infer) checker: verum_common::Heap<TypeChecker>,
}

struct SourceProtocol<'a> {
    name: &'a verum_ast::Ident,
    parameters: &'a [verum_ast::GenericParam],
    members: &'a [verum_ast::decl::ProtocolItem],
    span: Span,
}

impl SourceFunction {
    fn protocol(item: &ItemKind) -> Option<SourceProtocol<'_>> {
        match item {
            ItemKind::Type(declaration) => {
                let verum_ast::decl::TypeDeclBody::Protocol(protocol) = &declaration.body else { return None };
                Some(SourceProtocol {
                    name: &declaration.name, parameters: &declaration.generics,
                    members: &protocol.items, span: declaration.span,
                })
            }
            ItemKind::Protocol(protocol) => Some(SourceProtocol {
                name: &protocol.name, parameters: &protocol.generics,
                members: &protocol.items, span: protocol.span,
            }),
            _ => None,
        }
    }

    fn declaration(&self) -> &FunctionDecl {
        match (&self.source.module().items[self.item].kind, self.member) {
            (ItemKind::Function(function), None) => function,
            (ItemKind::ExternBlock(block), Some(member)) => &block.functions[member],
            (ItemKind::Impl(implementation), Some(member)) => {
                let verum_ast::decl::ImplItemKind::Function(function) =
                    &implementation.items[member].kind else {
                        unreachable!("selected source method in immutable snapshot")
                    };
                function
            }
            (kind, Some(member)) => {
                let protocol = Self::protocol(kind).expect("selected protocol declaration");
                let verum_ast::decl::ProtocolItemKind::Function { decl, .. } = &protocol.members[member].kind
                    else { unreachable!("selected protocol method in immutable snapshot") };
                decl
            }
            _ => unreachable!("selected source function in immutable snapshot"),
        }
    }

    fn inherent_method_item(&self) -> Option<verum_ast::Item> {
        let item = self.source.module().items.get(self.item)?;
        let ItemKind::Impl(block) = &item.kind else { return None; };
        if !matches!(block.kind, verum_ast::decl::ImplKind::Inherent(_)) { return None; }
        let single = verum_ast::decl::ImplDecl {
            is_unsafe: block.is_unsafe,
            generics: block.generics.clone(),
            kind: block.kind.clone(),
            generic_where_clause: block.generic_where_clause.clone(),
            meta_where_clause: block.meta_where_clause.clone(),
            specialize_attr: block.specialize_attr.clone(),
            items: List::from_single(block.items.get(self.member?)?.clone()),
            span: block.span,
        };
        Some(verum_ast::Item::new_with_attrs(ItemKind::Impl(single), item.attributes.clone(), item.span))
    }

    fn identity(&self) -> usize {
        // This address is used only as identity, never dereferenced. Every
        // visited entry retains its snapshot until this query finishes.
        std::ptr::from_ref(self.declaration()) as usize
    }
}

enum SourceCall {
    Known(bool),
    Declaration(Text, SourceFunction),
}

struct SourceCallFrame {
    owner: Text,
    remaining: List<verum_ast::Path>,
}

// Only lexical paths can supply declaration evidence before expression
// inference. Value receivers and computed callees remain unknown. Walk field
// chains iteratively so qualified calls do not amplify the host stack.
fn source_call_path(expression: &Expr) -> Option<verum_ast::Path> {
    use verum_ast::ty::PathSegment;
    let (mut receiver, method) = match &expression.kind {
        ExprKind::Call { func, .. } => (func.as_ref(), None),
        ExprKind::MethodCall { receiver, method, .. } => (receiver.as_ref(), Some(method)),
        _ => return None,
    };
    let mut suffix = List::new();
    if let Some(method) = method { suffix.push(method.clone()); }
    while let ExprKind::Field { expr, field } = &receiver.kind {
        suffix.push(field.clone());
        receiver = expr;
    }
    let ExprKind::Path(path) = &receiver.kind else { return None; };
    let mut path = path.clone();
    path.segments.extend(suffix.into_iter().rev().map(PathSegment::Name));
    path.span = expression.span;
    Some(path)
}

#[path = "selected_callable_evidence.rs"]
mod selected_callable_evidence;
#[path = "borrowed_call_fields.rs"]
mod borrowed_call_fields;
#[path = "forwarded_borrowed_results.rs"]
mod forwarded_borrowed_results;
pub(in crate::infer) use forwarded_borrowed_results::SelectedBorrowedResult;
#[path = "applied_source_queue.rs"]
pub(super) mod applied_source_queue;
#[path = "captured_result_conditions.rs"]
mod captured_result_conditions;
#[path = "consumed_method_results.rs"]
mod consumed_method_results;
#[path = "callable_cleanup.rs"]
mod callable_cleanup;
use callable_cleanup::ScopeCleanup;
#[path = "receiver_write_footprint.rs"]
mod receiver_write_footprint;
pub(super) use receiver_write_footprint::{ReceiverFieldInput, ReceiverLoanWrites, ReceiverProofs};
#[path = "guarded_reference.rs"]
mod guarded_reference;

struct Calls<'a> {
    unproved_call: Option<Span>,
    checker: &'a TypeChecker,
    bound: PropertyRequirement,
    source: Option<&'a mut SourceCalls>,
    obligations: Option<&'a mut List<CallObligation>>,
    specialization: Option<(&'a crate::unify::Unifier, &'a mut List<(Span, List<ArgumentSite>)>)>,
}

#[derive(Clone, Debug, PartialEq)]
struct CallInstance {
    default_arguments: List<Type>,
    /// Positional value arguments supplied by the source call, excluding self.
    supplied_arguments: usize,
    parameters: List<Type>,
    /// Actual referents borrowed for protocol-typed parameters at this call.
    protocol_arguments: List<(usize, Type)>,
    /// Actual argument environments, indexed without the method receiver.
    environments: List<(usize, List<Type>)>,
    /// The matching producer is independently checked with retire_result.
    /// Include this fact in the visited specialization key.
    retired_slot: bool,
    /// Concrete input declarations available in the checked caller's scope.
    /// A declaration key is not a proof of cleanup. Specializations that
    /// need it must discharge the ordinary obligation in that same scope.
    caller_records: List<(usize, Text)>,
    /// An ordinary call has a contextual result. Implicit protocol calls
    /// obtain their result from the checked implementation and its receiver.
    result: Option<Type>,
    receiver: Option<Type>,
}

#[derive(Clone, Debug)]
pub(super) struct CallObligation {
    span: Span,
    target: crate::type_registry::CallableDeclaration,
    source: SourceFunction,
    instance: CallInstance,
    retire_result: bool,
}

impl CallObligation {
    pub(in crate::infer) fn drop_target(&self) -> (&verum_ast::FunctionDecl, Option<&Type>) {
        (&*self.target.1, self.instance.receiver.as_ref())
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ArgumentSite {
    span: Span,
    borrowed: Option<(Span, bool)>,
}

fn argument_sites(expression: &Expr) -> List<ArgumentSite> {
    match &expression.kind {
        ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => args.iter().map(|argument| {
            let mut operand = argument;
            while let ExprKind::Paren(inner) = &operand.kind { operand = inner; }
            let borrowed = match &operand.kind {
                ExprKind::Unary { op: op @ (UnOp::Ref | UnOp::RefMut), expr } => Some((expr.span, *op == UnOp::RefMut)),
                _ => None,
            };
            ArgumentSite { span: argument.span, borrowed }
        }).collect(),
        _ => List::new(),
    }
}

fn method_receiver_site(expression: &Expr) -> Option<Span> {
    match &expression.kind {
        ExprKind::MethodCall { receiver, .. } => Some(receiver.span),
        _ => None,
    }
}

/// Primitive text conversions lower to scalar VBC operations. The imported
/// Display blanket itself is open, so never transfer this fact to the method
/// declaration, a nominal receiver or an arbitrary same-named implementation.
fn scalar_text_conversion(checker: &TypeChecker, expression: &Expr) -> bool {
    use verum_ast::{FunctionParamKind, TypeKind};

    let ExprKind::MethodCall { receiver, method, args, type_args, .. } = &expression.kind else {
        return false;
    };
    if !args.is_empty() || !type_args.is_empty() || checker.core_metadata.is_none() {
        return false;
    }
    let Some((owner, source)) = checker.type_registry.callable_declaration(expression.span) else {
        return false;
    };
    let [parameter] = source.params.as_slice() else { return false };
    if source.name.name != method.name || source.body.is_some() || source.is_unsafe
        || source.is_meta || source.is_variadic || source.throws_clause.is_some()
        || !source.generics.is_empty() || has_implicit_call_computation(source)
        || !matches!(source.return_type.as_ref().map(|ty| &ty.kind), Some(TypeKind::Text))
    {
        return false;
    }
    let Some(ty) = checker.type_registry.lookup_expr(receiver.span) else { return false };
    match (owner.as_str(), method.name.as_str(), &parameter.kind, checker.unifier.apply(ty)) {
        ("core.base.protocols", "to_string", FunctionParamKind::SelfRef,
            Type::Int | Type::Bool | Type::Char | Type::Float) => true,
        ("core.base.primitives", "to_text", FunctionParamKind::SelfValue,
            Type::Int | Type::Char | Type::Float) => true,
        _ => false,
    }
}

/// Prove explicit retirement from two adjacent source edges. An empty,
/// ordinary by-value consumer does exactly the cleanup the caller would
/// perform at scope exit. The selected constructor must prove the slot and
/// every capture before either edge can be accepted.
fn pair_slot_retirement(
    checker: &TypeChecker,
    expression: &Expr,
    previous: Option<(&verum_ast::Stmt, usize)>,
    first: usize,
    calls: &mut [CallObligation],
) {
    use verum_ast::{FunctionBody, FunctionParamKind, StmtKind};
    let ExprKind::Call { func, args, .. } = &expression.kind else { return; };
    let [argument] = args.as_slice() else { return; };
    if !matches!(func.kind, ExprKind::Path(_)) { return; }
    let (consumer, initializer, origin) = match &argument.kind {
        ExprKind::Call { .. } | ExprKind::MethodCall { .. } => {
            let [consumer, initializer] = &mut calls[first..] else { return; };
            (consumer, initializer, argument)
        }
        ExprKind::Path(path) => {
            let Some((prior, start)) = previous else { return; };
            let StmtKind::Let { pattern, value: Some(origin), .. } = &prior.kind else { return; };
            let PatternKind::Ident { name, mutable: false, by_ref: false, subpattern: None, .. } =
                &pattern.kind else { return; };
            if !prior.attributes.is_empty() || path.as_ident().is_none_or(|binding| binding.name != name.name)
                || !matches!(origin.kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. })
            { return; }
            let (before, after) = calls.split_at_mut(first);
            let ([initializer], [consumer]) = (&mut before[start..], after) else { return; };
            (consumer, initializer, origin)
        }
        _ => return,
    };
    if consumer.span != expression.span || initializer.span != origin.span
        || consumer.span == initializer.span || consumer.instance.supplied_arguments != 1
        || consumer.span.is_empty() || initializer.span.is_empty()
        || consumer.instance.receiver.is_some() || consumer.instance.result != Some(Type::Unit)
        || !has_explicit_source_semantics(&consumer.target.1)
    { return; }
    let [parameter] = consumer.target.1.params.as_slice() else { return; };
    if !parameter.attributes.is_empty()
        || !matches!(&parameter.kind, FunctionParamKind::Regular { pattern, default_value: None, .. }
            if matches!(pattern.kind, PatternKind::Ident { mutable: false, by_ref: false, subpattern: None, .. }))
        || !matches!(&consumer.target.1.body, Some(FunctionBody::Block(body)) if body.stmts.is_empty() && body.expr.is_none())
    { return; }
    let [actual] = consumer.instance.parameters.as_slice() else { return; };
    let Some(result) = initializer.instance.result.as_ref() else { return; };
    let Some((owner, [Type::Function { .. }])) = checker.conversion_nominal_head(result) else { return; };
    let Some(argument_type) = checker.type_registry.lookup_expr(argument.span) else { return; };
    if !checker.returned_input_type_matches(&checker.unifier.apply(argument_type), result)
        || checker.declared_runtime_storage_carrier(&owner) != Some(verum_common::well_known_types::WellKnownType::Heap)
        || !checker.returned_input_type_matches(actual, result)
        || !checker.type_contains_affine(result) || !result.free_vars().is_empty()
        || !matches!(initializer.instance.environments.as_slice(), [(0, _)])
    { return; }
    initializer.retire_result = true;
    consumer.instance.retired_slot = true;
}

impl Visitor for Calls<'_> {
    fn visit_block(&mut self, block: &verum_ast::Block) {
        let Some(calls) = self.obligations.as_ref() else {
            return verum_ast::visitor::walk_block(self, block);
        };
        // Calls are recorded in expression order. Keep the contiguous range
        // for each statement so a prior use, reassignment, or another block
        // cannot supply an unrelated constructor. No search by binding name.
        let mut first = calls.len();
        let mut previous = None;
        for stmt in &block.stmts {
            self.visit_stmt(stmt);
            if let Some(calls) = self.obligations.as_deref_mut() {
                if first < calls.len() && stmt.attributes.is_empty()
                    && let verum_ast::StmtKind::Expr { expr, .. } = &stmt.kind
                {
                    pair_slot_retirement(self.checker, expr, previous, first, calls.as_mut_slice());
                }
                previous = Some((stmt, first));
                first = calls.len();
            }
        }
        if let Some(expr) = &block.expr {
            self.visit_expr(expr);
            if let Some(calls) = self.obligations.as_deref_mut() && first < calls.len() {
                pair_slot_retirement(self.checker, expr, previous, first, calls.as_mut_slice());
            }
        }
    }
    fn visit_stmt(&mut self, statement: &verum_ast::Stmt) {
        if self.checker.cfg_evaluator.should_include(&statement.attributes) {
            walk_stmt(self, statement);
        }
    }

    fn visit_expr(&mut self, expression: &Expr) {
        match &expression.kind {
            ExprKind::Closure { .. } => return,
            ExprKind::Binary { op, left, .. } if op.is_assignment()
                && self.checker.assignment_may_write_borrowed_storage(left) => {
                self.bound = self.bound.join(&PropertyRequirement::AtMost(
                    PropertySet::single(ComputationalProperty::Mutates),
                ));
            }
            ExprKind::InlineAsm { .. } => self.bound = PropertyRequirement::Unrestricted,
            ExprKind::ForAwait { .. } => {
                self.bound = self.bound.join(&PropertyRequirement::AtMost(
                    PropertySet::single(ComputationalProperty::Async),
                ));
            }
            ExprKind::MetaFunction { name, args, .. }
                if matches!(name.name.as_str(), "intrinsic" | "vbc") => {
                let requirement = intrinsic_operation_name(name.name.as_str(), args).and_then(|name| {
                    if let Some(known) = intrinsic_requirement(&name) { return Some(known); }
                    let matcher = self.specialization.as_ref().map(|(matcher, _)| *matcher);
                    let scalar = |ty: &Type| {
                        let ty = self.checker.unifier.apply(ty);
                        let actual = match matcher { Some(matcher) => matcher.apply(&ty), None => ty };
                        verum_vbc::types::TypeId::from_well_known_scalar_name(actual.primitive_name()?)
                    };
                    let inputs = self.checker.type_registry.integer_dispatch_inputs(expression.span)?;
                    let operands = inputs.iter().map(scalar).collect::<Option<List<_>>>()?;
                    intrinsic_requirement_for_operands(&name, &operands)
                });
                if let Some(requirement) = requirement {
                    self.bound = self.bound.join(&requirement);
                } else {
                    // Type checking the operands does not establish what the
                    // operation can do. Preserve unknown in checked bodies too.
                    self.bound = PropertyRequirement::Unrestricted;
                }
            }
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } => {
                let target = self
                    .checker
                    .type_registry
                    .lookup_call_target(expression.span)
                    .map(|ty| self.checker.unifier.apply(ty));
                let requirement = match target.as_ref() {
                    // The VBC comparison of scalar operands cannot invoke a user
                    // equality method. Keep visiting operands, including calls
                    // that suspend. Generic and nominal equality remain open.
                    Some(Type::Function { params, .. })
                        if self.checker.type_registry.is_comparison_assertion(expression.span)
                        && matches!(&expression.kind, ExprKind::Call { func, args, .. }
                            if args.len() == 2 && matches!(&func.kind, ExprKind::Path(path)
                                if path.as_ident().is_some()))
                        && params.len() == 2 && params[0] == params[1]
                        && matches!(params[0], Type::Int | Type::Bool | Type::Float | Type::Char) =>
                    {
                        PropertyRequirement::source_callable(false)
                    }
                    Some(Type::Function {
                        properties: Some(known),
                        ..
                    }) => PropertyRequirement::AtMost(known.clone()),
                    // Only the conversion is synchronous. The ordinary walk
                    // below still includes evaluation of its receiver.
                    Some(Type::Function { params, return_type, contexts: None,
                        property_requirement: PropertyRequirement::Unrestricted, .. })
                        if params.is_empty() && **return_type == Type::Text
                            && scalar_text_conversion(self.checker, expression) =>
                    {
                        PropertyRequirement::source_callable(false)
                    }
                    // Discharge this invocation only. A bare generic function
                    // value has no numeric witnesses, and the argument walk
                    // below must still account for its own computation.
                    Some(Type::Function { params, return_type, contexts: None,
                        property_requirement: PropertyRequirement::Unrestricted, .. })
                        if matches!(&expression.kind, ExprKind::Call { func, args, .. }
                            if args.len() == 1 && matches!(func.kind, ExprKind::Path(_)))
                            && self.checker.checked_scalar_sum_call(expression.span, params, return_type) =>
                    {
                        PropertyRequirement::source_callable(false)
                    }
                    Some(Type::Function {
                        property_requirement,
                        ..
                    }) => property_requirement.clone(),
                    None if let Some(source) = self.source.as_deref_mut()
                        && let Some(path) = source_call_path(expression) =>
                    {
                        source.unresolved.push(path);
                        PropertyRequirement::AtMost(PropertySet::pure())
                    }
                    _ => PropertyRequirement::Unrestricted,
                };
                let requirement = if let Some(required) = self.obligations.as_deref_mut()
                    && let Some(selected) = self.checker.type_registry.callable_declaration(expression.span)
                    && selected.1.body.is_some()
                {
                    // A preliminary bound can predate cleanup checking. Retain the
                    // same selected source on every edge of this concrete proof.
                    if required.len() < MAX_SOURCE_CALL_STEPS
                        && let Some(call) = self.checker.call_obligation(
                            expression.span, method_receiver_site(expression), &argument_sites(expression),
                            false, self.specialization.as_ref().map(|(matcher, _)| *matcher),
                        ) {
                        required.push(call);
                        PropertyRequirement::source_callable(false)
                    } else {
                        PropertyRequirement::Unrestricted
                    }
                } else if let Some((_, sites)) = self.specialization.as_mut()
                    && self.checker.type_registry.bound_member(expression.span).is_some()
                {
                    if sites.len() < MAX_SOURCE_CALL_STEPS {
                        sites.push((expression.span, argument_sites(expression)));
                        PropertyRequirement::source_callable(false)
                    } else {
                        PropertyRequirement::Unrestricted
                    }
                } else {
                    requirement
                };
                if self.source.is_none() && requirement.may_be_async() {
                    if self.unproved_call.is_none() && self.obligations.is_none()
                        && matches!(&expression.kind, ExprKind::Call { func, .. } if matches!(func.kind, ExprKind::Path(_)))
                        && self.checker.type_registry.callable_declaration(expression.span)
                            .is_some_and(|(_, source)| source.body.is_none())
                    {
                        self.unproved_call = Some(expression.span);
                    }
                    tracing::debug!(target: "verum_types::callable_contract", owner = %self.checker.current_module_path,
                        span = ?expression.span, callable = ?target,
                        selected = ?self.checker.type_registry.callable_declaration(expression.span)
                            .map(|(path, declaration)| (path.as_str(), declaration.name.name.as_str())),
                        specialized = self.specialization.is_some(),
                        "call has no synchronous contract");
                }
                self.bound = self.bound.join(&requirement);
            }
            _ => (),
        }
        walk_expr(self, expression);
    }
    fn visit_pattern(&mut self, pattern: &Pattern) {
        if self.obligations.is_some()
            && matches!(pattern.kind, PatternKind::View { .. } | PatternKind::Active { .. })
        {
            self.bound = PropertyRequirement::Unrestricted;
        }
        if let Some(source) = self.source.as_deref_mut() {
            match &pattern.kind {
                PatternKind::Ident { name, .. } => {
                    source.binding(&name.name);
                }
                PatternKind::Record { fields, .. }
                | PatternKind::Variant {
                    data: Some(verum_ast::pattern::VariantPatternData::Record { fields, .. }),
                    ..
                } => {
                    for field in fields.iter().filter(|field| field.pattern.is_none()) {
                        source.binding(&field.name.name);
                    }
                }
                PatternKind::View { .. } | PatternKind::Active { .. } => {
                    self.bound = PropertyRequirement::Unrestricted
                }
                _ => {}
            }
        }
        walk_pattern(self, pattern);
    }
    fn visit_item(&mut self, _: &verum_ast::Item) {
        if let Some(source) = self.source.as_deref_mut() {
            source.nested_item = true;
        }
    }
}

impl TypeChecker {
    pub(super) fn record_method_publication(
        &mut self,
        receiver: &Text,
        name: &Text,
        scheme: &crate::context::TypeScheme,
    ) {
        let Some((owner, declaration)) = &scheme.callable_source else { return; };
        let locations = self.source_type_registration.method_publications
            .entry((owner.clone(), declaration.span)).or_default();
        let location = (receiver.clone(), name.clone());
        if !locations.contains(&location) { locations.push(location); }
    }

    /// Keep a checked body's finite footprint separate from the open
    /// contract of a generic parameter whose destructor is not yet known.
    fn static_body_properties(&mut self, method: &FunctionDecl, checked: &Type) -> Option<PropertySet> {
        let Type::Function { params, properties: None, property_requirement: PropertyRequirement::Unrestricted, .. } =
            checked else { return None };
        if !method.is_async || method.is_generator || method.is_variadic || method.is_meta
            || method.is_unsafe || method.extern_abi.is_some() || !method.contexts.is_empty()
            || method.std_attr.is_some() || method.throws_clause.is_some()
            || !method.requires.is_empty() || !method.ensures.is_empty()
            || !params.iter().any(|ty| matches!(ty, Type::Var(_)))
            || !method.params.iter().all(|param| matches!(param.kind,
                verum_ast::FunctionParamKind::Regular { default_value: None, .. }))
        { return None; }
        let body = self.callable_function_body_bound(method.body.as_ref()?);
        Self::callable_bound_with_marker(body, method.is_async).finite_footprint().cloned()
    }

    /// Only an exact, selected source method with concrete, trivially
    /// retired arguments can use its conditional footprint.
    pub(super) fn register_declared_static_target(
        &mut self, span: Span, mut target: Type, scheme: &crate::TypeScheme,
    ) {
        if let Some((owner, declaration)) = &scheme.callable_source
            && let Some(Some((source, known))) = self.source_type_registration.static_body_properties
                .get(&(owner.clone(), declaration.span))
            && (std::ptr::eq(&**source, &**declaration) || source == declaration)
            && let Type::Function { params, properties, property_requirement, .. } = &mut target
            && properties.is_none() && *property_requirement == PropertyRequirement::Unrestricted
            && params.len() == source.params.len()
            && params.iter().all(|ty| self.return_value_has_trivial_cleanup(ty))
        {
            *property_requirement = PropertyRequirement::AtMost(known.clone());
            *properties = Some(known.clone());
        }
        let constructor = self.selected_archived_constructor(scheme, &target);
        // A replayed constructor can still copy and retire its input on
        // both return and unwind. Only a concrete scalar makes those steps
        // closed. Check the enclosure again under this exact instantiation.
        // Keep walking the argument expression for its own computations.
        if let Some(value) = constructor.as_deref()
            && let Type::Function { params, return_type, contexts: None, properties: None,
                property_requirement: bound, .. } = &mut target
            && *bound == PropertyRequirement::Unrestricted
            && let Some(input) = params.last()
            && params.iter().all(|ty| self.concrete_scalar(ty).is_some())
            && let Some((_, [payload])) = self.conversion_nominal_head(return_type)
            && payload == input
            && self.record_encloses_parameters(value, params, return_type, span)
        {
            *bound = PropertyRequirement::source_callable(false);
        }
        self.type_registry.register_declared_static_target(span, target, scheme, constructor);
        if self.value_obligation_scope_depth != 0 && self.scalar_transfer_candidate(span) {
            self.source_type_registration.pending_scalar_calls.push(span);
        }
    }

    fn selected_archived_constructor(
        &mut self, scheme: &crate::TypeScheme, target: &Type,
    ) -> Option<Shared<crate::context::ReturnedValue>> {
        let name = scheme.archived_constructor.as_ref()?;
        let (owner, signature) = scheme.callable_source.as_ref()?;
        let metadata = self.core_metadata.as_deref()?;
        let decl = metadata.get_function(name.as_str())?;
        let Type::Function { params, return_type, contexts, .. } = target else { return None };
        let (parent, args) = self.conversion_nominal_head(return_type)?;
        if !scheme.declared_inherent || scheme.returned_value.is_some() || signature.body.is_some()
            || decl.name != *name || decl.origin_module_path.as_ref().unwrap_or(&decl.module_path) != owner
            || decl.source_signature.as_deref() != Some(&**signature)
            || !matches!(params.len(), 1 | 2) || params.len() != decl.params.len()
            || contexts.as_ref().is_some_and(|c| !c.is_empty())
            || args.len() != 1 || decl.parent_type.as_ref() != Some(&parent)
        {
            return None;
        }
        // A unary factory can describe a payload even when it is not a
        // scalar. The additional form is only justified for two concrete
        // scalar inputs, with an independently identified prefix type.
        if let [prefix, input] = params.as_slice() {
            let expected = verum_vbc::TypeId::from_well_known_scalar_name(&decl.params[0].ty)?;
            if !expected.is_numeric()
                || self.concrete_scalar(prefix) != Some(verum_vbc::TypeRef::Concrete(expected))
                || self.concrete_scalar(input).is_none() || input != &args[0]
            {
                return None;
            }
        }
        self.source_type_registration.record_constructors.entry(name.clone())
            .or_insert_with(|| metadata.replay_record_constructor(name).map(Shared::new)).clone()
    }

    pub(super) fn publish_checked_method_contract(
        &mut self,
        implementation: &verum_ast::decl::ImplDecl,
        validated_protocol_impl: Option<usize>,
        declaration: &FunctionDecl,
        checked: &Type,
    ) -> Result<()> {
        let owner = self.current_module_path.clone();
        let conditional = self.static_body_properties(declaration, checked);
        if let Some(locations) = self.source_type_registration.method_publications
            .get(&(owner.clone(), declaration.span))
        {
            let mut methods = self.inherent_methods.write();
            for (receiver, name) in locations {
                if let Some(scheme) = methods.get_mut(receiver).and_then(|entries| entries.get_mut(name)) {
                    let matched = scheme.refine_callable_contract(&owner, declaration, checked);
                    if matched
                        && !declaration.span.is_empty()
                        && let Some((_, source)) = &scheme.callable_source
                        && let Some(known) = &conditional
                    {
                        let evidence = Some((source.clone(), known.clone()));
                        self.source_type_registration.static_body_properties.entry((owner.clone(), declaration.span))
                            .and_modify(|previous| {
                                let same = match (previous.as_ref(), evidence.as_ref()) {
                                    (Some((s1, k1)), Some((s2, k2))) => {
                                        k1 == k2 && (std::ptr::eq(&**s1, &**s2) || s1 == s2)
                                    }
                                    (None, None) => true,
                                    _ => false,
                                };
                                if !same { *previous = None; }
                            })
                            .or_insert(evidence);
                    }
                }
                if let Some(method) = name.strip_prefix("$static$") {
                    self.ctx.env.refine_callable_contract(
                        &format!("{receiver}.{method}"), &owner, declaration, checked,
                    );
                }
            }
        }
        if declaration.body.is_some() && implementation.is_unsafe {
            self.type_registry
                .set_shared_receiver_mappers(declaration.span, None);
        }
        if matches!(implementation.kind, verum_ast::decl::ImplKind::Protocol { .. }) {
            if declaration.body.is_some() {
                if implementation.generics.is_empty() && !implementation.is_unsafe {
                    let origin = self.prove_shared_receiver_origin(declaration, checked);
                    self.type_registry.set_shared_receiver_origin(declaration.span, origin);
                }
                let forwarder = self.checked_field_forwarder(declaration);
                self.type_registry
                    .set_forwarded_borrowed_call(declaration.span, forwarder);
            }
            self.protocol_checker.write().refine_source_method_contract_at(
                &owner, implementation, validated_protocol_impl, declaration, checked,
            )?;
        }
        Ok(())
    }

    /// A selected structural view reads its receiver and constructs fresh
    /// metadata, possibly allocating or failing. It neither writes through that
    /// view nor invokes user code. Operand computations are joined separately.
    pub(super) fn record_structural_call(&mut self, span: Span, receiver: &Type, params: List<Type>, result: Type) {
        self.type_registry.register_structural_call_target(span, Type::function_with_requirement(
            params, result, PropertyRequirement::value_construction(),
        ), receiver.clone());
    }

    pub(super) fn callable_body_bound(&mut self, body: &Expr) -> PropertyRequirement {
        self.callable_body_evidence(body).0
    }

    pub(super) fn callable_body_evidence(&mut self, body: &Expr) -> (PropertyRequirement, Option<Span>) {
        if !self.synchronous_cleanup(ScopeCleanup::for_expression(self, body), None, None) {
            return (PropertyRequirement::Unrestricted, None);
        }
        let local = self.property_inferrer.infer_local_operations(body);
        let mut calls = Calls {
            unproved_call: None,
            checker: self,
            bound: PropertyRequirement::AtMost(local),
            source: None,
            obligations: None,
            specialization: None,
        };
        calls.visit_expr(body);
        (calls.bound, calls.unproved_call)
    }

    /// A callable executes more than its explicit body. Defaults and runtime
    /// contracts retain the same selected-call evidence; an unchecked call in
    /// those expressions remains unknown instead of becoming a pure wrapper.
    pub(super) fn callable_declaration_bound(&mut self, function: &FunctionDecl, inputs: &[Type], result: &Type) -> PropertyRequirement {
        let mut bound = match &function.body {
            Some(body) => self.callable_function_body_bound(body),
            None => intrinsic_declaration_bound(function).unwrap_or_else(||
                PropertyRequirement::declared_function(function.is_pure, function.is_meta)),
        };
        if function.body.is_some() && !bound.may_be_async() {
            // A checked body also retires its parameters. Publishing a finite
            // footprint here makes it authoritative for later local calls.
            let stored = self.returned_record_inputs(function, Some(result));
            let tuple_owner = Self::source_forwarding_expression(function)
                .and_then(|value| self.returned_tuple_owner(value, result));
            let transferred = Self::source_forwarding_expression(function)
                .and_then(|value| forwarded_parameter_index(function, value));
            let stored_input = self.transferred_raw_store_input(function);
            let slot_init_input = self.transferred_slot_init_input(function);
            let variant_return_input = self.transferred_returned_variant_input(function, result);
            for (position, (parameter, input)) in function.params.iter().zip(inputs).enumerate() {
                use verum_ast::FunctionParamKind::*;
                let (ty, binding) = match &parameter.kind {
                    Regular { pattern, .. } => (self.unifier.apply(input), match &pattern.kind {
                        PatternKind::Ident { name, .. } => Some(&name.name),
                        _ => None,
                    }),
                    SelfValue | SelfValueMut | SelfOwn | SelfOwnMut => {
                        let Some(ty) = self.type_registry.lookup_var(parameter.span, &Text::from("self")) else {
                            return PropertyRequirement::Unrestricted;
                        };
                        (self.unifier.apply(ty), None)
                    }
                    _ => continue,
                };
                if self.return_value_has_trivial_cleanup(&ty) || self.storage_cleanup(&ty, parameter.span, None)
                    || (Some(position) == transferred && self.returned_input_type_matches(&ty, result)) { continue; }
                if Some(position) == stored_input && self.type_contains_affine(&ty) { continue; }
                if Some(position) == slot_init_input { continue; }
                if Some(position) == variant_return_input { continue; }
                if binding.is_some_and(|name| self.tuple_transfers_input(tuple_owner.as_ref(), name, &ty)) { continue; }
                if let Some(field) = binding.and_then(|name| stored.as_ref()?.get(name))
                    && self.returned_copy_keeps_callables(&ty, field, parameter.span) { continue; }
                if let Some(name) = binding
                    && let Some(tail) = Self::source_forwarding_expression(function)
                    && (self.returned_cubical_refl_witness(tail, name, result)
                        || Self::moved_into_returned_closure(tail, name)
                        || self.is_dependent_proof_index_parameter(function, tail, name, result))
                {
                    continue;
                }
                return PropertyRequirement::Unrestricted;
            }
        }
        for parameter in &function.params {
            if let verum_ast::FunctionParamKind::Regular { default_value: Some(value), .. } = &parameter.kind {
                bound = bound.join(&self.callable_body_bound(value));
            }
        }
        for expression in function.requires.iter().chain(&function.ensures) {
            bound = bound.join(&self.callable_body_bound(expression));
        }
        bound
    }

    /// A pure constructor for a dependent proof record (such as
    /// `fiber(f, b, point, path) -> Fiber<A, B>(f, b) { Fiber { point, path } }`)
    /// takes parameters solely as dependent type indices (`value_args`) or
    /// direct fields of the returned proof-bearing record.
    fn is_dependent_proof_index_parameter(
        &self,
        function: &FunctionDecl,
        tail: &Expr,
        param_name: &Text,
        result: &Type,
    ) -> bool {
        use super::write_places::unparen;
        let ExprKind::Record { fields: init_fields, base: None, .. } = &unparen(tail).kind else {
            return false;
        };
        let Some(ret_ast) = function.return_type.as_ref() else {
            return false;
        };
        let verum_ast::ty::TypeKind::DependentApp { value_args, .. } = &ret_ast.kind else {
            return false;
        };
        let is_index_arg = value_args.iter().any(|arg| {
            matches!(
                &unparen(arg).kind,
                ExprKind::Path(path) if path.as_ident().is_some_and(|id| &id.name == param_name)
            )
        });
        let is_stored_field = init_fields.iter().any(|field| match &field.value {
            None => &field.name.name == param_name,
            Some(expr) => matches!(
                &unparen(expr).kind,
                ExprKind::Path(path) if path.as_ident().is_some_and(|id| &id.name == param_name)
            ),
        });
        if !is_index_arg && !is_stored_field {
            return false;
        }
        let Some(Type::Record(fields)) = self.expand_generic_to_record(result) else {
            return false;
        };
        fields
            .values()
            .any(|ty| ty.contains_type(|t| matches!(t, Type::Eq { .. } | Type::PathType { .. })))
    }

    pub(super) fn callable_function_body_bound(
        &mut self,
        body: &verum_ast::FunctionBody,
    ) -> PropertyRequirement {
        if !self.synchronous_cleanup(ScopeCleanup::for_body(self, body), None, None) { return PropertyRequirement::Unrestricted; }
        let local = self.property_inferrer.infer_function_body(body);
        let mut calls = Calls {
            unproved_call: None,
            checker: self,
            bound: PropertyRequirement::AtMost(local),
            source: None,
            obligations: None,
            specialization: None,
        };
        match body {
            verum_ast::FunctionBody::Block(block) => calls.visit_block(block),
            verum_ast::FunctionBody::Expr(expr) => calls.visit_expr(expr),
        }
        calls.bound
    }

    /// A complete, statement-free forwarding expression has no hidden local
    /// work. This is a restricted proof form, not a second expression inferrer.
    pub(super) fn source_forwarding_expression(function: &FunctionDecl) -> Option<&Expr> {
        use verum_ast::decl::FunctionBody;
        match function.body.as_ref()? {
            FunctionBody::Block(block) if block.stmts.is_empty() => block.expr.as_deref(),
            FunctionBody::Expr(expression) => Some(expression),
            _ => None,
        }
    }

    /// A wrapper around a selected raw write moves its affine argument into
    /// the same slot. Every expression outside the call must be a plain block.
    pub(super) fn transferred_raw_store_input(&self, function: &FunctionDecl) -> Option<usize> {
        fn only_expression(block: &verum_ast::Block) -> Option<&Expr> {
            match (block.stmts.as_slice(), block.expr.as_deref()) {
                ([], Some(value)) => Some(value),
                ([stmt], None) if stmt.attributes.is_empty() => match &stmt.kind {
                    verum_ast::StmtKind::Expr { expr, .. } => Some(expr),
                    _ => None,
                },
                _ => None,
            }
        }
        if let Some((_, input)) = raw_store_parameters(function) { return Some(input); }
        let mut call = match function.body.as_ref()? {
            verum_ast::FunctionBody::Block(block) => only_expression(block)?,
            verum_ast::FunctionBody::Expr(value) => value,
        };
        loop {
            call = match &call.kind {
                ExprKind::Block(block) | ExprKind::Unsafe(block) => only_expression(block)?,
                ExprKind::Paren(value) => value,
                _ => break,
            };
        }
        let ExprKind::Call { args, .. } = &call.kind else { return None };
        let (_, target) = self.type_registry.callable_declaration(call.span)?;
        let (destination, input) = raw_store_parameters(target)?;
        if args.len() != 2 || target.params.len() != 2 { return None; }
        let value = forwarded_parameter_index(function, args.get(input)?)?;
        let address = forwarded_parameter_index(function, args.get(destination)?)?;
        (value != address).then_some(value)
    }

    /// Moving an owned value into uninitialized collection storage (`list_storage_init`,
    /// `deque_storage_init`, `map_storage_init`) — directly or through a bounded wrapper
    /// whose other statements never inspect or drop that parameter — transfers ownership
    /// without invoking `Drop` on the element type.
    pub(super) fn transferred_slot_init_input(&self, function: &FunctionDecl) -> Option<usize> {
        self.transferred_slot_init_input_bounded(function, None, 0)
    }

    fn transferred_slot_init_input_bounded(
        &self,
        function: &FunctionDecl,
        owner_type: Option<&Text>,
        depth: u8,
    ) -> Option<usize> {
        use verum_ast::{StmtKind, decl::FunctionBody};
        if depth > 3 {
            return None;
        }
        fn direct_slot_init(function: &FunctionDecl) -> Option<usize> {
            let root = match function.body.as_ref()? {
                FunctionBody::Block(b) => match (b.stmts.as_slice(), b.expr.as_deref()) {
                    ([], Some(e)) => e,
                    ([s], None) if s.attributes.is_empty() => match &s.kind {
                        StmtKind::Expr { expr, .. } => expr,
                        _ => return None,
                    },
                    _ => return None,
                },
                FunctionBody::Expr(e) => e,
            };
            let expr = unwrap_single_expr(root)?;
            let ExprKind::MetaFunction { name, args, parenthesized: true } = &expr.kind else {
                return None;
            };
            let op_name = intrinsic_operation_name(name.as_str(), args)?;
            let operation = lookup_intrinsic(&op_name)?.intrinsic;
            if operation.owned_slot_write_carrier().is_none() || args.len() != 4 {
                return None;
            }
            let owner_idx = forwarded_parameter_index(function, &args[1]);
            let value_idx = forwarded_parameter_index(function, &args[3])?;
            (owner_idx != Some(value_idx)).then_some(value_idx)
        }
        fn unwrap_single_expr(mut expr: &Expr) -> Option<&Expr> {
            for _ in 0..4 {
                expr = match &expr.kind {
                    ExprKind::Paren(inner) => inner,
                    ExprKind::Block(b) | ExprKind::Unsafe(b) => match (b.stmts.as_slice(), b.expr.as_deref()) {
                        ([], Some(e)) => e,
                        ([s], None) if s.attributes.is_empty() => match &s.kind {
                            StmtKind::Expr { expr, .. } => expr,
                            _ => return None,
                        },
                        _ => return None,
                    },
                    _ => return Some(expr),
                };
            }
            Some(expr)
        }
        fn expr_mentions_ident(expr: &Expr, target: &str) -> bool {
            let mut work = List::from_single(expr);
            let mut steps = 0usize;
            while let Some(cur) = work.pop() {
                steps += 1;
                if steps > 64 { return true; }
                match &cur.kind {
                    ExprKind::Path(p) => {
                        if p.as_ident().is_some_and(|id| id.as_str() == target) { return true; }
                    }
                    ExprKind::Paren(e) | ExprKind::Unary { expr: e, .. } | ExprKind::Field { expr: e, .. } => {
                        work.push(e);
                    }
                    ExprKind::Binary { left, right, .. } => {
                        work.push(left);
                        work.push(right);
                    }
                    ExprKind::Call { func, args, .. } => {
                        work.push(func);
                        for a in args { work.push(a); }
                    }
                    ExprKind::MethodCall { receiver, args, .. } => {
                        work.push(receiver);
                        for a in args { work.push(a); }
                    }
                    ExprKind::If { condition, then_branch, else_branch } => {
                        for cond in &condition.conditions {
                            if let verum_ast::expr::ConditionKind::Expr(e) = cond { work.push(e); }
                            else { return true; }
                        }
                        for s in &then_branch.stmts {
                            if let StmtKind::Expr { expr, .. } = &s.kind { work.push(expr); }
                            else { return true; }
                        }
                        if let Some(e) = &then_branch.expr { work.push(e); }
                        if let Some(e) = else_branch { work.push(e); }
                    }
                    ExprKind::Block(b) | ExprKind::Unsafe(b) => {
                        for s in &b.stmts {
                            if let StmtKind::Expr { expr, .. } = &s.kind { work.push(expr); }
                            else { return true; }
                        }
                        if let Some(e) = &b.expr { work.push(e); }
                    }
                    ExprKind::Literal(_) => {}
                    _ => return true,
                }
            }
            false
        }
        if let Some(idx) = direct_slot_init(function) {
            return Some(idx);
        }
        let FunctionBody::Block(block) = function.body.as_ref()? else { return None };
        let mut exprs: List<&Expr> = List::new();
        for stmt in &block.stmts {
            if !stmt.attributes.is_empty() { return None; }
            let StmtKind::Expr { expr, .. } = &stmt.kind else { return None };
            exprs.push(expr);
        }
        if let Some(tail) = &block.expr {
            exprs.push(tail);
        }
        if exprs.is_empty() || exprs.len() > 4 {
            return None;
        }
        let mut transfer: Option<(usize, usize, &str)> = None;
        for (stmt_idx, raw_expr) in exprs.iter().enumerate() {
            let Some(expr) = unwrap_single_expr(raw_expr) else { continue };
            let (target_decl, callee_owner, args, has_receiver) = match &expr.kind {
                ExprKind::Call { func, args, .. } => {
                    let decl = self
                        .type_registry
                        .callable_declaration(expr.span)
                        .map(|(_, d)| d.clone())
                        .or_else(|| {
                            let ExprKind::Path(path) = &func.kind else { return None };
                            let name = path.as_ident()?.as_str();
                            self.ctx
                                .env
                                .lookup(name)
                                .and_then(|scheme| scheme.callable_source.as_ref())
                                .map(|(_, d)| d.clone())
                                .or_else(|| {
                                    // Local lexical declarations or core.intrinsics.memory (e.g. `list_storage_write`).
                                    self.source_type_registration
                                        .local_declarations
                                        .iter()
                                        .rev()
                                        .flat_map(|(_, m)| m.items.iter())
                                        .find_map(|item| match &item.kind {
                                            ItemKind::Function(f) if f.name.as_str() == name => {
                                                Some(verum_common::Shared::new(f.clone()))
                                            }
                                            _ => None,
                                        })
                                        .or_else(|| {
                                            let registry = self.module_registry.read();
                                            let intrinsics = registry.get_by_path_aliased("core.intrinsics.memory")?;
                                            intrinsics.ast.items.iter().find_map(|item| match &item.kind {
                                                ItemKind::Function(f) if f.name.as_str() == name => {
                                                    Some(verum_common::Shared::new(f.clone()))
                                                }
                                                _ => None,
                                            })
                                        })
                                })
                        });
                    let Some(decl) = decl else { continue };
                    (decl, None, args.as_slice(), false)
                }
                ExprKind::MethodCall { receiver, method, args, .. } => {
                    let direct = self
                        .type_registry
                        .callable_declaration(expr.span)
                        .map(|(_, d)| d.clone());
                    let resolved_owner: Option<Text> = self
                        .type_registry
                        .lookup_expr(receiver.span)
                        .and_then(|ty| self.get_exact_type_name(ty))
                        .or_else(|| {
                            if let ExprKind::Path(p) = &receiver.kind
                                && p.as_ident().is_some_and(|id| id.as_str() == "self")
                            {
                                owner_type.cloned()
                            } else {
                                None
                            }
                        });
                    let decl = direct.or_else(|| {
                        let owner = resolved_owner.as_ref()?;
                        let methods = self.inherent_methods.read();
                        methods
                            .get(owner)
                            .or_else(|| {
                                owner
                                    .rsplit_once('.')
                                    .and_then(|(_, short)| methods.get(&Text::from(short)))
                            })
                            .and_then(|m| m.get(&method.name))
                            .and_then(|scheme| scheme.callable_source.as_ref())
                            .map(|(_, d)| d.clone())
                    });
                    let Some(decl) = decl else { continue };
                    (decl, resolved_owner, args.as_slice(), true)
                }
                _ => continue,
            };
            let Some(target_param_idx) = self.transferred_slot_init_input_bounded(
                &target_decl,
                callee_owner.as_ref(),
                depth + 1,
            ) else {
                continue;
            };
            let arg_idx = if has_receiver {
                target_param_idx.checked_sub(1)?
            } else {
                target_param_idx
            };
            let arg = args.get(arg_idx)?;
            let param_idx = forwarded_parameter_index(function, arg)?;
            let param_name = match &function.params.get(param_idx)?.kind {
                verum_ast::FunctionParamKind::Regular { pattern, .. } => match &pattern.kind {
                    PatternKind::Ident { name, .. } => name.as_str(),
                    _ => return None,
                },
                _ => return None,
            };
            if transfer.is_some() {
                return None;
            }
            transfer = Some((stmt_idx, param_idx, param_name));
        }
        let (transfer_stmt, param_idx, param_name) = transfer?;
        for (stmt_idx, raw_expr) in exprs.iter().enumerate() {
            if stmt_idx == transfer_stmt { continue; }
            if expr_mentions_ident(raw_expr, param_name) {
                return None;
            }
        }
        Some(param_idx)
    }

    /// A straight-line block whose tail constructs a variant carrying one
    /// owned parameter directly (`{ acc.push(x); ReduceResult.Continue(acc) }`)
    /// moves that parameter into the result without dropping it locally,
    /// provided earlier statements only borrow it as a method receiver.
    pub(super) fn transferred_returned_variant_input(
        &self,
        function: &FunctionDecl,
        result: &Type,
    ) -> Option<usize> {
        use verum_ast::{StmtKind, decl::FunctionBody};
        let FunctionBody::Block(block) = function.body.as_ref()? else { return None };
        if block.stmts.len() > 4 {
            return None;
        }
        let mut tail = block.expr.as_deref()?;
        for _ in 0..4 {
            match &tail.kind {
                ExprKind::Paren(inner) => tail = inner,
                _ => break,
            }
        }
        if self.type_registry.constructed_value(tail.span).is_none() {
            return None;
        }
        let args = match &tail.kind {
            ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => args.as_slice(),
            _ => return None,
        };
        if args.len() != 1 {
            return None;
        }
        let param_idx = forwarded_parameter_index(function, &args[0])?;
        let param_name = match &function.params.get(param_idx)?.kind {
            verum_ast::FunctionParamKind::Regular { pattern, .. } => match &pattern.kind {
                PatternKind::Ident { name, .. } => name.as_str(),
                _ => return None,
            },
            _ => return None,
        };
        // Earlier statements must be plain expression statements that do not
        // move, drop, or return early; borrowing `param_name` as a method receiver
        // leaves the owned value intact for the tail constructor.
        for stmt in &block.stmts {
            if !stmt.attributes.is_empty() {
                return None;
            }
            let StmtKind::Expr { expr, .. } = &stmt.kind else { return None };
            match &expr.kind {
                ExprKind::MethodCall { receiver, args, .. } => {
                    let recv_is_param = forwarded_parameter_index(function, receiver) == Some(param_idx);
                    if !recv_is_param {
                        return None;
                    }
                    if args.iter().any(|arg| forwarded_parameter_index(function, arg) == Some(param_idx)) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        let _ = (param_name, result);
        Some(param_idx)
    }

    /// Identify the borrowed input whose previous contents a selected exchange
    /// returns. A forwarding call has to resolve in the declaring module and
    /// its other operand must be independent of the slot being handed over.
    pub(super) fn exchange_parameters(&self, span: Span) -> Option<(usize, Option<usize>)> {
        use verum_ast::{FunctionParamKind, ty::TypeKind};
        use verum_vbc::intrinsics::registry::{CodegenStrategy, InlineSequenceId};

        fn input_type(function: &FunctionDecl, index: usize) -> Option<&verum_ast::Type> {
            match &function.params.get(index)?.kind {
                FunctionParamKind::Regular { ty, .. } => Some(ty), _ => None,
            }
        }
        fn generic_name(ty: &verum_ast::Type) -> Option<&Text> {
            let TypeKind::Path(path) = &ty.kind else { return None; };
            Some(&path.as_ident()?.name)
        }
        fn value_type(function: &FunctionDecl, slot: usize) -> Option<&Text> {
            let TypeKind::Reference { mutable: true, inner } = &input_type(function, slot)?.kind
                else { return None; };
            let result = generic_name(function.return_type.as_ref()?)?;
            (generic_name(inner)? == result && function.generics.iter().any(|param|
                matches!(&param.kind, verum_ast::ty::GenericParamKind::Type { name, .. } if name.name == *result)))
                .then_some(result)
        }
        fn direct(function: &FunctionDecl) -> Option<(usize, usize)> {
            if !has_explicit_source_semantics(function) || function.params.len() != 2 { return None; }
            let (operation, [destination, incoming]) = direct_intrinsic_body(function)? else { return None; };
            if !matches!(operation.strategy, CodegenStrategy::InlineSequence(InlineSequenceId::Replace)) {
                return None;
            }
            let slot = forwarded_parameter_index(function, destination)?;
            let value = forwarded_parameter_index(function, incoming)?;
            (slot != value && generic_name(input_type(function, value)?)? == value_type(function, slot)?)
                .then_some((slot,value))
        }

        let selected = |owner: &Text, function: &FunctionDecl| -> Option<(usize, usize)> {
            if function.body.is_some() { return direct(function); }
            if !has_explicit_source_semantics(function) || function.params.len() != 2
                || function.generics.len() != 1 || function.is_method()
                || generic_name(input_type(function, 1)?)? != value_type(function, 0)? {
                return None;
            }
            let meta = self.core_metadata.as_deref()?;
            let name = verum_common::qualified_name::qualify_module_name(owner, &function.name.name);
            let decl = meta.get_function(name.as_str())?;
            if decl.name != name || decl.origin_module_path.as_ref().unwrap_or(&decl.module_path) != owner
                || decl.source_signature.as_deref() != Some(function) {
                return None;
            }
            // Only executable evidence is cached. Recheck the selected
            // declaration above on every use, even at a previously seen span.
            let accepted = *self.source_type_registration.slot_exchanges.borrow_mut()
                .entry(name.clone()).or_insert_with(|| meta.replay_owned_slot_exchange(&name).is_some());
            accepted.then_some((0, 1))
        };
        let (owner, function) = self.type_registry.callable_declaration(span)?;
        if let Some((slot, value)) = selected(owner, function) { return Some((slot, Some(value))); }
        if !has_explicit_source_semantics(function) { return None; }
        let forwarded = Self::source_forwarding_expression(function)?;
        let ExprKind::Call { func, args, type_args } = &forwarded.kind
            else { return None; };
        if !type_args.is_empty() || args.len() != 2 || forwarded_parameter_index(function, func).is_some() {
            return None;
        }
        let ExprKind::Path(path) = &func.kind else { return None; };
        let (destination, incoming) = match self.type_registry.callable_declaration(forwarded.span) {
            Some((declaring, leaf)) => selected(declaring, leaf)?,
            None => {
                let (_, leaf) = self.source_function_for_properties(owner, &path.as_ident()?.name)?;
                direct(leaf.declaration())?
            }
        };
        let slot = forwarded_parameter_index(function, args.get(destination)?)?;
        let stored = value_type(function, slot)?;
        let replacement = args.get(incoming)?;
        if let Some(value) = forwarded_parameter_index(function, replacement) {
            return (function.params.len() == 2 && value != slot
                && generic_name(input_type(function, value)?)? == stored)
                .then_some((slot, Some(value)));
        }
        let ExprKind::MethodCall { receiver, args, type_args, .. } = &replacement.kind else {
            return None;
        };
        (function.params.len() == 1 && args.is_empty() && type_args.is_empty()
            && matches!(&receiver.kind, ExprKind::Path(path)
                if path.as_ident().is_some_and(|name| &name.name == stored))
            && forwarded_parameter_index(function, receiver).is_none()).then_some((slot, None))
    }

    fn direct_intrinsic_operands(expression: &Expr) -> Option<(PropertyRequirement, &[Expr])> {
        let ExprKind::MetaFunction { name, args, parenthesized: true } = &expression.kind
            else { return None; };
        let operation = intrinsic_operation_name(&name.name, args)?;
        let registered = lookup_intrinsic(&operation)?;
        let operands = args.as_slice().get(1..)?;
        if operands.len() != usize::from(registered.intrinsic.param_count) { return None; }
        let bound = intrinsic_requirement(&operation)?;
        bound.finite_footprint()?;
        Some((bound, operands))
    }

    /// Numeric conversions are supplied by the language registrar. A foreign
    /// nominal with a scalar-looking name cannot authorize its own conversion.
    pub(super) fn forwarding_scalar(&self, ty: &Type) -> bool {
        match ty {
            Type::Int | Type::Float | Type::Bool | Type::Char => true,
            Type::Named { path, args } if args.is_empty() => path.as_ident().is_some_and(|name| {
                verum_common::well_known_types::type_names::is_numeric_type(&name.name)
                    && self.ctx.builtin_type_definition(&name.name).is_some_and(|declared|
                        self.unifier.normalize_aliases(declared) == *ty)
            }),
            _ => false,
        }
    }

    /// Only declared references are forwarded; copying owned operands or
    /// adapting a reference could execute Clone/Deref. Generic identities come
    /// from the declaration frame, never from arbitrary unification variables.
    /// The only composed body supported here is a call to an intrinsic leaf,
    /// optionally followed by an ordinary checked scalar conversion.
    fn source_intrinsic_forwarding_bound(
        &mut self,
        function: &FunctionDecl,
    ) -> Option<PropertyRequirement> {
        use verum_ast::{decl::FunctionParamKind, ty::{GenericParamKind, PathSegment}};
        use crate::context::GenericBinder;
        if has_implicit_call_computation(function)
            || function.throws_clause.is_some()
            || function.generics.iter().any(|parameter| !matches!(parameter.kind,
                GenericParamKind::Type { .. })) { return None; }
        let expression = Self::source_forwarding_expression(function)?;
        let (operation, cast) = match &expression.kind {
            ExprKind::Cast { expr, ty } => (expr.as_ref(), Some(ty)),
            _ => (expression, None),
        };
        let direct = Self::direct_intrinsic_operands(operation);
        let mut selected = None;
        let operands = if let Some((_, operands)) = &direct {
            if cast.is_some() { return None; }
            *operands
        } else {
            let ExprKind::Call { func, args, type_args } = &operation.kind else { return None; };
            if !type_args.is_empty() { return None; }
            let ExprKind::Path(path) = &func.kind else { return None; };
            let callee = path.as_ident()?;
            let (owner, declaration) = self.source_function_for_properties(
                &self.current_module_path, &callee.name,
            )?;
            // Do not recursively speculate through arbitrary source calls.
            // A leaf is either the declared intrinsic or its exact operation.
            if intrinsic_declaration_bound(declaration.declaration()).is_none()
                && Self::source_forwarding_expression(declaration.declaration())
                    .and_then(Self::direct_intrinsic_operands).is_none() { return None; }
            selected = Some((callee.name.clone(), owner, declaration));
            args.as_slice()
        };
        let declared_variables: Set<TypeVar> = self.decl_param_frames.last().into_iter()
            .flat_map(|frame| frame.values()).filter_map(|ty| match GenericBinder::declared(ty) {
                Ok(GenericBinder::Type(variable)) => Some(variable), _ => None,
            }).collect();
        let known = |ty: &Type| ty.free_vars().iter().all(|var| declared_variables.contains(var))
            && !ty.contains_type(|part| matches!(part, Type::Unknown | Type::Placeholder { .. }));
        let mut parameters = Map::new();
        for parameter in &function.params {
            let (name, ty) = match &parameter.kind {
                FunctionParamKind::Regular { pattern, ty, .. } => {
                    let PatternKind::Ident { name, by_ref: false, subpattern: None, .. }
                        = &pattern.kind else { return None; };
                    (name.name.clone(), self.declared_type(ty).ok()?)
                }
                receiver => {
                    let ty = Self::declared_receiver_reference(receiver, self.current_self_type.as_ref()?)?;
                    (Text::from("self"), ty)
                }
            };
            ty.reference_parts()?;
            if !known(&ty) || parameters.insert(name, ty).is_some() { return None; }
        }
        let mut actual = List::new();
        for operand in operands {
            let ExprKind::Path(path) = &operand.kind else { return None; };
            let name = match path.segments.as_slice() {
                [PathSegment::Name(name)] => name.name.clone(),
                [PathSegment::SelfValue] => Text::from("self"),
                _ => return None,
            };
            actual.push(self.unifier.normalize_aliases(parameters.get(&name)?));
        }
        let output = function.return_type.as_ref()
            .map(|ty| self.declared_type(ty)).transpose().ok()?.unwrap_or(Type::Unit);
        if !known(&output) { return None; }
        if let Some((bound, _)) = direct { return Some(bound); }
        let (callee, owner, declaration) = selected?;
        // A parameter owns its spelling, even when a module has that function.
        if parameters.contains_key(&callee) { return None; }
        let scheme = self.with_source_signature_scope(&owner, |checker| {
            let previous_self = checker.current_self_type.clone();
            checker.set_current_self_type(None);
            checker.push_decl_param_frame(indexmap::IndexMap::new());
            let scheme = checker.source_function_scheme(declaration.declaration()).ok();
            checker.pop_decl_param_frame();
            checker.set_current_self_type(previous_self);
            scheme
        })?;
        let instance = scheme.try_instantiate().ok()?;
        if !instance.type_bounds.is_empty() || !instance.protocol_bounds.is_empty()
            || !instance.where_clauses.is_empty() || !instance.value_parameters.is_empty()
            || !scheme.universe_params.is_empty() { return None; }
        let Type::Function { params, return_type, property_requirement: bound, .. } = instance.ty
            else { return None; };
        bound.finite_footprint()?;
        if params.len() != actual.len() { return None; }
        // Speculative matching cannot specialize a caller's declared variable.
        // The final exact equality also refuses coercions accepted by unification.
        let mut matcher = crate::unify::Unifier::new();
        matcher.enter_rigid_scope(declared_variables.iter()
            .map(|var| (*var, Text::from("declared parameter"), false, None)));
        let expected: List<_> = params.iter().map(|ty| self.unifier.normalize_aliases(ty)).collect();
        for (expected, actual) in expected.iter().zip(&actual) {
            matcher.unify(expected, actual, operation.span).ok()?;
        }
        if expected.iter().zip(&actual).any(|(expected, actual)| matcher.apply(expected) != *actual) {
            return None;
        }
        let result = matcher.apply(&self.unifier.normalize_aliases(&return_type));
        if !known(&result) { return None; }
        let output = self.unifier.normalize_aliases(&output);
        if let Some(cast) = cast {
            let target = self.declared_type(cast).ok()?;
            if !self.forwarding_scalar(&result) || !self.forwarding_scalar(&target)
                || self.unifier.normalize_aliases(&target) != output { return None; }
            self.check_cast(&result, &target, expression.span, Some(operation)).ok()?;
            Some(bound.join(&PropertyRequirement::value_construction()))
        } else {
            (result == output).then_some(bound)
        }
    }

    pub(super) fn checked_scalar_sum_call(
        &self,
        span: Span,
        params: &[Type],
        result: &Type,
    ) -> bool {
        let [input] = params else { return false };
        let Some((owner, source)) = self.type_registry.callable_declaration(span) else {
            return false;
        };
        if source.body.is_some() || source.generics.len() != 1 || source.params.len() != 1 {
            return false;
        }
        let Some((head, [payload])) = self.conversion_nominal_head(result) else {
            return false;
        };
        let (Some(from), Some(to)) = (self.concrete_scalar(input), self.concrete_scalar(payload))
        else {
            return false;
        };
        self.core_metadata.as_ref().is_some_and(|metadata| {
            metadata.synchronous_scalar_sum(owner, source, from, &head, to).is_some()
        })
    }

    pub(super) fn source_callable_requirement(
        &mut self,
        function: &FunctionDecl,
    ) -> PropertyRequirement {
        if let Some(bound) = intrinsic_declaration_bound(function) {
            return bound;
        }
        if let Some(bound) = self.source_intrinsic_forwarding_bound(function) {
            return bound;
        }
        let declared = PropertyRequirement::declared_function(function.is_pure, function.is_meta);
        if declared.may_be_async()
            && !has_implicit_call_computation(function)
            && self.core_metadata.as_ref().is_some_and(|metadata|
                metadata.checked_synchronous(&self.current_module_path, function))
        {
            return PropertyRequirement::source_callable(false);
        }
        if declared.may_be_async()
            && self.source_body_is_sync(function, &self.current_module_path.clone())
        {
            return PropertyRequirement::source_callable(false);
        }
        declared
    }

    fn source_body_is_sync(&mut self, function: &FunctionDecl, owner: &Text) -> bool {
        let Some(mut calls) = self.source_body_calls(function) else { return false; };
        calls.reverse();
        let mut pending = List::from_single(SourceCallFrame {
            owner: owner.clone(), remaining: calls,
        });
        // A reachable asynchronous or unknown operation is a witness against
        // synchrony. Check every reachable body and edge before accepting.
        // A back edge adds no new obligations and says nothing about termination.
        let mut visited = Map::new();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        while let Some(frame) = pending.last_mut() {
            let Some(path) = frame.remaining.pop() else {
                pending.pop();
                continue;
            };
            let Some(next) = remaining.checked_sub(1) else { return false; };
            remaining = next;
            let (owner, declaration) = match self.source_call_for_properties(&frame.owner, &path) {
                SourceCall::Known(true) => continue,
                SourceCall::Known(false) => return false,
                SourceCall::Declaration(owner, declaration) => (owner, declaration),
            };
            let key = (owner.clone(), declaration.identity());
            if visited.contains_key(&key) { continue; }
            // A callee can invoke its parameter under the declared bound.
            // The actual argument needs its own proof in the caller's scope.
            if !synchronous_parameters(declaration.declaration()).is_empty() {
                return false;
            }
            let Some(mut calls) = self.source_body_calls(declaration.declaration()) else {
                return false;
            };
            visited.insert(key, declaration);
            calls.reverse();
            pending.push(SourceCallFrame { owner, remaining: calls });
        }
        true
    }

    /// Analyze local computation once; unresolved source edges are handled by
    /// the bounded graph traversal, without recursively analyzing callees.
    fn source_body_calls(&mut self, function: &FunctionDecl) -> Option<List<verum_ast::Path>> {
        if function.is_async || function.is_generator || function.std_attr.is_some()
            || !function.contexts.is_empty() {
            return None;
        }
        if let Some(bound) = intrinsic_declaration_bound(function) {
            return (!bound.may_be_async()).then(List::new);
        }
        // A lexical call graph has no instantiated field types or destructor
        // targets. Leave an owned argument to the selected body checker.
        if function.body.is_some() && function.params.iter().any(|parameter| {
            use verum_ast::{FunctionParamKind as Param, TypeKind};
            match &parameter.kind {
                Param::Regular { ty, .. } => !matches!(ty.kind, TypeKind::Unit | TypeKind::Never
                    | TypeKind::Bool | TypeKind::Int | TypeKind::Float | TypeKind::Char | TypeKind::Text
                    | TypeKind::Reference { .. } | TypeKind::CheckedReference { .. } | TypeKind::UnsafeReference { .. }
                    | TypeKind::Pointer { .. } | TypeKind::VolatilePointer { .. }),
                Param::SelfValue | Param::SelfValueMut | Param::SelfOwn | Param::SelfOwnMut => true,
                _ => false,
            }
        }) { return None; }
        // Before inference the values retired at locals and discarded
        // expressions have no checked types. They belong to the selected-body
        // pass, even when the syntax contains no explicit call.
        if function.body.as_ref().is_some_and(|body| !ScopeCleanup::for_body(self, body).is_empty()) {
            return None;
        }
        // The ABI is carried by the declaration, including across imports and
        // metadata. Foreign calls return on the calling stack. They may perform
        // IO, mutate and fail; synchronous is not a promise of purity.
        let mut local = match &function.body {
            Some(body) => self.property_inferrer.infer_function_body(body),
            None if function.extern_abi.is_some() => PropertySet::pure(),
            None => return None,
        };
        for param in &function.params {
            if let verum_ast::FunctionParamKind::Regular {
                default_value: Some(value),
                ..
            } = &param.kind
            {
                local = local.union(&self.property_inferrer.infer_local_operations(value));
            }
        }
        for guard in function.requires.iter().chain(&function.ensures) {
            local = local.union(&self.property_inferrer.infer_local_operations(guard));
        }
        let mut source = SourceCalls::default();
        let mut calls = Calls {
            unproved_call: None,
            checker: self,
            bound: PropertyRequirement::AtMost(local),
            source: Some(&mut source),
            obligations: None,
            specialization: None,
        };
        for param in &function.params {
            if let verum_ast::FunctionParamKind::Regular {
                pattern,
                default_value,
                ..
            } = &param.kind
            {
                calls.visit_pattern(pattern);
                if let Some(value) = default_value {
                    calls.visit_expr(value);
                }
            }
        }
        for guard in function.requires.iter().chain(&function.ensures) {
            calls.visit_expr(guard);
        }
        match &function.body {
            Some(verum_ast::FunctionBody::Block(block)) => calls.visit_block(block),
            Some(verum_ast::FunctionBody::Expr(expr)) => calls.visit_expr(expr),
            None => {}
        }
        if calls.bound.may_be_async() {
            return None;
        }
        if source.unresolved.is_empty() {
            return Some(List::new());
        }
        if source.nested_item {
            return None;
        }
        let synchronous = synchronous_parameters(function);
        source.unresolved.retain(|path| !path.as_ident().is_some_and(|name|
            synchronous.contains(&name.name) && !source.rebound.contains(&name.name)));
        if source.unresolved.iter().any(|path| matches!(path.segments.first(),
            Some(verum_ast::ty::PathSegment::Name(name)) if source.bindings.contains(&name.name))) {
            return None;
        }
        Some(source.unresolved)
    }

    fn source_call_for_properties(
        &mut self,
        owner: &Text,
        path: &verum_ast::Path,
    ) -> SourceCall {
        use verum_ast::{TypeDeclBody, ty::PathSegment};
        if let Some(name) = path.as_ident() {
            if let Some((target, declaration)) = self.source_function_for_properties(owner, &name.name) {
                return SourceCall::Declaration(target, declaration);
            }
            let (value_binding, name_binding) = self.source_receiver_shadowing(owner, &name.name);
            if value_binding { return SourceCall::Known(false); }
            if !name_binding && self.with_declaring_source_items(owner, |items| {
                let mut matches = items.iter()
                    .filter(|item| self.cfg_evaluator.should_include(&item.attributes))
                    .filter_map(|item| match &item.kind {
                        ItemKind::Type(declaration) => match &declaration.body {
                            TypeDeclBody::Variant(variants) | TypeDeclBody::Inductive(variants) => Some(variants),
                            _ => None,
                        },
                        _ => None,
                    })
                    .flatten()
                    .filter(|variant| variant.name.name == name.name
                        && variant.data.is_some()
                        && self.cfg_evaluator.should_include(&variant.attributes));
                matches.next().is_some() && matches.next().is_none()
            }).unwrap_or(false) {
                return SourceCall::Known(true);
            }
            return SourceCall::Known(self.with_source_signature_scope(owner, |checker|
                checker.declaring_source_type_declaration(&name.name))
                .is_some_and(|(declaration, _)| matches!(declaration.body, TypeDeclBody::Tuple(_))));
        }
        let Some(PathSegment::Name(member)) = path.segments.last() else { return SourceCall::Known(false); };
        let mut receiver = path.clone();
        receiver.segments.pop();
        // Resolve the written module path exactly once, using the same relative
        // path semantics as mounts. A found namespace owns a failed lookup too.
        let module_path = verum_modules::imports::path_to_module_path_resolved(
            &receiver, &verum_modules::ModulePath::from_str(owner));
        let (value_bound, lexical_bound) = match receiver.segments.first() {
            Some(PathSegment::Name(name)) => self.source_receiver_shadowing(owner, &name.name),
            _ => (false, false),
        };
        if value_bound { return SourceCall::Known(false); }
        let module = if lexical_bound { None } else {
            self.module_registry.read().get_by_path_aliased(&module_path.to_string())
        };
        if let Some(module) = module {
            if !module.exports.is_visible_from_path(&member.name,
                &verum_modules::ModulePath::from_str(owner)) { return SourceCall::Known(false); }
            let Some(export) = module.exports.get(&member.name) else { return SourceCall::Known(false); };
            let origin = self.module_registry.read().get(export.source_module);
            let Some(origin) = origin else { return SourceCall::Known(false); };
            let original = export.original_name.as_ref().unwrap_or(&member.name);
            let owner = origin.path.to_string().into();
            return match self.source_function_in(CallableSource::Registered(origin), original) {
                Some(function) => SourceCall::Declaration(owner, function),
                None => SourceCall::Known(false),
            };
        }
        // A nominal receiver selects its own declaration and implementation,
        // never a same-named method belonging to the importing module.
        let Some(name) = receiver.as_ident() else { return SourceCall::Known(false); };
        let selected = self.with_source_signature_scope(owner, |checker|
            checker.declaring_source_type_declaration(name.name.as_str()));
        let Some((mut declaration, mut target)) = selected else { return SourceCall::Known(false); };
        let mut visited = Set::new();
        while let TypeDeclBody::Alias(alias) = &declaration.body {
            // A transparent name introduces no runtime call. Walk its declaring
            // scope; substitutions and competing impls need typed selection.
            if !declaration.generics.is_empty() || !declaration.value_params.is_empty()
                || declaration.generic_where_clause.is_some() || declaration.meta_where_clause.is_some()
                || declaration.resource_modifier.is_some() || visited.len() == MAX_SOURCE_CALL_STEPS
                || !visited.insert((target.clone(), declaration.span))
                || !matches!(self.source_static_function_for_properties(
                    &target, &declaration.name.name, &member.name), Ok(None))
            {
                return SourceCall::Known(false);
            }
            let verum_ast::TypeKind::Path(path) = &alias.kind else { return SourceCall::Known(false); };
            let Some(name) = path.as_ident() else { return SourceCall::Known(false); };
            let next = self.with_source_signature_scope(&target, |checker|
                checker.declaring_source_type_declaration(&name.name));
            let Some(next) = next else { return SourceCall::Known(false); };
            (declaration, target) = next;
        }
        match self.source_static_function_for_properties(&target, &declaration.name.name, &member.name) {
            Ok(Some(function)) => {
                if target != *owner && function.declaration().visibility != verum_ast::Visibility::Public { return SourceCall::Known(false); }
                SourceCall::Declaration(target, function)
            }
            Err(()) => SourceCall::Known(false),
            Ok(None) => SourceCall::Known(matches!(&declaration.body, TypeDeclBody::Variant(variants) | TypeDeclBody::Inductive(variants)
                if variants.iter().any(|variant| variant.name.name == member.name
                    && self.cfg_evaluator.should_include(&variant.attributes)))),
        }
    }

    // A local binding owns its spelling. In particular an imported namespace,
    // type, or global value cannot borrow the contract of an unrelated global
    // module with the same name. Ordinary typed calls still resolve these
    // bindings; preliminary declaration analysis remains conservative.
    fn source_receiver_shadowing(&self, owner: &Text, name: &Text) -> (bool, bool) {
        self.source_receiver_bindings(owner, name, false)
    }

    /// A raw registered source can omit the synthetic prelude mount present
    /// during body checking. Resolve it in this declaration's scope before
    /// assigning a bare call the authority of a language operation.
    pub(super) fn source_allows_builtin_trap(&self, name: &Text) -> bool {
        !self.source_receiver_bindings(&self.current_module_path, name, true).1
    }

    fn source_receiver_bindings(&self, owner: &Text, name: &Text, include_prelude: bool) -> (bool, bool) {
        use super::source_declarations::{source_mount_targets, MountTargetKind};
        let registry = self.module_registry.read();
        let registered = registry.get_by_path_aliased(owner);
        let module = self.source_type_registration.local_declarations.iter().rev()
            .find(|(path, _)| path == owner).map(|(_, module)| module.as_ref())
            .or_else(|| registered.as_ref().map(|module| &module.ast));
        let Some(module) = module else { return (false, include_prelude); };
        if include_prelude
            && let Some(prelude) = verum_ast::prelude::implicit_prelude_path(module)
            && let Some(module) = self.get_module_with_path_aliases(prelude, &registry)
            && module.exports.get(name).is_some()
        {
            return (false, true);
        }
        let mut bound = false;
        let mut value = false;
        let header = module.file_header_index();
        for (index, item) in module.items.iter().enumerate() {
            if Some(index) == header
                || !self.cfg_evaluator.should_include(&item.attributes) { continue; }
            match &item.kind {
                ItemKind::Const(value) if &value.name.name == name => return (true, true),
                ItemKind::Static(value) if &value.name.name == name => return (true, true),
                ItemKind::Function(value) if &value.name.name == name => return (true, true),
                ItemKind::Type(value) if &value.name.name == name => bound = true,
                ItemKind::Module(value) if &value.name.name == name => bound = true,
                ItemKind::Mount(mount) => source_mount_targets(mount,
                    &verum_modules::ModulePath::from_str(owner), name, |target, kind| {
                        let kind = match kind {
                            MountTargetKind::Named => {
                                bound = true;
                                if registry.get_by_path_aliased(&target.to_string()).is_some() { return; }
                                target.parent().and_then(|parent| registry.get_by_path_aliased(&parent.to_string()))
                                    .and_then(|module| module.exports.get(target.name()?).map(|export| export.kind))
                            }
                            MountTargetKind::Glob => registry.get_by_path_aliased(&target.to_string())
                                .and_then(|module| module.exports.get(name).map(|export| export.kind)),
                        };
                        if let Some(kind) = kind {
                            bound = true;
                            value |= !matches!(kind, verum_modules::ExportKind::Type | verum_modules::ExportKind::Module);
                        }
                    }),
                _ => {},
            }
        }
        (value, bound)
    }

    fn source_static_function_for_properties(
        &self, owner: &Text, receiver: &Text, name: &Text,
    ) -> std::result::Result<Option<SourceFunction>, ()> {
        use verum_ast::{decl::{ImplKind, ImplItemKind, FunctionParamKind}, TypeKind};
        let registry = self.module_registry.read();
        let registered = registry.get_by_path_aliased(owner);
        let source = self.source_type_registration.local_declarations.iter().rev()
            .find(|(path, _)| path == owner).map(|(_, module)| CallableSource::Lexical(module.clone()))
            .or_else(|| registered.clone().map(CallableSource::Registered)).ok_or(())?;
        let module = source.module();
        let mut selected = None;
        for (item_index, item) in module.items.iter().enumerate() {
            if !self.cfg_evaluator.should_include(&item.attributes) { continue; }
            let ItemKind::Impl(implementation) = &item.kind else { continue; };
            // A generic or constrained implementation requires ordinary typed
            // selection. Do not invent its applicability from a spelling.
            let ImplKind::Inherent(target) = &implementation.kind else { continue; };
            let TypeKind::Path(target) = &target.kind else { continue; };
            if !target.as_ident().is_some_and(|name| &name.name == receiver) { continue; }
            for (member, method) in implementation.items.iter().enumerate() {
                let ImplItemKind::Function(function) = &method.kind else { continue; };
                if &function.name.name != name || !self.cfg_evaluator.should_include(&method.attributes)
                    || !self.cfg_evaluator.should_include(&function.attributes) { continue; }
                if selected.is_some() || !implementation.generics.is_empty()
                    || implementation.generic_where_clause.is_some()
                    || implementation.meta_where_clause.is_some()
                    || implementation.specialize_attr.is_some()
                    || function.params.iter()
                    .any(|param| !matches!(param.kind, FunctionParamKind::Regular { .. })) { return Err(()); }
                selected = Some(SourceFunction { source: source.clone(), item: item_index, member: Some(member) });
            }
        }
        Ok(selected)
    }

    pub(super) fn declared_index_source(
        &mut self,
        name: &Text,
        span: Span,
    ) -> Result<Option<(Text, FunctionDecl)>> {
        let header = |owner: &Text, function: &FunctionDecl| {
            verum_ast::source_signature::capture_source_signature(function, false)
                .map(|header| Some((owner.clone(), header)))
                .map_err(|message| crate::TypeError::OtherWithCodeSpanned {
                    code: "E405".into(),
                    msg: message,
                    span,
                })
        };
        if let Some(scheme) = self.ctx.env.lookup(name) {
            self.check_value_declaration_visibility(scheme, span)?;
            if let Some((owner, function)) = &scheme.callable_source
                && !function.is_method()
                && !scheme.declared_inherent
                && scheme.protocol_implementation.is_none()
            {
                return header(owner, function);
            }
            if self.ctx.env.flow_binding(name).is_some() {
                return Ok(None);
            }
        }
        let Some((owner, selected)) =
            self.source_function_for_properties(&self.current_module_path, name)
        else {
            return Ok(None);
        };
        if selected.member.is_some() {
            return Ok(None);
        }
        header(&owner, selected.declaration())
    }

    /// Before a source method has been checked, only direct function bindings
    /// in its own module can complete the proof. Dynamic or ambiguous targets
    /// retain their open contract.
    fn source_function_for_properties(
        &self,
        owner: &Text,
        name: &Text,
    ) -> Option<(Text, SourceFunction)> {
        use super::source_declarations::{MountTargetKind, source_mount_targets};
        let registry = self.module_registry.read();
        let registered = self.get_module_with_path_aliases(owner, &registry);
        // A currently checked source need not yet be a registry entry. Its
        // complete lexical inventory (including mounts) still owns resolution.
        let source = self.source_type_registration.local_declarations.iter().rev()
            .find(|(path, _)| path == owner).map(|(_, module)| CallableSource::Lexical(module.clone()))
            .or_else(|| registered.clone().map(CallableSource::Registered))?;
        let module = source.module();
        let path = registered.as_ref().map_or_else(
            || verum_modules::ModulePath::from_str(owner), |module| module.path.clone(),
        );
        let included = |item: &&verum_ast::Item| self.cfg_evaluator.should_include(&item.attributes);
        if let Some(function) = self.source_function_in(source.clone(), name) {
            return Some((path.to_string().into(), function));
        }
        if module.items.iter().filter(included).any(|item| match &item.kind {
            ItemKind::Const(value) => &value.name.name == name,
            ItemKind::Static(value) => &value.name.name == name,
            _ => false,
        }) {
            return None;
        }
        let mut named = List::new();
        let mut glob = List::new();
        for item in module.items.iter().filter(included) {
            if let ItemKind::Mount(mount) = &item.kind {
                source_mount_targets(mount, &path, name, |target, kind| match kind {
                    MountTargetKind::Named => {
                        if let (Some(parent), Some(leaf)) = (target.parent(), target.name()) {
                            named.push((parent, leaf.clone()));
                        }
                    }
                    MountTargetKind::Glob => glob.push((target, name.clone())),
                });
            }
        }
        let explicit = !named.is_empty();
        let mut selected = None;
        for (path, leaf) in if explicit { named } else { glob } {
            let target = self.get_module_with_path_aliases(&path.to_string(), &registry)?;
            let Some(export) = target.exports.get(&leaf) else {
                if explicit {
                    return None;
                }
                continue;
            };
            if export.kind != verum_modules::ExportKind::Function
                || export.visibility != verum_ast::Visibility::Public
            {
                return None;
            }
            let origin = registry.get(export.source_module)?;
            let original = export.original_name.as_ref().unwrap_or(&leaf);
            let owner = Text::from(origin.path.to_string());
            let declaration = self.source_function_in(CallableSource::Registered(origin), original)?;
            let key = (owner, declaration);
            if selected.as_ref().is_some_and(|previous: &(Text, SourceFunction)|
                previous.0 != key.0 || previous.1.identity() != key.1.identity()) {
                return None;
            }
            selected = Some(key);
        }
        selected
    }

    fn source_function_in(&self, source: CallableSource, name: &Text) -> Option<SourceFunction> {
        for (index, item) in source.module().items.iter().enumerate() {
            let Some(function) = self.imported_function(item, name) else { continue; };
            if !self.cfg_evaluator.should_include(&function.attributes) { continue; }
            let member = match &item.kind {
                ItemKind::ExternBlock(block) => block.functions.iter()
                    .position(|candidate| std::ptr::eq(candidate, function)),
                _ => None,
            };
            return Some(SourceFunction { source, item: index, member });
        }
        None
    }

    pub(super) fn callable_bound_with_marker(
        bound: PropertyRequirement,
        is_async: bool,
    ) -> PropertyRequirement {
        if is_async {
            bound.join(&PropertyRequirement::AtMost(PropertySet::single(
                ComputationalProperty::Async,
            )))
        } else {
            bound
        }
    }
}
