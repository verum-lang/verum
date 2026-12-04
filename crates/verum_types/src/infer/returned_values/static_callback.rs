use super::{MAX_RETURNED_VALUE_STEPS, TypeChecker, unparen};
use verum_ast::{
    Block, Expr, ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, ItemKind, StmtKind,
    TypeDeclBody, UnOp,
};
use verum_common::{List, Set, Text};

pub(super) enum DeclaredCallbackResult {
    Body(verum_common::Shared<crate::context::ReturnedValue>),
    Static,
}

pub(super) fn declared_callback_result(
    checker: &mut TypeChecker,
    owner: &Text,
    declaration: &FunctionDecl,
) -> Option<DeclaredCallbackResult> {
    // Individual check_item calls can follow a completed preparation without
    // keeping its frame active. Resolve the callback in that same snapshot.
    let prepared = checker
        .source_type_registration
        .prepared_source
        .as_ref()
        .filter(|(path, ast)| {
            path == owner
                && path == &checker.current_module_path
                && ast.file_id == declaration.span.file_id
                && !checker
                    .source_type_registration
                    .local_declarations
                    .iter()
                    .any(|(path, _)| path == owner)
        })
        .cloned();
    let entered = prepared.is_some();
    if let Some(source) = prepared {
        checker
            .source_type_registration
            .local_declarations
            .push(source);
    }
    let result = checker.with_source_signature_scope(owner, |checker| {
        if let Some(body) = super::returned_value(checker, declaration) {
            return Some(DeclaredCallbackResult::Body(body));
        }
        static_result(checker, owner, declaration).map(|()| DeclaredCallbackResult::Static)
    });
    if entered {
        checker.source_type_registration.local_declarations.pop();
    }
    result
}

/// Is every reference in this callback's result borrowed directly from an
/// immutable static in its defining module? Examine all paths to the result.
/// A statement that can return early or introduce a shadow needs its own proof.
fn static_result(checker: &TypeChecker, owner: &str, declaration: &FunctionDecl) -> Option<()> {
    if declaration.is_method()
        || declaration.is_async
        || declaration.is_generator
        || declaration.is_unsafe
        || declaration.extern_abi.is_some()
        || !declaration.contexts.is_empty()
    {
        return None;
    }
    enum Use<'a> {
        Block(&'a Block, bool),
        Value(&'a Expr, bool),
    }
    let mut work = List::from_single(match declaration.body.as_ref()? {
        FunctionBody::Block(block) => Use::Block(block, true),
        FunctionBody::Expr(value) => Use::Value(value, true),
    });
    let mut statics = Set::new();
    let mut remaining = MAX_RETURNED_VALUE_STEPS;
    while let Some(step) = work.pop() {
        remaining = remaining.checked_sub(1)?;
        match step {
            Use::Block(block, result) => {
                if block.stmts.len().saturating_add(work.len()) >= remaining {
                    return None;
                }
                if result {
                    work.push(Use::Value(block.expr.as_deref()?, true));
                } else if let Some(tail) = block.expr.as_deref() {
                    work.push(Use::Value(tail, false));
                }
                for statement in &block.stmts {
                    let StmtKind::Expr { expr, .. } = &statement.kind else {
                        return None;
                    };
                    work.push(Use::Value(expr, false));
                }
            }
            Use::Value(value, result) => match &unparen(value).kind {
                ExprKind::Literal(_) => (),
                ExprKind::Block(block) | ExprKind::Unsafe(block) => {
                    work.push(Use::Block(block, result))
                }
                ExprKind::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    if condition.conditions.len().saturating_add(work.len()) >= remaining {
                        return None;
                    }
                    for test in &condition.conditions {
                        let verum_ast::expr::ConditionKind::Expr(test) = test else {
                            return None;
                        };
                        work.push(Use::Value(test, false));
                    }
                    work.push(Use::Block(then_branch, result));
                    if let Some(other) = else_branch.as_deref() {
                        work.push(Use::Value(other, result));
                    } else if result {
                        return None;
                    }
                }
                ExprKind::Unary {
                    op: UnOp::Ref,
                    expr,
                } if result => {
                    let ExprKind::Path(path) = &unparen(expr).kind else {
                        return None;
                    };
                    let name = &path.as_ident()?.name;
                    if declaration.params.iter().any(|p| matches!(&p.kind, FunctionParamKind::Regular {pattern, ..} if pattern.binds_name(name))) {
                        return None;
                    }
                    statics.insert(name.clone());
                }
                ExprKind::Record {
                    path,
                    fields,
                    base: None,
                } if result => {
                    let (decl, _) =
                        checker.declaring_source_type_declaration(&checker.path_to_string(path))?;
                    let TypeDeclBody::Record(declared) = &decl.body else {
                        return None;
                    };
                    if fields.len() != declared.len()
                        || fields.len().saturating_add(work.len()) >= remaining
                    {
                        return None;
                    }
                    let explicit: Set<_> =
                        fields.iter().map(|field| field.name.name.clone()).collect();
                    if declared
                        .iter()
                        .any(|field| !explicit.contains(&field.name.name))
                    {
                        return None;
                    }
                    for field in fields {
                        if !field.attributes.is_empty() {
                            return None;
                        }
                        work.push(Use::Value(field.value.as_ref()?, true));
                    }
                }
                ExprKind::Tuple(parts) if result => {
                    if parts.len().saturating_add(work.len()) >= remaining {
                        return None;
                    }
                    work.extend(parts.iter().map(|part| Use::Value(part, true)));
                }
                ExprKind::Path(_) if !result => (),
                ExprKind::Unary { expr, .. } | ExprKind::Field { expr, .. } if !result => {
                    work.push(Use::Value(expr, false))
                }
                ExprKind::Binary { left, right, .. } if !result => {
                    work.push(Use::Value(left, false));
                    work.push(Use::Value(right, false));
                }
                _ => return None,
            },
        }
        if work.len() > remaining {
            return None;
        }
    }
    if statics.is_empty() {
        return None;
    }
    checker.with_declaring_source_items(owner, |items| {
        for item in items {
            if let ItemKind::Static(decl) = &item.kind
                && !decl.is_mut
                && checker.cfg_evaluator.should_include_item(item)
            {
                statics.remove(&decl.name.name);
            }
        }
        statics.is_empty().then_some(())
    })?
}
