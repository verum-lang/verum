use super::{binding, name, unparen};
use verum_ast::expr::ConditionKind;
use verum_ast::{
    BinOp, Block, Expr, ExprKind, FunctionBody, Pattern, PatternKind, Stmt, StmtKind, UnOp,
};
use verum_common::{List, Set, Text};

struct Local<'a> {
    pattern: &'a Pattern,
    depth: usize,
    mapper_input: Option<usize>,
}

enum Step<'a> {
    Block(&'a Block, Option<&'a Pattern>),
    Arm(&'a Expr, &'a Pattern, Option<usize>),
    Expr(&'a Expr),
    Statement(&'a Stmt),
    Closure(&'a [verum_ast::expr::ClosureParam], &'a Expr),
    EndClosure(usize),
    Tail(&'a Expr),
    End(usize),
}

fn local<'a>(locals: &'a [Local<'_>], name: &Text) -> Option<&'a Local<'a>> {
    locals
        .iter()
        .rev()
        .find(|local| local.pattern.binds_name(name))
}

fn input_depth<'a>(
    value: &'a Expr,
    callback: &Text,
    argument: usize,
    locals: &[Local<'a>],
    calls: &mut List<&'a Expr>,
) -> Option<usize> {
    if let Some(name) = name(value) {
        return local(locals, name)?.mapper_input;
    }
    let value = unparen(value);
    let ExprKind::Call { func, args, .. } = &value.kind else {
        return None;
    };
    if name(func) != Some(callback) || local(locals, callback).is_some() {
        return None;
    }
    let ExprKind::Unary {
        op: UnOp::Ref,
        expr,
    } = &unparen(args.get(argument)?).kind
    else {
        return None;
    };
    let mut base = unparen(expr);
    for _ in 0..8 {
        match &base.kind {
            ExprKind::Field { expr: inner, .. } => base = unparen(inner),
            _ => break,
        }
    }
    let depth = local(locals, name(base)?)?.depth;
    calls.push(value);
    Some(depth)
}

/// A tuple retains its components. A returned call can also retain any
/// argument passed to it, including a binding moved from a matched case.
fn returns_scoped_payload(
    value: &Expr,
    locals: &[Local<'_>],
    remaining: &mut usize,
) -> Option<bool> {
    let mut work = List::from_single(value);
    while let Some(value) = work.pop() {
        *remaining = remaining.checked_sub(1)?;
        if let Some(selected) = name(value) {
            if local(locals, selected).is_some_and(|entry| entry.mapper_input.is_some()) {
                return Some(true);
            }
            continue;
        }
        let children = match &unparen(value).kind {
            ExprKind::Tuple(items)
            | ExprKind::Call { args: items, .. }
            | ExprKind::MethodCall { args: items, .. } => items.as_slice(),
            _ => continue,
        };
        if children.len() > remaining.saturating_sub(work.len()) {
            return None;
        }
        work.extend(children);
    }
    Some(false)
}

/// Return mapper invocations only when one of their actual results is stored
/// in a longer-lived mutable binding or returned from a matched variant.
pub(super) fn retained_calls<'a>(
    body: &'a FunctionBody,
    callback: &Text,
    argument: usize,
    builtin_drop: bool,
    remaining: &mut usize,
    captured: &mut Set<verum_ast::Span>,
) -> Option<List<&'a Expr>> {
    let mut work = List::from_single(match body {
        FunctionBody::Block(block) => Step::Block(block, None),
        FunctionBody::Expr(value) => Step::Expr(value),
    });
    let mut locals = List::new();
    let mut depth = 0;
    let mut calls = List::new();
    let mut required = false;
    let mut closures = 0usize;
    while let Some(step) = work.pop() {
        *remaining = remaining.checked_sub(1)?;
        let first = calls.len();
        match step {
            Step::Tail(value) => {
                required |= returns_scoped_payload(value, &locals, remaining)?;
                work.push(Step::Expr(value));
            }
            Step::EndClosure(saved) => {
                locals.truncate(saved);
                closures -= 1;
                depth -= 1;
            }
            Step::Closure(params, value) => {
                if params.len() > *remaining || work.len() >= *remaining { return None; }
                *remaining -= params.len();
                closures += 1;
                work.push(Step::EndClosure(locals.len()));
                depth += 1;
                locals.extend(params.iter().map(|p| Local {pattern: &p.pattern, depth, mapper_input: None}));
                if let ExprKind::Block(block) = &unparen(value).kind {
                    if block.stmts.len().saturating_add(work.len()) >= *remaining { return None; }
                    if let Some(tail) = block.expr.as_deref() { work.push(Step::Tail(tail)); }
                    work.extend(block.stmts.iter().rev().map(Step::Statement));
                } else {
                    work.push(Step::Tail(value));
                }
            }
            Step::End(saved) => {
                locals.truncate(saved);
                depth -= 1;
            }
            Step::Block(block, pattern) => {
                if block.stmts.len().saturating_add(work.len()) >= *remaining {
                    return None;
                }
                work.push(Step::End(locals.len()));
                depth += 1;
                if let Some(pattern) = pattern {
                    locals.push(Local {
                        pattern,
                        depth,
                        mapper_input: None,
                    });
                }
                if let Some(value) = block.expr.as_deref() {
                    work.push(Step::Expr(value));
                }
                work.extend(block.stmts.iter().rev().map(Step::Statement));
            }
            Step::Arm(value, pattern, mapper_input) => {
                work.push(Step::End(locals.len()));
                depth += 1;
                locals.push(Local { pattern, depth, mapper_input });
                work.push(Step::Expr(value));
            }
            Step::Statement(statement) => match &statement.kind {
                StmtKind::Let { pattern, value, .. } => {
                    if let Some(ExprKind::Closure {async_: false, move_: true, params, body, contexts, ..}) =
                        value.as_ref().map(|value| &unparen(value).kind)
                        && contexts.is_empty() {
                        work.push(Step::Closure(params, body));
                    }
                    let origin = value.as_ref().and_then(|value| {
                        input_depth(value, callback, argument, &locals, &mut calls)
                    });
                    locals.push(Local {
                        pattern,
                        depth,
                        mapper_input: binding(pattern).and(origin),
                    });
                }
                StmtKind::Expr { expr, .. } => work.push(Step::Expr(expr)),
                _ => return None,
            },
            Step::Expr(value) => match &unparen(value).kind {
                ExprKind::Block(block) => work.push(Step::Block(block, None)),
                ExprKind::Return(Some(value)) => {
                    required |= returns_scoped_payload(value, &locals, remaining)?;
                }
                ExprKind::Match { expr, arms } => {
                    let mapper_input = input_depth(expr, callback, argument, &locals, &mut calls);
                    if arms.len().saturating_add(work.len()) >= *remaining {
                        return None;
                    }
                    for arm in arms.iter().rev() {
                        work.push(Step::Arm(&arm.body, &arm.pattern, mapper_input));
                    }
                }
                ExprKind::While {
                    condition, body, ..
                } => {
                    if let ExprKind::Is {
                        pattern,
                        negated: false,
                        ..
                    } = &unparen(condition).kind
                    {
                        work.push(Step::Block(body, Some(pattern)));
                    }
                }
                ExprKind::For { pattern, body, .. } => work.push(Step::Block(body, Some(pattern))),
                ExprKind::If {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    if condition
                        .conditions
                        .iter()
                        .any(|entry| matches!(entry, ConditionKind::Let { .. }))
                    {
                        continue;
                    }
                    if let Some(value) = else_branch.as_deref() {
                        work.push(Step::Expr(value));
                    }
                    work.push(Step::Block(then_branch, None));
                }
                ExprKind::Binary {
                    op: BinOp::Assign,
                    left,
                    right,
                } => {
                    let Some(destination) = name(left).and_then(|n| local(&locals, n)) else {
                        continue;
                    };
                    if !matches!(
                        &destination.pattern.kind,
                        PatternKind::Ident {
                            mutable: true,
                            by_ref: false,
                            subpattern: None,
                            ..
                        }
                    ) {
                        continue;
                    }
                    if let Some(source) =
                        input_depth(right, callback, argument, &locals, &mut calls)
                    {
                        required |= source > destination.depth;
                    }
                }
                // Disposing a key in its own scope does not retain it. Keep
                // checking nested calls and any shadowing local conservatively.
                ExprKind::Call { func, args, .. }
                    if builtin_drop
                        && args.len() == 1
                        && name(&args[0]).is_some()
                        && name(func).is_some_and(|n| n.as_str() == "drop" && local(&locals, n).is_none()) => {}
                ExprKind::Call { .. } | ExprKind::MethodCall { .. } => {
                    required |= returns_scoped_payload(value, &locals, remaining)?;
                }
                _ => {}
            },
        }
        if closures != 0 { captured.extend(calls.as_slice()[first..].iter().map(|value| value.span)); }
        if work.len() > *remaining {
            return None;
        }
    }
    if !required {
        calls.clear();
        captured.clear();
    }
    Some(calls)
}
