//! Verified origin tracking for shared-receiver collection mapper methods
//! and payload-only free-function callbacks (T4579).
//!
//! A shared-receiver method such as
//!   `fn map_states<R, F: fn(&A) -> R>(&self, f: F) -> List<R>`
//! that collects `[f(&handles[i].state) for i in 0..handles.len()]` or builds a
//! fresh `List` with `out.push(f(&handles[i].state))` never injects `&self` into
//! its result outside the calls to `f`. At the call site, inspecting the actual
//! selected callback (closure, source function, or archived `source_signature`)
//! determines whether the returned collection carries `&self` or only loans
//! already stored in `self`'s payload (plus the callback's own captures).

use super::{MAX_RETURNED_VALUE_STEPS, ResultInputs, TypeChecker, unparen};
use crate::ty::{RecordReceiver, Type};
use verum_ast::expr::{ArrayExpr, ComprehensionClauseKind, ConditionKind};
use verum_ast::source_signature::{
    SharedReceiverMapper, can_publish_payload_only_inputs, can_publish_shared_receiver_mappers,
    checked_shared_receiver_mappers,
};
use verum_ast::{
    Expr, ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, ItemKind, Pattern, PatternKind,
    Span, Stmt, StmtKind, UnOp,
};
use verum_common::{List, Map, Set, Shared, Text};

#[derive(Clone, Copy, PartialEq, Eq)]
enum LocalRole {
    /// Loan-free scalar local (e.g. loop index, length).
    Scalar,
    /// Shared reference derived solely from `&self` (e.g. `handles = self.actors.as_slice()`).
    SelfView,
    /// Result produced exclusively by verified callback calls.
    CallbackResult,
    /// The unique fresh mutable `List` accumulator being populated with `List.push`.
    FreshList,
}

#[derive(Clone)]
struct CallbackParam {
    ordinal: u16,
    params: List<Type>,
}

fn plain_ident(pattern: &Pattern) -> Option<(&Text, bool)> {
    match &pattern.kind {
        PatternKind::Ident {
            name,
            mutable,
            by_ref: false,
            subpattern: None,
        } => Some((&name.name, *mutable)),
        _ => None,
    }
}

fn expr_ident(value: &Expr) -> Option<&Text> {
    let ExprKind::Path(path) = &unparen(value).kind else {
        return None;
    };
    Some(&path.as_ident()?.name)
}

fn is_self_path(value: &Expr) -> bool {
    matches!(
        &unparen(value).kind,
        ExprKind::Path(path) if matches!(path.segments.as_slice(), [verum_ast::PathSegment::SelfValue])
    )
}

fn collect_pattern_names(pattern: &Pattern, out: &mut List<Text>, budget: &mut usize) -> bool {
    let mut work = List::from_single(pattern);
    while let Some(part) = work.pop() {
        let Some(next) = budget.checked_sub(1) else {
            return false;
        };
        *budget = next;
        match &part.kind {
            PatternKind::Wildcard => {}
            PatternKind::Ident {
                name,
                by_ref: false,
                subpattern: None,
                ..
            } => out.push(name.name.clone()),
            PatternKind::Tuple(parts) if parts.len() <= *budget => {
                work.extend(parts.iter());
            }
            _ => return false,
        }
        if work.len() > *budget {
            return false;
        }
    }
    true
}

impl TypeChecker {
    /// Prove which shared reference parameters of a free function never leak
    /// their own address into the returned value (only stored payloads or
    /// immutable statics may escape).
    pub(in crate::infer) fn prove_payload_only_inputs(
        &mut self,
        declaration: &FunctionDecl,
        checked: &Type,
    ) -> Option<List<u16>> {
        if !can_publish_payload_only_inputs(declaration) || declaration.body.is_none() {
            return None;
        }
        let Type::Function {
            params,
            return_type,
            contexts,
            ..
        } = self.unifier.apply(checked)
        else {
            return None;
        };
        if contexts.as_ref().is_some_and(|c| !c.is_empty())
            || !self.carries_stored_loan(&return_type)
            || self.may_store_writable_reference(&return_type)
            || !params
                .iter()
                .any(|ty| matches!(ty, Type::Reference { mutable: false, .. }))
        {
            return None;
        }
        let owner = self.current_module_path.clone();
        let body = match super::static_callback::declared_callback_result(self, &owner, declaration)
        {
            Some(super::static_callback::DeclaredCallbackResult::Body(body)) => body,
            Some(super::static_callback::DeclaredCallbackResult::Static) => {
                let proven: List<u16> = params
                    .iter()
                    .enumerate()
                    .filter_map(|(idx, ty)| {
                        matches!(ty, Type::Reference { mutable: false, .. })
                            .then(|| u16::try_from(idx).ok())
                            .flatten()
                    })
                    .collect();
                return (!proven.is_empty()).then_some(proven);
            }
            None => return None,
        };
        if !body.writes.is_empty() {
            return None;
        }
        let facts = self.returned_body_types(
            &body,
            &params,
            None,
            Some(&return_type),
            declaration.span,
        )?;
        let mut proven = List::new();
        let mut remaining = MAX_RETURNED_VALUE_STEPS;
        for (index, parameter) in params.iter().enumerate() {
            if !matches!(parameter, Type::Reference { mutable: false, .. }) {
                continue;
            }
            remaining = remaining.checked_sub(body.nodes.len())?;
            if self.result_uses_payloads(&body, &facts, ResultInputs::ExcludingArgument(index))
                && let Ok(index) = u16::try_from(index)
            {
                proven.push(index);
            }
        }
        (!proven.is_empty()).then_some(proven)
    }

    /// Prove that a checked `&self` method produces its loan-carrying output
    /// exclusively by collecting results of invoking callback parameter(s) on
    /// shared interior borrows of `&self`, without directly lending `&self`
    /// outside those callbacks.
    pub(in crate::infer) fn prove_shared_receiver_mappers(
        &mut self,
        declaration: &FunctionDecl,
        checked: &Type,
    ) -> Option<List<SharedReceiverMapper>> {
        if !can_publish_shared_receiver_mappers(declaration) {
            return None;
        }
        let body = declaration.body.as_ref()?;
        let Type::Function {
            params,
            return_type,
            contexts,
            ..
        } = self.unifier.apply(checked)
        else {
            return None;
        };
        if contexts.as_ref().is_some_and(|c| !c.is_empty())
            || !self.carries_stored_loan(&return_type)
        {
            return None;
        }
        let ordinary: List<_> = declaration
            .params
            .iter()
            .filter_map(|param| match &param.kind {
                FunctionParamKind::Regular {
                    pattern,
                    default_value: None,
                    ..
                } => Some(pattern),
                _ => None,
            })
            .collect();
        let ordinary_params: &[Type] = if params.len() == ordinary.len() + 1 {
            &params.as_slice()[1..]
        } else if params.len() == ordinary.len() {
            params.as_slice()
        } else {
            return None;
        };
        let mut callbacks: Map<Text, CallbackParam> = Map::new();
        let mut locals: Map<Text, LocalRole> = Map::new();
        for (idx, (pattern, raw_ty)) in ordinary.iter().zip(ordinary_params.iter()).enumerate() {
            let (name, mutable) = plain_ident(pattern)?;
            let ty = self.unifier.apply(raw_ty);
            let fn_sig = match &ty {
                Type::Function { .. } => Some(ty.clone()),
                Type::Var(var) => self.unifier.rigid_fn_bound(*var),
                _ => None,
            };
            if let Some(Type::Function {
                params: cb_params,
                contexts: cb_ctx,
                ..
            }) = fn_sig
            {
                if mutable || cb_ctx.as_ref().is_some_and(|c| !c.is_empty()) {
                    return None;
                }
                let applied_params: List<Type> =
                    cb_params.iter().map(|p| self.unifier.apply(p)).collect();
                callbacks.insert(
                    name.clone(),
                    CallbackParam {
                        ordinal: u16::try_from(idx).ok()?,
                        params: applied_params,
                    },
                );
            } else if !self.carries_stored_loan(&ty) && self.forwarding_scalar(&ty) {
                locals.insert(name.clone(), LocalRole::Scalar);
            } else {
                // Any other borrow-carrying parameter could contribute loans
                // independent of the receiver/callback contract.
                return None;
            }
        }
        if callbacks.is_empty() {
            return None;
        }
        let mut mappers = Set::new();
        let mut budget = MAX_RETURNED_VALUE_STEPS;
        match body {
            FunctionBody::Expr(expr) => {
                if !self.verify_mapper_output_expr(
                    expr,
                    &return_type,
                    &callbacks,
                    &locals,
                    None,
                    &mut mappers,
                    &mut budget,
                ) {
                    return None;
                }
            }
            FunctionBody::Block(block) => {
                if !self.verify_mapper_body_block(
                    block,
                    &return_type,
                    &callbacks,
                    &mut locals,
                    &mut mappers,
                    &mut budget,
                ) {
                    return None;
                }
            }
        }
        if mappers.is_empty() {
            return None;
        }
        let mut list: List<SharedReceiverMapper> = mappers.into_iter().collect();
        list.sort_unstable();
        Some(list)
    }

    fn verify_mapper_body_block(
        &mut self,
        block: &verum_ast::Block,
        return_type: &Type,
        callbacks: &Map<Text, CallbackParam>,
        locals: &mut Map<Text, LocalRole>,
        mappers: &mut Set<SharedReceiverMapper>,
        budget: &mut usize,
    ) -> bool {
        let Some(next) = budget.checked_sub(block.stmts.len().saturating_add(1)) else {
            return false;
        };
        *budget = next;
        let mut accumulator: Option<Text> = None;
        let (stmts, tail) = match block.expr.as_deref() {
            Some(tail) => (block.stmts.as_slice(), Some(tail)),
            None => match block.stmts.last() {
                Some(last) if last.attributes.is_empty() => match &last.kind {
                    StmtKind::Expr { expr, .. } => match &unparen(expr).kind {
                        ExprKind::Return(Some(val)) => {
                            (&block.stmts.as_slice()[..block.stmts.len() - 1], Some(val.as_ref()))
                        }
                        _ => return false,
                    },
                    _ => return false,
                },
                _ => return false,
            },
        };
        let Some(tail) = tail else {
            return false;
        };
        for stmt in stmts {
            if !stmt.attributes.is_empty() {
                return false;
            }
            if !self.verify_mapper_stmt(
                stmt,
                return_type,
                callbacks,
                locals,
                &mut accumulator,
                mappers,
                budget,
            ) {
                return false;
            }
        }
        self.verify_mapper_output_expr(
            tail,
            return_type,
            callbacks,
            locals,
            accumulator.as_ref(),
            mappers,
            budget,
        )
    }

    fn verify_mapper_stmt(
        &mut self,
        stmt: &Stmt,
        return_type: &Type,
        callbacks: &Map<Text, CallbackParam>,
        locals: &mut Map<Text, LocalRole>,
        accumulator: &mut Option<Text>,
        mappers: &mut Set<SharedReceiverMapper>,
        budget: &mut usize,
    ) -> bool {
        let Some(next) = budget.checked_sub(1) else {
            return false;
        };
        *budget = next;
        match &stmt.kind {
            StmtKind::Let {
                pattern,
                value: Some(value),
                ..
            } => {
                let Some((name, mutable)) = plain_ident(pattern) else {
                    return false;
                };
                if name.as_str() == "self"
                    || callbacks.contains_key(name)
                    || accumulator.as_ref() == Some(name)
                {
                    return false;
                }
                if mutable
                    && accumulator.is_none()
                    && self.is_fresh_empty_list_for_return(value, return_type, locals, budget)
                {
                    locals.insert(name.clone(), LocalRole::FreshList);
                    *accumulator = Some(name.clone());
                    return true;
                }
                if !mutable && self.is_self_derived_shared_view(value, locals, budget) {
                    locals.insert(name.clone(), LocalRole::SelfView);
                    return true;
                }
                if !mutable
                    && self.verify_callback_result_expr(value, callbacks, locals, mappers, budget)
                {
                    locals.insert(name.clone(), LocalRole::CallbackResult);
                    return true;
                }
                if self.is_loan_free_expr(value, locals, budget) {
                    locals.insert(name.clone(), LocalRole::Scalar);
                    return true;
                }
                false
            }
            StmtKind::Expr { expr, .. } => self.verify_mapper_effect_expr(
                expr,
                callbacks,
                locals,
                accumulator.as_ref(),
                mappers,
                budget,
            ),
            _ => false,
        }
    }

    fn verify_mapper_effect_expr(
        &mut self,
        expr: &Expr,
        callbacks: &Map<Text, CallbackParam>,
        locals: &Map<Text, LocalRole>,
        accumulator: Option<&Text>,
        mappers: &mut Set<SharedReceiverMapper>,
        budget: &mut usize,
    ) -> bool {
        let Some(next) = budget.checked_sub(1) else {
            return false;
        };
        *budget = next;
        let expr = unparen(expr);
        match &expr.kind {
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } if accumulator.is_some()
                && expr_ident(receiver) == accumulator
                && args.len() == 1 =>
            {
                self.is_verified_list_push(expr.span, receiver, method, &args[0])
                    && self.verify_callback_result_expr(
                        &args[0],
                        callbacks,
                        locals,
                        mappers,
                        budget,
                    )
            }
            ExprKind::For {
                label: None,
                pattern,
                iter,
                body,
                invariants,
                decreases,
            } if invariants.is_empty() && decreases.is_empty() => {
                let mut inner_locals = locals.clone();
                if !self.bind_mapper_loop_pattern(
                    pattern,
                    iter,
                    callbacks,
                    accumulator,
                    &mut inner_locals,
                    budget,
                ) {
                    return false;
                }
                self.verify_mapper_loop_block(
                    body,
                    callbacks,
                    &mut inner_locals,
                    accumulator,
                    mappers,
                    budget,
                )
            }
            ExprKind::While {
                label: None,
                condition,
                body,
                invariants,
                decreases,
            } if invariants.is_empty() && decreases.is_empty() => {
                if !self.is_loan_free_expr(condition, locals, budget) {
                    return false;
                }
                let mut inner_locals = locals.clone();
                self.verify_mapper_loop_block(
                    body,
                    callbacks,
                    &mut inner_locals,
                    accumulator,
                    mappers,
                    budget,
                )
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                for cond in &condition.conditions {
                    let ConditionKind::Expr(test) = cond else {
                        return false;
                    };
                    if !self.is_loan_free_expr(test, locals, budget) {
                        return false;
                    }
                }
                let mut then_locals = locals.clone();
                if !self.verify_mapper_loop_block(
                    then_branch,
                    callbacks,
                    &mut then_locals,
                    accumulator,
                    mappers,
                    budget,
                ) {
                    return false;
                }
                if let Some(other) = else_branch {
                    self.verify_mapper_effect_expr(
                        other,
                        callbacks,
                        locals,
                        accumulator,
                        mappers,
                        budget,
                    )
                } else {
                    true
                }
            }
            ExprKind::Block(block) => {
                let mut inner_locals = locals.clone();
                self.verify_mapper_loop_block(
                    block,
                    callbacks,
                    &mut inner_locals,
                    accumulator,
                    mappers,
                    budget,
                )
            }
            ExprKind::Binary { op, left, right } if op.is_assignment() => {
                // Allow pure scalar counter updates like `i += 1`.
                let Some(target) = expr_ident(left) else {
                    return false;
                };
                locals.get(target) == Some(&LocalRole::Scalar)
                    && self.is_loan_free_expr(right, locals, budget)
            }
            _ => self.is_loan_free_expr(expr, locals, budget),
        }
    }

    fn verify_mapper_loop_block(
        &mut self,
        block: &verum_ast::Block,
        callbacks: &Map<Text, CallbackParam>,
        locals: &mut Map<Text, LocalRole>,
        accumulator: Option<&Text>,
        mappers: &mut Set<SharedReceiverMapper>,
        budget: &mut usize,
    ) -> bool {
        let Some(next) = budget.checked_sub(block.stmts.len().saturating_add(1)) else {
            return false;
        };
        *budget = next;
        let mut no_nested_acc: Option<Text> = None;
        for stmt in &block.stmts {
            if !stmt.attributes.is_empty() {
                return false;
            }
            match &stmt.kind {
                StmtKind::Let {
                    pattern,
                    value: Some(value),
                    ..
                } => {
                    let Some((name, mutable)) = plain_ident(pattern) else {
                        return false;
                    };
                    if name.as_str() == "self"
                        || callbacks.contains_key(name)
                        || accumulator == Some(name)
                    {
                        return false;
                    }
                    if !mutable && self.is_self_derived_shared_view(value, locals, budget) {
                        locals.insert(name.clone(), LocalRole::SelfView);
                    } else if !mutable
                        && self.verify_callback_result_expr(
                            value, callbacks, locals, mappers, budget,
                        )
                    {
                        locals.insert(name.clone(), LocalRole::CallbackResult);
                    } else if self.is_loan_free_expr(value, locals, budget) {
                        locals.insert(name.clone(), LocalRole::Scalar);
                    } else {
                        return false;
                    }
                }
                StmtKind::Expr { expr, .. } => {
                    if !self.verify_mapper_effect_expr(
                        expr,
                        callbacks,
                        locals,
                        accumulator,
                        mappers,
                        budget,
                    ) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        let _ = &mut no_nested_acc;
        if let Some(tail) = block.expr.as_deref() {
            self.verify_mapper_effect_expr(tail, callbacks, locals, accumulator, mappers, budget)
        } else {
            true
        }
    }

    fn bind_mapper_loop_pattern(
        &mut self,
        pattern: &Pattern,
        iter: &Expr,
        callbacks: &Map<Text, CallbackParam>,
        accumulator: Option<&Text>,
        locals: &mut Map<Text, LocalRole>,
        budget: &mut usize,
    ) -> bool {
        let mut names = List::new();
        if !collect_pattern_names(pattern, &mut names, budget) {
            return false;
        }
        if names.iter().any(|name| {
            name.as_str() == "self"
                || callbacks.contains_key(name)
                || accumulator == Some(name)
        }) {
            return false;
        }
        if self.is_loan_free_expr(iter, locals, budget) {
            for name in names {
                locals.insert(name, LocalRole::Scalar);
            }
            return true;
        }
        if self.is_self_derived_shared_view(iter, locals, budget) {
            // Iterating a `&[T]` or `&List<T>` view of `&self` yields `&T`
            // shared views of `&self` (only when `T` is not itself a reference,
            // i.e., `for handle in handles`).
            let Some(iter_ty) = self.type_registry.lookup_expr(iter.span).cloned() else {
                return false;
            };
            let head = self.unifier.apply(&iter_ty);
            let Some((inner, false, _)) = head.reference_parts() else {
                return false;
            };
            let element = inner
                .sequence_domain()
                .map(|(e, _)| e.clone())
                .or_else(|| self.declared_list_element(inner));
            let Some(element) = element else {
                return false;
            };
            if self.reference_mode(&element, iter.span).ok().flatten().is_some() {
                return false;
            }
            for name in names {
                locals.insert(name, LocalRole::SelfView);
            }
            return true;
        }
        false
    }

    fn verify_mapper_output_expr(
        &mut self,
        expr: &Expr,
        return_type: &Type,
        callbacks: &Map<Text, CallbackParam>,
        locals: &Map<Text, LocalRole>,
        accumulator: Option<&Text>,
        mappers: &mut Set<SharedReceiverMapper>,
        budget: &mut usize,
    ) -> bool {
        let Some(next) = budget.checked_sub(1) else {
            return false;
        };
        *budget = next;
        let expr = unparen(expr);
        // Shape A: Returning the verified fresh `List` accumulator populated by `out.push(f(...))`.
        if let Some(acc) = accumulator
            && expr_ident(expr) == Some(acc)
            && locals.get(acc) == Some(&LocalRole::FreshList)
        {
            return true;
        }
        // Shape B: Eager list comprehension `[f(&handles[i].state) for i in 0..handles.len()]`.
        if let ExprKind::Comprehension {
            expr: elem,
            clauses,
        } = &expr.kind
        {
            if self.declared_list_element(return_type).is_none() {
                return false;
            }
            let mut comp_locals = locals.clone();
            for clause in clauses {
                let Some(next) = budget.checked_sub(1) else {
                    return false;
                };
                *budget = next;
                match &clause.kind {
                    ComprehensionClauseKind::For { pattern, iter } => {
                        if !self.bind_mapper_loop_pattern(
                            pattern,
                            iter,
                            callbacks,
                            accumulator,
                            &mut comp_locals,
                            budget,
                        ) {
                            return false;
                        }
                    }
                    ComprehensionClauseKind::If(cond) => {
                        if !self.is_loan_free_expr(cond, &comp_locals, budget) {
                            return false;
                        }
                    }
                    ComprehensionClauseKind::Let { pattern, value, .. } => {
                        let Some((name, false)) = plain_ident(pattern) else {
                            return false;
                        };
                        if name.as_str() == "self"
                            || callbacks.contains_key(name)
                            || accumulator == Some(name)
                        {
                            return false;
                        }
                        if self.is_self_derived_shared_view(value, &comp_locals, budget) {
                            comp_locals.insert(name.clone(), LocalRole::SelfView);
                        } else if self.verify_callback_result_expr(
                            value,
                            callbacks,
                            &comp_locals,
                            mappers,
                            budget,
                        ) {
                            comp_locals.insert(name.clone(), LocalRole::CallbackResult);
                        } else if self.is_loan_free_expr(value, &comp_locals, budget) {
                            comp_locals.insert(name.clone(), LocalRole::Scalar);
                        } else {
                            return false;
                        }
                    }
                }
            }
            return self.verify_callback_result_expr(
                elem,
                callbacks,
                &comp_locals,
                mappers,
                budget,
            );
        }
        // Shape C: Direct callback result expression (or aggregate of callback results).
        self.verify_callback_result_expr(expr, callbacks, locals, mappers, budget)
    }

    fn verify_callback_result_expr(
        &mut self,
        expr: &Expr,
        callbacks: &Map<Text, CallbackParam>,
        locals: &Map<Text, LocalRole>,
        mappers: &mut Set<SharedReceiverMapper>,
        budget: &mut usize,
    ) -> bool {
        let mut work = List::from_single(expr);
        while let Some(current) = work.pop() {
            let Some(next) = budget.checked_sub(1) else {
                return false;
            };
            *budget = next;
            let current = unparen(current);
            if let Some(ty) = self.type_registry.lookup_expr(current.span).cloned()
                && !self.carries_stored_loan(&self.unifier.apply(&ty))
                && self.is_loan_free_expr(current, locals, budget)
            {
                continue;
            }
            match &current.kind {
                ExprKind::Path(_) => {
                    let Some(name) = expr_ident(current) else {
                        return false;
                    };
                    if locals.get(name) != Some(&LocalRole::CallbackResult) {
                        return false;
                    }
                }
                ExprKind::Call { func, args, .. } => {
                    let Some(cb_name) = expr_ident(func) else {
                        return false;
                    };
                    let Some(cb) = callbacks.get(cb_name) else {
                        return false;
                    };
                    if args.len() != cb.params.len() {
                        return false;
                    }
                    for (arg_idx, (arg, param_ty)) in args.iter().zip(cb.params.iter()).enumerate()
                    {
                        if !self.carries_stored_loan(param_ty)
                            && self.is_loan_free_expr(arg, locals, budget)
                        {
                            continue;
                        }
                        if matches!(param_ty, Type::Reference { mutable: false, .. })
                            && self.is_self_derived_shared_view(arg, locals, budget)
                        {
                            let Ok(argument) = u16::try_from(arg_idx) else {
                                return false;
                            };
                            mappers.insert(SharedReceiverMapper {
                                callback: cb.ordinal,
                                argument,
                            });
                            continue;
                        }
                        return false;
                    }
                }
                ExprKind::Tuple(items) if items.len() <= *budget => {
                    work.extend(items.iter());
                }
                ExprKind::Record {
                    fields, base: None, ..
                } if fields.len() <= *budget => {
                    for field in fields {
                        if let Some(val) = &field.value {
                            work.push(val);
                        } else if locals.get(&field.name.name) != Some(&LocalRole::CallbackResult)
                            && locals.get(&field.name.name) != Some(&LocalRole::Scalar)
                        {
                            return false;
                        }
                    }
                }
                ExprKind::If {
                    condition,
                    then_branch,
                    else_branch: Some(other),
                } if then_branch.stmts.is_empty() => {
                    for cond in &condition.conditions {
                        let ConditionKind::Expr(test) = cond else {
                            return false;
                        };
                        if !self.is_loan_free_expr(test, locals, budget) {
                            return false;
                        }
                    }
                    let Some(then_tail) = then_branch.expr.as_deref() else {
                        return false;
                    };
                    work.push(then_tail);
                    work.push(other);
                }
                ExprKind::Block(block) if block.stmts.is_empty() => {
                    let Some(tail) = block.expr.as_deref() else {
                        return false;
                    };
                    work.push(tail);
                }
                _ => return false,
            }
            if work.len() > *budget {
                return false;
            }
        }
        true
    }

    /// Check whether `expr` produces a shared reference derived solely from
    /// `&self` and its owned inline/indexed storage (never a local variable or
    /// unrelated owner).
    fn is_self_derived_shared_view(
        &mut self,
        expr: &Expr,
        locals: &Map<Text, LocalRole>,
        budget: &mut usize,
    ) -> bool {
        let Some(next) = budget.checked_sub(1) else {
            return false;
        };
        *budget = next;
        let expr = unparen(expr);
        if self.deref_adjustments.contains_key(&expr.span) {
            return false;
        }
        let Some(expr_ty) = self.type_registry.lookup_expr(expr.span).cloned() else {
            return false;
        };
        let applied = self.unifier.apply(&expr_ty);
        if !matches!(
            applied,
            Type::Reference { mutable: false, .. } | Type::CheckedReference { mutable: false, .. }
        ) {
            return false;
        }
        match &expr.kind {
            ExprKind::Path(_) => {
                is_self_path(expr)
                    || expr_ident(expr)
                        .is_some_and(|name| locals.get(name) == Some(&LocalRole::SelfView))
            }
            ExprKind::Unary {
                op: UnOp::Ref | UnOp::RefChecked,
                expr: place,
            } => self.is_self_derived_place(place, locals, budget),
            ExprKind::Index {
                expr: base,
                index,
            } if matches!(unparen(index).kind, ExprKind::Range { .. }) => {
                self.is_self_derived_place(base, locals, budget)
                    && self.is_loan_free_range(index, locals, budget)
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                ..
            } if args.is_empty() && !self.deref_adjustments.contains_key(&receiver.span) => {
                if !self.is_self_derived_place(receiver, locals, budget) {
                    return false;
                }
                let Some(Type::Function {
                    params,
                    return_type,
                    contexts,
                    ..
                }) = self.type_registry.lookup_call_target(expr.span).cloned()
                else {
                    return false;
                };
                if !params.is_empty() || contexts.as_ref().is_some_and(|c| !c.is_empty()) {
                    return false;
                }
                // Verify the method is a pure slice view of the receiver sequence
                // (`List.as_slice` / `Array.as_slice`, or a source method returning
                // `&self[..]` / `&self.field`).
                let ret = self.unifier.apply(&return_type);
                let slice_elem = match &ret {
                    Type::Reference {
                        mutable: false,
                        inner,
                    }
                    | Type::CheckedReference {
                        mutable: false,
                        inner,
                    } => inner.sequence_domain().map(|(e, _)| e.clone()),
                    _ => None,
                };
                if let Some(body) = self.type_registry.returned_value(expr.span) {
                    if body.writes.is_empty()
                        && matches!(
                            body.nodes.get(body.result),
                            Some(
                                crate::context::ReturnedValueNode::BorrowedIndex {
                                    mutable: false,
                                    ..
                                } | crate::context::ReturnedValueNode::BorrowedField {
                                    mutable: false,
                                    ..
                                }
                            )
                        )
                    {
                        return true;
                    }
                }
                // Archived / precompiled `List.as_slice` or built-in slice view.
                let Some(slice_elem) = slice_elem else {
                    return false;
                };
                let recv_ty = self
                    .type_registry
                    .declared_receiver(expr.span)
                    .cloned()
                    .or_else(|| self.type_registry.lookup_expr(receiver.span).cloned())
                    .map(|ty| self.unifier.apply(&ty));
                let Some(recv_ty) = recv_ty else {
                    return false;
                };
                let container = recv_ty
                    .reference_parts()
                    .map_or(&recv_ty, |(inner, _, _)| inner);
                let recv_elem = self
                    .declared_list_element(container)
                    .or_else(|| container.sequence_domain().map(|(e, _)| e.clone()));
                let Some(recv_elem) = recv_elem else {
                    return false;
                };
                if !self.types_equivalent(&recv_elem, &slice_elem) {
                    return false;
                }
                if method.as_str() == "as_slice" {
                    if let Some((owner, _)) = self.conversion_nominal_head(container) {
                        if self.declared_runtime_storage_carrier(&owner)
                            == Some(verum_common::well_known_types::WellKnownType::List)
                        {
                            return true;
                        }
                    } else if container.sequence_domain().is_some() {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    /// Check whether `place` is an owned inline/indexed place rooted in `&self`
    /// or a `SelfView` local without crossing an unrelated stored reference.
    fn is_self_derived_place(
        &mut self,
        place: &Expr,
        locals: &Map<Text, LocalRole>,
        budget: &mut usize,
    ) -> bool {
        let mut cursor = unparen(place);
        loop {
            let Some(next) = budget.checked_sub(1) else {
                return false;
            };
            *budget = next;
            if self.deref_adjustments.contains_key(&cursor.span) {
                return false;
            }
            match &cursor.kind {
                ExprKind::Path(_) => {
                    return is_self_path(cursor)
                        || expr_ident(cursor)
                            .is_some_and(|name| locals.get(name) == Some(&LocalRole::SelfView));
                }
                ExprKind::Field { expr: base, .. } | ExprKind::TupleIndex { expr: base, .. } => {
                    // Reject crossing an intermediate stored reference field
                    // (except the root `self` or `SelfView` itself).
                    let base_unp = unparen(base);
                    if !is_self_path(base_unp)
                        && !expr_ident(base_unp)
                            .is_some_and(|name| locals.get(name) == Some(&LocalRole::SelfView))
                    {
                        let Some(base_ty) = self.type_registry.lookup_expr(base.span).cloned()
                        else {
                            return false;
                        };
                        if self
                            .reference_mode(&self.unifier.apply(&base_ty), base.span)
                            .ok()
                            .flatten()
                            .is_some()
                        {
                            return false;
                        }
                    }
                    cursor = base_unp;
                }
                ExprKind::Index {
                    expr: base,
                    index,
                } if !matches!(unparen(index).kind, ExprKind::Range { .. }) => {
                    if !self.is_loan_free_expr(index, locals, budget) {
                        return false;
                    }
                    let Some(base_ty) = self.type_registry.lookup_expr(base.span).cloned() else {
                        return false;
                    };
                    let head = self.unifier.apply(&base_ty);
                    let container = head.reference_parts().map_or(&head, |(inner, _, _)| inner);
                    let Some(element) = self
                        .declared_list_element(container)
                        .or_else(|| container.sequence_domain().map(|(e, _)| e.clone()))
                    else {
                        return false;
                    };
                    // Element itself must be owned inline storage, not a stored reference.
                    if self
                        .reference_mode(&element, cursor.span)
                        .ok()
                        .flatten()
                        .is_some()
                    {
                        return false;
                    }
                    cursor = unparen(base);
                }
                ExprKind::Unary {
                    op: UnOp::Deref,
                    expr: inner,
                } => {
                    let inner = unparen(inner);
                    if is_self_path(inner)
                        || expr_ident(inner)
                            .is_some_and(|name| locals.get(name) == Some(&LocalRole::SelfView))
                    {
                        return true;
                    }
                    return false;
                }
                _ => return false,
            }
        }
    }

    fn is_loan_free_range(
        &mut self,
        range: &Expr,
        locals: &Map<Text, LocalRole>,
        budget: &mut usize,
    ) -> bool {
        let ExprKind::Range { start, end, .. } = &unparen(range).kind else {
            return false;
        };
        start
            .as_deref()
            .is_none_or(|s| self.is_loan_free_expr(s, locals, budget))
            && end
                .as_deref()
                .is_none_or(|e| self.is_loan_free_expr(e, locals, budget))
    }

    /// Check that `expr` evaluates to a loan-free scalar/range without invoking
    /// unknown loan-carrying operations or mutating the accumulator.
    fn is_loan_free_expr(
        &mut self,
        expr: &Expr,
        locals: &Map<Text, LocalRole>,
        budget: &mut usize,
    ) -> bool {
        let mut work = List::from_single(expr);
        while let Some(current) = work.pop() {
            let Some(next) = budget.checked_sub(1) else {
                return false;
            };
            *budget = next;
            let current = unparen(current);
            match &current.kind {
                ExprKind::Literal(_) => {}
                ExprKind::Path(_) => {
                    let Some(name) = expr_ident(current) else {
                        return false;
                    };
                    if locals.get(name) != Some(&LocalRole::Scalar) {
                        return false;
                    }
                }
                ExprKind::Range { start, end, .. } => {
                    if let Some(s) = start {
                        work.push(s);
                    }
                    if let Some(e) = end {
                        work.push(e);
                    }
                }
                ExprKind::Cast { expr: inner, .. }
                | ExprKind::Unary {
                    op: UnOp::Neg | UnOp::Not | UnOp::BitNot,
                    expr: inner,
                } => {
                    work.push(inner);
                }
                ExprKind::Binary { op, left, right } if !op.is_assignment() => {
                    work.push(left);
                    work.push(right);
                }
                ExprKind::Field { expr: base, .. } | ExprKind::TupleIndex { expr: base, .. } => {
                    let Some(ty) = self.type_registry.lookup_expr(current.span).cloned() else {
                        return false;
                    };
                    if self.carries_stored_loan(&self.unifier.apply(&ty)) {
                        return false;
                    }
                    if !self.is_self_derived_place(base, locals, budget) {
                        work.push(base);
                    }
                }
                ExprKind::MethodCall {
                    receiver, args, ..
                } => {
                    // Pure scalar query on self / SelfView / scalar (e.g. `handles.len()`, `self.handles.len()`).
                    let Some(ty) = self.type_registry.lookup_expr(current.span).cloned() else {
                        return false;
                    };
                    let ret = self.unifier.apply(&ty);
                    if self.carries_stored_loan(&ret) {
                        return false;
                    }
                    if let Some(Type::Function { contexts, .. }) =
                        self.type_registry.lookup_call_target(current.span)
                        && contexts.as_ref().is_some_and(|c| !c.is_empty())
                    {
                        return false;
                    }
                    // Must not be a `&mut self` call.
                    if matches!(
                        self.type_registry.declared_receiver(current.span),
                        Some(Type::Reference { mutable: true, .. })
                    ) {
                        return false;
                    }
                    if !self.is_self_derived_place(receiver, locals, budget) {
                        work.push(receiver);
                    }
                    if args.len() > *budget {
                        return false;
                    }
                    work.extend(args.iter());
                }
                _ => return false,
            }
            if work.len() > *budget {
                return false;
            }
        }
        true
    }

    fn is_fresh_empty_list_for_return(
        &mut self,
        value: &Expr,
        return_type: &Type,
        locals: &Map<Text, LocalRole>,
        budget: &mut usize,
    ) -> bool {
        let Some(ret_elem) = self.declared_list_element(return_type) else {
            return false;
        };
        let value = unparen(value);
        let Some(val_ty) = self.type_registry.lookup_expr(value.span).cloned() else {
            return false;
        };
        let Some(val_elem) = self.declared_list_element(&self.unifier.apply(&val_ty)) else {
            return false;
        };
        if !self.types_equivalent(&ret_elem, &val_elem) {
            return false;
        }
        match &value.kind {
            ExprKind::Array(ArrayExpr::List(items)) => items.is_empty(),
            ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => {
                if !args
                    .iter()
                    .all(|arg| self.is_loan_free_expr(arg, locals, budget))
                {
                    return false;
                }
                // Static constructor returning an empty List (`List.new()` / `List.with_capacity(n)`).
                if self.type_registry.declared_receiver(value.span).is_some() {
                    return false;
                }
                if let Some(Type::Function {
                    params, contexts, ..
                }) = self.type_registry.lookup_call_target(value.span).cloned()
                {
                    if contexts.as_ref().is_some_and(|c| !c.is_empty())
                        || params.iter().any(|p| self.may_return_input_loan(p))
                    {
                        return false;
                    }
                } else {
                    return false;
                }
                self.complete_slot_value_origins(value)
                    && self
                        .evaluated_result_origins(value)
                        .is_some_and(|origins| origins.is_empty())
            }
            _ => false,
        }
    }

    fn is_verified_list_push(
        &mut self,
        span: Span,
        receiver: &Expr,
        method: &verum_ast::Ident,
        value: &Expr,
    ) -> bool {
        if self.deref_adjustments.contains_key(&receiver.span)
            || self.deref_adjustments.contains_key(&value.span)
        {
            return false;
        }
        let Some(Type::Reference {
            mutable: true,
            inner: declared_receiver,
        }) = self.type_registry.declared_receiver(span).cloned()
        else {
            return false;
        };
        let Some((owner, [element])) = self.conversion_nominal_head(&declared_receiver) else {
            return false;
        };
        let Some(Type::Function {
            params,
            return_type,
            contexts,
            ..
        }) = self.type_registry.lookup_call_target(span).cloned()
        else {
            return false;
        };
        let [parameter] = params.as_slice() else {
            return false;
        };
        if contexts.as_ref().is_some_and(|c| !c.is_empty())
            || !self.types_equivalent(element, parameter)
            || self.unifier.apply(&return_type) != Type::Unit
        {
            return false;
        }
        // Standard library nominal `List.push` check (same authority as `retain_runtime_append`).
        if let Some(carrier) = self.declared_runtime_storage_carrier(&owner)
            && verum_vbc::intrinsics::registry::appends_owned_element(carrier, method.as_str(), 1)
            && let Some((module, source)) = self.type_registry.callable_declaration(span)
            && let Some((type_module, _)) = owner.rsplit_once('.')
            && let Some(verum_ast::expr::ResolvedCallTarget::StaticCall {
                source_method: Some((selected_owner, selected_span)),
                ..
            }) = self.resolved_call_targets.get(&span)
            && selected_owner == module
            && *selected_span == source.span
            && module.as_str() == type_module
            && source.name.name == method.name
        {
            return true;
        }
        // Also accept a checked source `List.push` whose receiver write contract
        // is proved `StoreElement`.
        matches!(
            self.selected_receiver_loan_writes(span),
            Some(crate::infer::callable_properties::ReceiverLoanWrites::StoreElement)
        )
    }

    /// Resolve the verified `SharedReceiverMapper` list for a selected method,
    /// from archived `source_signature`, local `type_registry`, or on-demand
    /// checking of a forward-declared / mounted source implementation.
    fn resolve_shared_receiver_mappers(
        &mut self,
        span: Span,
    ) -> Option<List<SharedReceiverMapper>> {
        let (owner, selected) = self.type_registry.callable_declaration(span)?.clone();
        if let Some(mappers) = checked_shared_receiver_mappers(&selected) {
            return Some(List::from(mappers));
        }
        if let Some(cached) = self.type_registry.checked_shared_receiver_mappers(selected.span) {
            return cached.map(List::from);
        }
        if selected.body.is_none()
            || self.source_type_registration.checking_callable_evidence
            || !can_publish_shared_receiver_mappers(&selected)
        {
            return None;
        }
        // On-demand verification for same-file forward declarations or mounted
        // source modules whose method bodies have not been checked in this
        // `TypeChecker` yet.
        let source_module = if let Some(registered) = self.callable_source_module(&owner) {
            Some(registered.module().clone())
        } else {
            self.source_type_registration
                .local_declarations
                .iter()
                .rev()
                .find(|(path, _)| path == &owner)
                .map(|(_, ast)| (**ast).clone())
                .or_else(|| {
                    self.source_type_registration
                        .prepared_source
                        .as_ref()
                        .filter(|(path, _)| path == &owner)
                        .map(|(_, ast)| (**ast).clone())
                })
        }?;
        let target_impl = source_module.items.iter().find(|item| {
            let ItemKind::Impl(impl_decl) = &item.kind else {
                return false;
            };
            impl_decl.items.iter().any(|impl_item| {
                matches!(
                    &impl_item.kind,
                    verum_ast::decl::ImplItemKind::Function(func)
                        if func.span == selected.span && func.name.name == selected.name.name
                )
            })
        })?;
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut checker = self.prepare_callable_evidence(&owner, &source_module, &graph)?;
        let checked_ok = checker.check_item(target_impl).is_ok()
            && checker.take_deferred_errors().is_empty()
            && checker.diagnostic_sources().is_empty()
            && checker.diagnostics().iter().all(|d| !d.is_error());
        let found = if checked_ok {
            checker
                .type_registry
                .shared_receiver_mappers(selected.span)
                .map(List::from)
        } else {
            None
        };
        self.type_registry
            .set_shared_receiver_mappers(selected.span, found.clone());
        found
    }

    /// At a call site `receiver.method(args...)`, apply a verified
    /// `SharedReceiverMappers` contract:
    /// - If every mapped callback is proven payload-only on every argument that
    ///   receives a shared borrow of `&self`, exclude `receiver`'s own storage
    ///   and retain only `receiver`'s stored payload loans plus callback origins.
    /// - Otherwise, include `receiver`'s own storage alongside its stored
    ///   payload loans and callback origins.
    pub(in crate::infer) fn apply_shared_receiver_mapper_origins(
        &mut self,
        span: Span,
        receiver: &Expr,
        args: &[Expr],
        params: &[Type],
        result: &Type,
    ) -> Option<(List<RecordReceiver>, bool)> {
        if params.len() != args.len()
            || !self.carries_stored_loan(result)
            || self.may_store_writable_reference(result)
        {
            return None;
        }
        let declared = self.type_registry.declared_receiver(span)?.clone();
        let Type::Reference {
            mutable: false,
            inner,
        } = declared
        else {
            return None;
        };
        let owner = self.unifier.apply(&inner);
        let mappers = self.resolve_shared_receiver_mappers(span)?;
        if mappers.is_empty() {
            return None;
        }
        // Verify all non-callback arguments are loan-free forwarding scalars.
        let mut callback_indices = Set::new();
        for mapper in &mappers {
            callback_indices.insert(usize::from(mapper.callback));
        }
        for (idx, param) in params.iter().enumerate() {
            if callback_indices.contains(&idx) {
                continue;
            }
            let applied = self.unifier.apply(param);
            if self.carries_stored_loan(&applied) || !self.forwarding_scalar(&applied) {
                return None;
            }
        }
        let mut all_payload_only = true;
        let mut callbacks_complete = true;
        let mut callback_origins = List::new();
        for &cb_idx in &callback_indices {
            let cb_expr = args.get(cb_idx)?;
            let cb_sig = self
                .observed_operand_type(cb_expr)
                .or_else(|| self.type_registry.lookup_expr(cb_expr.span).cloned())
                .or_else(|| params.get(cb_idx).cloned())?;
            let cb_sig = self.unifier.apply(&cb_sig);
            let cb_sig = match cb_sig {
                Type::Var(var) => self.unifier.rigid_fn_bound(var)?,
                other => other,
            };
            let payload_inputs = self.callback_payload_inputs(cb_expr, &cb_sig);
            for mapper in &mappers {
                if usize::from(mapper.callback) == cb_idx
                    && !payload_inputs.contains(&mapper.argument)
                {
                    all_payload_only = false;
                }
            }
            self.collect_evaluated_operand_origins(cb_expr, &mut callback_origins);
            let cb_closed = self.callable_has_closed_environment(cb_expr)
                || self.operand_has_complete_payload(cb_expr);
            callbacks_complete &= cb_closed;
        }
        let include_storage = !all_payload_only;
        let Some(mut origins) =
            self.shared_input_origins(receiver, &owner, span, include_storage)
        else {
            return None;
        };
        for origin in callback_origins {
            if !origins.contains(&origin) {
                origins.push(origin);
            }
        }
        Some((origins, callbacks_complete))
    }
}
