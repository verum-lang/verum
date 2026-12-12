mod scoped_cache;
use super::{TypeChecker, callable_properties::MAX_SOURCE_CALL_STEPS, write_places::unparen};
use crate::Type;
use verum_ast::source_signature::{
    BorrowedCallbackResult, borrowed_callback_parameters_with_owner,
    nested_callback_parameters_with_owner,
};
use verum_ast::{
    Block, Expr, ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, Pattern, PatternKind,
    Span, StmtKind, UnOp,
};
use verum_common::{List, Map, Text};

fn binding(pattern: &Pattern) -> Option<&Text> {
    match &pattern.kind {
        PatternKind::Ident {
            name,
            mutable: false,
            by_ref: false,
            subpattern: None,
        } => Some(&name.name),
        _ => None,
    }
}

fn name(value: &Expr) -> Option<&Text> {
    let ExprKind::Path(path) = &unparen(value).kind else {
        return None;
    };
    Some(&path.as_ident()?.name)
}

/// A conditional argument must belong to the declaration's actual callback.
/// A local or nested parameter with the same spelling has its own contract.
fn block_tail<'a>(block: &'a Block, callback: &Text, remaining: &mut usize) -> Option<&'a Expr> {
    *remaining = remaining.checked_sub(block.stmts.len())?;
    let mut aliases = Map::new();
    for statement in &block.stmts {
        let StmtKind::Let {
            pattern,
            value: Some(value),
            ..
        } = &statement.kind
        else {
            return None;
        };
        let local = binding(pattern)?;
        let value = name(value)
            .and_then(|input| aliases.get(input))
            .copied()
            .unwrap_or(value);
        if local == callback || aliases.insert(local.clone(), value).is_some() {
            return None;
        }
    }
    let tail = block.expr.as_deref()?;
    Some(
        name(tail)
            .and_then(|local| aliases.get(local))
            .copied()
            .unwrap_or(tail),
    )
}

/// Follow writes to a returned local across a loop. The discriminant may bind
/// the item, but must preserve the identity of both the mapper and accumulator.
fn block_outputs<'a>(block: &'a Block, callback: &Text, remaining: &mut usize) -> List<&'a Expr> {
    if let Some(tail) = block_tail(block, callback, remaining) {
        return List::from_single(tail);
    }
    let mut outputs = List::new();
    let Some(result) = block.expr.as_deref().and_then(name) else {
        return outputs;
    };
    let mut initialized = false;
    for statement in &block.stmts {
        match &statement.kind {
            StmtKind::Let {
                pattern,
                value: Some(value),
                ..
            } if matches!(&pattern.kind, PatternKind::Ident { name, mutable: true, by_ref: false, subpattern: None }
                    if &name.name == result && result != callback && !initialized) =>
            {
                outputs.push(value);
                initialized = true;
            }
            StmtKind::Expr { expr, .. } if initialized => {
                let ExprKind::While {
                    condition, body, ..
                } = &unparen(expr).kind
                else {
                    return List::new();
                };
                let ExprKind::Is {
                    pattern,
                    negated: false,
                    ..
                } = &unparen(condition).kind
                else {
                    return List::new();
                };
                if pattern.binds_name(callback) || pattern.binds_name(result) {
                    return List::new();
                }
                let Some(left) = remaining.checked_sub(body.stmts.len().saturating_add(1)) else {
                    return List::new();
                };
                *remaining = left;
                let mut writes = body
                    .stmts
                    .iter()
                    .map(|statement| match &statement.kind {
                        StmtKind::Expr { expr, .. } => Some(expr),
                        _ => None,
                    })
                    .chain(body.expr.as_deref().map(Some));
                if !writes.all(|expression| {
                    let Some(ExprKind::Binary {
                        op: verum_ast::BinOp::Assign,
                        left,
                        right,
                    }) = expression.map(|expr| &unparen(expr).kind)
                    else {
                        return false;
                    };
                    if name(left) != Some(result) {
                        return false;
                    }
                    outputs.push(right.as_ref());
                    true
                }) {
                    return List::new();
                }
            }
            _ => return List::new(),
        }
    }
    outputs
}

#[derive(Default, Debug)]
pub(super) struct BorrowedCallbackSites {
    calls: Map<Span, List<BorrowedCallbackSite>>,
}

#[derive(Clone, Debug)]
pub(super) struct BorrowedCallbackSite {
    function: Span,
    callback: Text,
    result: Text,
    nested: bool,
    captured: bool,
    condition: BorrowedCallbackResult,
}

impl BorrowedCallbackSites {
    pub(super) fn for_function(checker: &TypeChecker, function: &FunctionDecl) -> Self {
        Self::for_body_with_owner(checker, function, function.body.as_ref(), &[])
    }

    pub(super) fn for_function_with_owner(checker: &TypeChecker, function: &FunctionDecl, owner_params: &[Text]) -> Self {
        Self::for_body_with_owner(checker, function, function.body.as_ref(), owner_params)
    }

    pub(super) fn for_body(checker: &TypeChecker, function: &FunctionDecl, body: Option<&FunctionBody>) -> Self {
        Self::for_body_with_owner(checker, function, body, &[])
    }

    pub(super) fn for_body_with_owner(
        checker: &TypeChecker,
        function: &FunctionDecl,
        body: Option<&FunctionBody>,
        owner_params: &[Text],
    ) -> Self {
        let mut sites = Self::default();
        if function
            .params
            .len()
            .saturating_add(function.generics.len())
            .saturating_add(owner_params.len())
            > MAX_SOURCE_CALL_STEPS
        {
            return sites;
        }
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let Some(body) = body else {
            return sites;
        };
        let parameters: List<_> = function
            .params
            .iter()
            .filter_map(|parameter| match &parameter.kind {
                FunctionParamKind::Regular { pattern, .. } => Some(pattern),
                _ => None,
            })
            .collect();
        let nested = nested_callback_parameters_with_owner(function, owner_params.iter());
        // A protocol default is inspected before its parameters have been
        // installed in the body scope. Check those names independently.
        let builtin_drop = checker.ctx.env.lookup("drop").is_some_and(|scheme| scheme.builtin_drop)
            && !checker.explicit_imports.contains("drop")
            && !parameters.iter().any(|pattern| pattern.binds_name("drop"));
        for condition in borrowed_callback_parameters_with_owner(function, owner_params.iter()) {
            let Some(callback) = parameters
                .get(usize::from(condition.callback))
                .and_then(|p| binding(p))
            else {
                continue;
            };
            let result_name = if let Some(verum_ast::ty::GenericParamKind::Type { name: result, .. }) =
                function
                    .generics
                    .get(usize::from(condition.result_parameter))
                    .map(|parameter| &parameter.kind)
            {
                &result.name
            } else if let Some(owner_name) = usize::from(condition.result_parameter)
                .checked_sub(function.generics.len())
                .and_then(|offset| owner_params.get(offset))
            {
                owner_name
            } else {
                continue;
            };
            let mut work = if verum_ast::source_signature::returns_callback_parameter(function, condition) {
                match body {
                    FunctionBody::Block(block) => block_outputs(block, callback, &mut remaining),
                    FunctionBody::Expr(value) => List::from_single(value),
                }
            } else { List::new() };
            let mut captured = verum_common::Set::new();
            if let Some(retained) = scoped_cache::retained_calls(body, callback, usize::from(condition.argument), builtin_drop, &mut remaining, &mut captured) {
                work.extend(retained);
            }
            while let Some(value) = work.pop() {
                let Some(left) = remaining.checked_sub(1) else {
                    return Self::default();
                };
                remaining = left;
                let value = unparen(value);
                match &value.kind {
                    ExprKind::Call { func, args, .. } if name(func) == Some(callback) => {
                        if let Some(input) = args.get(usize::from(condition.argument))
                            && matches!(unparen(input).kind, ExprKind::Unary { op: UnOp::Ref, .. })
                        {
                            sites
                                .calls
                                .entry(value.span)
                                .or_default()
                                .push(BorrowedCallbackSite {
                                    function: function.span,
                                    callback: callback.clone(),
                                    result: result_name.clone(),
                                    nested: nested.as_slice().binary_search(&condition).is_ok(),
                                    captured: !function.is_method() && captured.contains(&value.span)
                                        && nested.as_slice().binary_search(&condition).is_ok(),
                                    condition,
                                });
                        }
                    }
                    ExprKind::Binary { left, right, .. } => {
                        work.push(left.as_ref());
                        work.push(right.as_ref());
                    }
                    ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. }
                        if args.len().saturating_add(work.len()) < remaining =>
                    {
                        work.extend(args);
                        if let ExprKind::MethodCall { receiver, .. } = &value.kind {
                            work.push(receiver.as_ref());
                        }
                    }
                    ExprKind::Closure {
                        async_: false,
                        params,
                        contexts,
                        body,
                        ..
                    } if contexts.is_empty()
                        && params.len() <= remaining
                        && params
                            .iter()
                            .all(|p| binding(&p.pattern).is_some_and(|n| n != callback)) =>
                    {
                        remaining -= params.len();
                        work.push(body.as_ref());
                    }
                    ExprKind::Block(block) => {
                        work.extend(block_outputs(block, callback, &mut remaining));
                    }
                    _ => {}
                }
                if work.len() > remaining {
                    return Self::default();
                }
            }
        }
        sites
    }

    pub(super) fn conditions(&self) -> impl Iterator<Item = BorrowedCallbackResult> + '_ {
        self.calls.values().flatten().map(|site| site.condition)
    }
}

impl TypeChecker {
    /// The callback's declared return type includes the entire container. A
    /// closed generic leaf alone cannot rule out another borrowed field.
    pub(super) fn nested_callback_subject(
        &self,
        scheme: &crate::context::TypeScheme,
        condition: BorrowedCallbackResult,
        includes_receiver: bool,
        span: Span,
    ) -> crate::Result<Type> {
        let missing = || crate::TypeError::OtherWithCodeSpanned {
            code: "E312".into(),
            msg: "the nested mapper result requires its declared callable signature".into(),
            span,
        };
        let Type::Function { params, .. } = &scheme.ty else {
            return Err(missing());
        };
        let callback = usize::from(condition.callback) + usize::from(includes_receiver);
        let formal = params.get(callback).ok_or_else(missing)?;
        let signature = match formal {
            Type::Var(variable) => self
                .unifier
                .rigid_fn_bound_ref(*variable)
                .or_else(|| {
                    let mut bounds = scheme
                        .var_type_bounds
                        .get(variable)?
                        .iter()
                        .filter(|ty| matches!(ty, Type::Function { .. }));
                    let bound = bounds.next()?;
                    bounds.next().is_none().then_some(bound)
                })
                .ok_or_else(missing)?,
            ty => ty,
        };
        let Type::Function {
            params,
            return_type,
            contexts,
            ..
        } = signature
        else {
            return Err(missing());
        };
        if contexts.as_ref().is_some_and(|items| !items.is_empty())
            || !matches!(
                params.get(usize::from(condition.argument)),
                Some(Type::Reference { mutable: false, .. })
            )
        {
            return Err(missing());
        }
        Ok(return_type.as_ref().clone())
    }

    pub(super) fn impl_owner_type_params(&self, function: &FunctionDecl) -> List<Text> {
        if !function.is_method() {
            return List::new();
        }
        let Some(frame) = self.decl_param_frames.last() else {
            return List::new();
        };
        frame
            .iter()
            .filter_map(|(name, ty)| matches!(ty, Type::Var(_)).then(|| name.clone()))
            .collect()
    }

    pub(super) fn signature_borrowed_callback_results(
        &self,
        function: &FunctionDecl,
        scheme: &crate::context::TypeScheme,
    ) -> crate::Result<List<crate::context::CallableResultRequirement>> {
        let owner_params = self.impl_owner_type_params(function);
        self.signature_borrowed_callback_results_with_owner(function, scheme, &owner_params)
    }

    pub(super) fn signature_borrowed_callback_results_with_owner(
        &self,
        function: &FunctionDecl,
        scheme: &crate::context::TypeScheme,
        owner_params: &[Text],
    ) -> crate::Result<List<crate::context::CallableResultRequirement>> {
        let mut required = List::new();
        let possible = borrowed_callback_parameters_with_owner(function, owner_params.iter());
        let nested = nested_callback_parameters_with_owner(function, owner_params.iter());
        if possible.is_empty() {
            return Ok(required);
        }
        let mut conditions = verum_common::Set::new();
        let mut captured = verum_common::Set::new();
        if let Some(header) =
            verum_ast::source_signature::checked_captured_callback_results(function)
        {
            captured.extend(header.iter().copied());
        }
        if let Some(header) =
            verum_ast::source_signature::checked_borrowed_callback_results(function)
        {
            conditions.extend(header.iter().copied());
        } else if function.body.is_none() && function.is_method() {
            // Legacy and abstract method entries have no checked body at the
            // call site. Any of their shared callback inputs may be temporary.
            conditions.extend(possible.iter().copied());
        }
        if function.body.is_some() {
            let sites = BorrowedCallbackSites::for_function_with_owner(self, function, owner_params);
            conditions.extend(sites.conditions());
            captured.extend(sites.calls.values().flatten().filter(|site| site.captured).map(|site| site.condition));
            captured.extend(self.type_registry.captured_callback_results(function.span).iter().copied());
            conditions.extend(
                self.type_registry
                    .inferred_borrowed_callback_results(function.span)
                    .iter()
                    .copied(),
            );
        }
        for condition in conditions {
            let invalid = || crate::TypeError::OtherWithCodeSpanned {
                code: "E312".into(),
                msg: "a borrowed mapper argument must belong to this function's result telescope"
                    .into(),
                span: function.span,
            };
            if !possible.contains(&condition) {
                return Err(invalid());
            }
            let name_str = if let Some(verum_ast::ty::GenericParamKind::Type { name, .. }) =
                function
                    .generics
                    .get(usize::from(condition.result_parameter))
                    .map(|parameter| &parameter.kind)
            {
                name.as_str()
            } else if let Some(owner_name) = usize::from(condition.result_parameter)
                .checked_sub(function.generics.len())
                .and_then(|offset| owner_params.get(offset))
            {
                owner_name.as_str()
            } else {
                return Err(invalid());
            };
            let subject = self
                .ctx
                .lookup_type(name_str)
                .cloned()
                .ok_or_else(invalid)?;
            let subject = if nested.as_slice().binary_search(&condition).is_ok() {
                self.nested_callback_subject(scheme, condition, function.is_method(), function.span)?
            } else {
                subject
            };
            let mut requirement = mapper_requirement(condition, subject);
            requirement.check_environment = captured.contains(&condition);
            required.push(requirement);
        }
        Ok(required)
    }

    /// Keep the checked result at a temporary borrow bounded by its existing
    /// payload. The declaration exports this exact mapper/input obligation.
    pub(super) fn conditional_mapper_inputs(
        &mut self,
        call: Span,
        operation: &Expr,
        result: &Type,
    ) -> (List<u16>, Option<crate::ty::RecordReceiver>) {
        let mut inputs = List::new();
        let mut copied = None;
        let Some(sites) = self
            .source_type_registration
            .borrowed_callback_sites
            .calls
            .get(&call)
            .cloned()
        else {
            return (inputs, None);
        };
        let Some(selected) = name(operation) else {
            return (inputs, None);
        };
        let Some(actual) = self
            .observed_operand_type(operation)
            .or_else(|| self.type_registry.lookup_expr(operation.span).cloned())
        else {
            return (inputs, None);
        };
        let target = match &actual {
            Type::Var(variable) => self.unifier.rigid_fn_bound_ref(*variable),
            other => Some(other),
        };
        let Some(Type::Function {
            return_type,
            contexts,
            ..
        }) = target
        else {
            return (inputs, None);
        };
        if contexts
            .as_ref()
            .is_some_and(|contexts| !contexts.is_empty())
            || !self.types_equivalent(return_type, result)
        {
            return (inputs, None);
        }
        for site in sites {
            if selected != &site.callback
                || self.ctx.env.binding_place_is_mutable(selected)
                || !self.ctx.lookup_type(&site.result).is_some_and(|expected|
                    site.nested || self.types_equivalent(expected, result))
            {
                continue;
            }
            self.type_registry
                .retain_borrowed_callback_result(site.function, site.condition);
            if site.captured
                && let Some(slot) = self.ctx.env.record_source(selected, false)
                && self.closure_return_scope.as_ref().is_some_and(|scope| scope.copied_slots.contains(&slot.binding))
            {
                self.type_registry.retain_captured_callback_result(site.function, site.condition);
                copied = Some(slot);
            }
            inputs.push(site.condition.argument);
        }
        (inputs, copied)
    }
}

pub(super) fn mapper_requirement(
    condition: BorrowedCallbackResult,
    subject: Type,
) -> crate::context::CallableResultRequirement {
    crate::context::CallableResultRequirement {
        subject,
        condition: verum_ast::ty::CallableResultCondition {
            parameter: condition.result_parameter,
            source: Some(verum_ast::ty::CallableResultInput {
                input: condition.callback,
                fields: List::new(),
            }),
        },
        borrowed_argument: Some(condition.argument),
        check_environment: false,
    }
}
