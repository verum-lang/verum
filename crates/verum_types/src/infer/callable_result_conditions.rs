//! Loan requirements for a computation kept in a returned, reusable closure.
mod composed;

use super::{TypeChecker, callable_properties::MAX_SOURCE_CALL_STEPS, write_places::unparen};
use crate::{Type, TypeError};
use verum_ast::ty::{CallableResultCondition, CallableResultInput, GenericParamKind, TypeKind};
use verum_ast::{
    Expr, ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, Pattern, PatternKind, Span,
    StmtKind,
};
use verum_common::{List, Map, Set, Text};

#[derive(Clone, Debug)]
pub(super) struct ResultSite {
    function: Span,
    binder: Text,
    condition: CallableResultCondition,
}

#[derive(Clone, Debug)]
pub(super) struct Rank2DelegationSite {
    function: Span,
    captured_args: List<Text>,
    sink_arg: usize,
    condition_binder: Text,
    condition: CallableResultCondition,
}

#[derive(Default, Debug)]
pub(super) struct CaptureResultSites {
    calls: Map<Span, List<ResultSite>>,
    later_reads: Map<Span, (Text, ResultSite)>,
    rank2_delegations: Map<Span, Rank2DelegationSite>,
}

#[derive(Debug)]
pub(super) struct CallableResultForwarder {
    function: Span,
    call: Span,
    callee: Span,
    binders: Map<crate::ty::TypeVar, u16>,
    inputs: List<Option<u16>>,
    nested_results: List<(verum_ast::source_signature::BorrowedCallbackResult, Type)>,
}

fn binding(pattern: &Pattern) -> Option<&Text> {
    match &pattern.kind {
        PatternKind::Ident {
            name,
            by_ref: false,
            mutable: false,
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

fn selector(value: &Expr) -> Option<(&Text, List<Text>)> {
    let mut fields = List::new();
    let mut value = unparen(value);
    while let ExprKind::Field { expr, field } = &value.kind {
        if fields.len() == 64 {
            return None;
        }
        fields.push(field.name.clone());
        value = unparen(expr);
    }
    fields.reverse();
    Some((name(value)?, fields))
}

fn plain_result(ty: &verum_ast::Type) -> Option<&Text> {
    let TypeKind::Path(path) = &ty.kind else {
        return None;
    };
    Some(&path.as_ident()?.name)
}

/// A caller can discharge a product result only when its premises cover
/// every leaf of the callable's declared result, including repeated binders.
fn covers_result_product(result: &Type, expected: &Set<crate::ty::TypeVar>) -> bool {
    let mut found = Set::new();
    let mut types = List::from_single(result);
    let mut remaining = MAX_SOURCE_CALL_STEPS;
    while let Some(part) = types.pop() {
        let Some(left) = remaining.checked_sub(1) else {
            return false;
        };
        remaining = left;
        match part {
            Type::Tuple(parts) if parts.len().saturating_add(types.len()) <= remaining => {
                types.extend(parts)
            }
            Type::Var(variable) if expected.contains(variable) => {
                found.insert(*variable);
            }
            _ => return false,
        }
    }
    &found == expected
}

impl CaptureResultSites {
    pub(super) fn for_function(function: &FunctionDecl) -> Self {
        if function
            .params
            .len()
            .saturating_add(function.generics.len())
            > MAX_SOURCE_CALL_STEPS
            || !verum_ast::source_signature::needs_checked_callable_results(function)
        {
            return Self::default();
        }
        let value = match function.body.as_ref() {
            Some(FunctionBody::Block(block)) if block.stmts.is_empty() => block.expr.as_deref(),
            Some(FunctionBody::Expr(value)) => Some(value),
            _ => None,
        };
        let Some(value) = value else {
            return Self::default();
        };
        let inputs: Map<_, _> = function
            .params
            .iter()
            .enumerate()
            .filter_map(|(i, param)| {
                let FunctionParamKind::Regular { pattern, .. } = &param.kind else {
                    return None;
                };
                Some((binding(pattern)?.clone(), u16::try_from(i).ok()?))
            })
            .collect();
        let binders: Map<_, _> = function
            .generics
            .iter()
            .enumerate()
            .filter_map(|(i, param)| {
                let GenericParamKind::Type { name, .. } = &param.kind else {
                    return None;
                };
                Some((name.name.clone(), u16::try_from(i).ok()?))
            })
            .collect();
        let mut sites = Self::default();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        if sites
            .composed_calls(function, value, &inputs, &binders, &mut remaining)
            .is_none()
        {
            return Self::default();
        }
        if sites
            .rank2_delegation_calls(function, value, &inputs, &binders, &mut remaining)
            .is_none()
        {
            return Self::default();
        }
        let mut work = List::from_single(value);
        while let Some(value) = work.pop() {
            let Some(left) = remaining.checked_sub(1) else {
                return Self::default();
            };
            remaining = left;
            match &unparen(value).kind {
                ExprKind::Record {
                    fields, base: None, ..
                } if fields.len() <= remaining => {
                    work.extend(fields.iter().filter_map(|field| field.value.as_ref()))
                }
                ExprKind::Tuple(items) if items.len() <= remaining => work.extend(items),
                ExprKind::Closure {
                    move_: true,
                    async_: false,
                    contexts,
                    params,
                    return_type: Some(result),
                    body,
                    ..
                } if contexts.is_empty() && params.len() <= remaining => {
                    if !sites.returned_closure(
                        function.span,
                        &inputs,
                        &binders,
                        params,
                        body,
                        result,
                        &mut remaining,
                    ) {
                        return Self::default();
                    }
                }
                _ => {}
            }
            if work.len() > remaining {
                return Self::default();
            }
        }
        sites
    }

    fn returned_closure(
        &mut self,
        function: Span,
        inputs: &Map<Text, u16>,
        binders: &Map<Text, u16>,
        params: &[verum_ast::expr::ClosureParam],
        body: &Expr,
        result: &verum_ast::Type,
        remaining: &mut usize,
    ) -> bool {
        let mut locals = Map::new();
        let mut product_results = Map::new();
        let mut local_names = Set::new();
        let mut initializers = List::new();
        let mut arguments = Map::new();
        for param in params {
            let Some(name) = binding(&param.pattern) else {
                return true;
            };
            if inputs.contains_key(name) {
                return true;
            }
            arguments.insert(name.clone(), param.ty.as_ref().and_then(plain_result));
        }
        let body = unparen(body);
        let tail = if let ExprKind::Block(block) = &body.kind {
            let Some(left) = remaining.checked_sub(block.stmts.len()) else {
                return false;
            };
            *remaining = left;
            for statement in &block.stmts {
                let StmtKind::Let {
                    pattern,
                    value: Some(value),
                    ..
                } = &statement.kind
                else {
                    return true;
                };
                // A tuple pattern creates new slots. No component is an alias
                // for the tuple's entire initializer.
                let mut patterns = List::from_single(pattern);
                while let Some(part) = patterns.pop() {
                    let Some(left) = remaining.checked_sub(1) else {
                        return false;
                    };
                    *remaining = left;
                    if let PatternKind::Tuple(parts) = &part.kind {
                        if parts.len().saturating_add(patterns.len()) > *remaining {
                            return false;
                        }
                        patterns.extend(parts);
                        continue;
                    }
                    if matches!(part.kind, PatternKind::Wildcard) {
                        continue;
                    }
                    let Some(local) = binding(part) else {
                        return true;
                    };
                    if matches!(pattern.kind, PatternKind::Tuple(_))
                        && matches!(unparen(value).kind, ExprKind::Call { .. })
                    {
                        product_results.insert(local.clone(), value);
                    }
                    if inputs.contains_key(local)
                        || arguments.contains_key(local)
                        || !local_names.insert(local.clone())
                    {
                        return true;
                    }
                }
                if let Some(local) = binding(pattern) {
                    locals.insert(local.clone(), value);
                }
                initializers.push(value);
            }
            let Some(tail) = block.expr.as_deref() else {
                return true;
            };
            tail
        } else {
            body
        };
        let mut dependencies = List::from_single((tail, result));
        let mut used_again = Set::new();
        while let Some((value, result)) = dependencies.pop() {
            let Some(left) = remaining.checked_sub(1) else {
                return false;
            };
            *remaining = left;
            let mut value = unparen(value);
            if let Some(initializer) = name(value)
                .and_then(|n| locals.get(n).or_else(|| product_results.get(n)))
            {
                value = unparen(initializer)
            }
            if let (ExprKind::Tuple(values), TypeKind::Tuple(parts)) = (&value.kind, &result.kind) {
                if values.len() == parts.len() && values.len() <= *remaining {
                    dependencies.extend(values.iter().zip(parts));
                }
                continue;
            }
            let ExprKind::Call { func, args, .. } = &value.kind else {
                continue;
            };
            let Some((root, fields)) = selector(func) else {
                continue;
            };
            let direct = inputs.get(root);
            if direct.is_none()
                && !locals.get(root).is_some_and(|init| {
                    matches!(&unparen(init).kind,ExprKind::Call{func,..}
                    if selector(func).is_some_and(|(source,_)|inputs.contains_key(source)))
                })
            {
                continue;
            }
            let Some(left) = remaining.checked_sub(args.len()) else {
                return false;
            };
            *remaining = left;
            let forwarded = args
                .iter()
                .all(|arg| name(arg).is_some_and(|n| arguments.contains_key(n)));
            // A direct scalar can name its captured input. Destructured
            // leaves that name the same call share that input, subject to
            // checking the entire declared result before accepting the proof.
            let source = direct
                .filter(|_| forwarded && plain_result(result).is_some())
                .map(|input| CallableResultInput {
                    input: *input,
                    fields,
                });
            let mut required = List::new();
            let mut types = List::from_single(result);
            while let Some(part) = types.pop() {
                let Some(left) = remaining.checked_sub(1) else {
                    return false;
                };
                *remaining = left;
                if let TypeKind::Tuple(parts) = &part.kind {
                    if parts.len().saturating_add(types.len()) > *remaining {
                        return false;
                    }
                    types.extend(parts);
                } else if let Some((binder, parameter)) =
                    plain_result(part).and_then(|t| Some((t, *binders.get(t)?)))
                {
                    required.push(ResultSite {
                        function,
                        binder: binder.clone(),
                        condition: CallableResultCondition {
                            parameter,
                            source: source.clone(),
                        },
                    });
                } else {
                    required.clear();
                    break;
                }
            }
            if required.is_empty() {
                continue;
            }
            // Escaping components of one call can occupy different leaves of
            // the returned product. The checked call still requires a condition
            // for every rigid leaf of its actual result before publishing one.
            self.calls.entry(value.span).or_default().extend(required);
            used_again.extend(
                args.iter()
                    .filter_map(|arg| name(arg))
                    .filter(|n| arguments.contains_key(*n))
                    .cloned(),
            );
        }
        // A later read of an invocation argument can follow an open shared
        // method that might have replaced a loan inside it. Only a selected
        // shared receiver returning that same type can establish this premise.
        for value in initializers {
            let ExprKind::Call { args, .. } = &unparen(value).kind else {
                continue;
            };
            if args.len() > *remaining {
                return false;
            }
            *remaining -= args.len();
            for arg in args {
                let sub = unparen(arg);
                let ExprKind::MethodCall {
                    receiver,
                    args,
                    type_args,
                    ..
                } = &sub.kind
                else {
                    continue;
                };
                let Some(input) = name(receiver).filter(|n| used_again.contains(*n)) else {
                    continue;
                };
                let Some(binder) = arguments.get(input).copied().flatten() else {
                    continue;
                };
                let Some(&parameter) = binders.get(binder) else {
                    continue;
                };
                if args.is_empty() && type_args.is_empty() {
                    if self
                        .later_reads
                        .insert(
                            sub.span,
                            (
                                input.clone(),
                                ResultSite {
                                    function,
                                    binder: binder.clone(),
                                    condition: CallableResultCondition {
                                        parameter,
                                        source: None,
                                    },
                                },
                            ),
                        )
                        .is_some()
                    {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub(super) fn has_sites(&self) -> bool {
        !self.calls.is_empty()
            || !self.later_reads.is_empty()
            || !self.rank2_delegations.is_empty()
    }

    fn conditions(&self) -> impl Iterator<Item = &CallableResultCondition> {
        self.calls
            .values()
            .flatten()
            .chain(self.later_reads.values().map(|(_, site)| site))
            .map(|site| &site.condition)
            .chain(self.rank2_delegations.values().map(|site| &site.condition))
    }
}

impl TypeChecker {
    pub(super) fn enclosing_callable_result_scope(
        &self,
        function: &FunctionDecl,
    ) -> Option<(Span, Map<crate::ty::TypeVar, u16>)> {
        if self.in_impl_block || !verum_ast::source_signature::needs_checked_callable_results(function) {
            return None;
        }
        let binders: Map<_, _> = function
            .generics
            .iter()
            .enumerate()
            .filter_map(|(i, param)| {
                let GenericParamKind::Type { name, .. } = &param.kind else {
                    return None;
                };
                let Type::Var(variable) = self.ctx.lookup_type(name.as_str())? else {
                    return None;
                };
                Some((*variable, u16::try_from(i).ok()?))
            })
            .collect();
        (!binders.is_empty()).then_some((function.span, binders))
    }
    pub(super) fn callable_result_forwarder(
        &self,
        function: &FunctionDecl,
        scheme: &crate::context::TypeScheme,
    ) -> Option<CallableResultForwarder> {
        if self.in_impl_block
            || !verum_ast::source_signature::needs_checked_callable_results(function)
                && verum_ast::source_signature::borrowed_callback_parameters(function).is_empty()
        {
            return None;
        }
        let value = Self::source_forwarding_expression(function)?;
        let (callee, args) = match &value.kind {
            ExprKind::Call { func, args, .. } if matches!(unparen(func).kind, ExprKind::Path(_)) => (func.span, args),
            ExprKind::MethodCall { receiver, method, args, .. }
                if !function.is_method() && !verum_ast::source_signature::borrowed_callback_parameters(function).is_empty()
                    && super::callable_properties::forwarded_parameter_index(function, receiver).is_some() => (method.span, args),
            _ => return None,
        };
        if args.len() > MAX_SOURCE_CALL_STEPS {
            return None;
        }
        let inputs = args
            .iter()
            .map(|arg| {
                super::callable_properties::forwarded_parameter_index(function, arg)
                    .and_then(|index| u16::try_from(index).ok())
            })
            .collect::<List<_>>();
        if !inputs.iter().any(Option::is_some) {
            return None;
        }
        let binders = function
            .generics
            .iter()
            .enumerate()
            .filter_map(|(i, param)| {
                let GenericParamKind::Type { name, .. } = &param.kind else {
                    return None;
                };
                let Type::Var(variable) = self.ctx.lookup_type(name.as_str())? else {
                    return None;
                };
                Some((*variable, u16::try_from(i).ok()?))
            })
            .collect();
        let nested_results = verum_ast::source_signature::nested_callback_parameters(function)
            .into_iter()
            .map(|condition| {
                let subject = self
                    .nested_callback_subject(scheme, condition, function.is_method(), function.span)
                    .ok()?;
                Some((condition, subject))
            })
            .collect::<Option<List<_>>>()?;
        Some(CallableResultForwarder {
            nested_results,
            function: function.span,
            call: value.span,
            callee,
            inputs,
            binders,
        })
    }

    pub(super) fn signature_callable_results(
        &self,
        function: &FunctionDecl,
        scheme: &crate::context::TypeScheme,
    ) -> crate::Result<List<crate::context::CallableResultRequirement>> {
        let borrowed = self.signature_borrowed_callback_results(function, scheme)?;
        if !verum_ast::source_signature::needs_checked_callable_results(function) {
            return Ok(borrowed);
        }
        let invalid = || TypeError::OtherWithCodeSpanned {
            code: "E312".into(),
            msg: "invalid captured callable result in this declaration's telescope".into(),
            span: function.span,
        };
        let mut conditions = Set::new();
        if let Some(header) = verum_ast::source_signature::checked_callable_results(function) {
            conditions.extend(header.iter().cloned());
        }
        if function.body.is_some() {
            conditions.extend(
                self.type_registry
                    .callable_results(function.span)
                    .iter()
                    .cloned(),
            );
        }
        let checked_sources: Set<_> = conditions.iter().filter_map(|c| c.source.clone()).collect();
        if function.body.is_some() {
            conditions.extend(
                CaptureResultSites::for_function(function)
                    .conditions()
                    .cloned(),
            );
        }
        let mut sources: Map<CallableResultInput, Set<crate::ty::TypeVar>> = Map::new();
        let mut required = List::new();
        for condition in conditions {
            let Some(GenericParamKind::Type { name, .. }) = function
                .generics
                .get(usize::from(condition.parameter))
                .map(|parameter| &parameter.kind)
            else {
                return Err(invalid());
            };
            let Some(Type::Var(variable)) = self.ctx.lookup_type(name.as_str()) else {
                return Err(invalid());
            };
            if let Some(source) = &condition.source {
                sources.entry(source.clone()).or_default().insert(*variable);
            }
            required.push(crate::context::CallableResultRequirement {
                condition,
                subject: Type::Var(*variable),
                borrowed_argument: None,
                check_environment: false,
            });
        }
        let mut unproven = Set::new();
        for (source, leaves) in sources {
            if !self.callable_result_source_covers(scheme, &source, &leaves, function.span) {
                if checked_sources.contains(&source) {
                    return Err(invalid());
                }
                // During forward registration, a projection may return only
                // part of the call. Until the checked body supplies a complete
                // witness, only owned results discharge this premise.
                unproven.insert(source);
            }
        }
        for requirement in &mut required {
            if requirement
                .condition
                .source
                .as_ref()
                .is_some_and(|s| unproven.contains(s))
            {
                requirement.condition.source = None;
            }
        }
        required.extend(borrowed);
        Ok(required)
    }

    /// Each value-carrying arm of the declared sum must satisfy the same condition.
    /// A sibling reference or a different type parameter needs its own proof.
    fn covers_callable_result(&self, result: &Type, expected: &Set<crate::ty::TypeVar>) -> bool {
        if covers_result_product(result, expected) {
            return true;
        }
        let Some((name, args)) = self.conversion_nominal_head(result) else {
            return false;
        };
        let owner = if name.contains(".") {
            name
        } else {
            let Some((declaration, module)) = self.declaring_source_type_declaration(&name) else {
                return false;
            };
            Self::source_type_declaration_key(&module, &declaration.name.name)
        };
        if let Some(storage) = self.declared_runtime_storage_carrier(&owner) {
            let retained = storage.retained_storage_parameters();
            if !retained.is_empty() && retained.len() == args.len() {
                let payloads = Type::Tuple(
                    retained
                        .iter()
                        .filter_map(|&index| args.get(index).cloned())
                        .collect(),
                );
                if covers_result_product(&payloads, expected) {
                    return true;
                }
            }
        }
        let Some((parameters, Type::Variant(cases))) =
            self.unifier.declared_variant_template(&owner)
        else {
            return false;
        };
        if parameters.len() != args.len()
            || parameters.len() > MAX_SOURCE_CALL_STEPS
            || cases.is_empty()
            || cases.len() > MAX_SOURCE_CALL_STEPS
        {
            return false;
        }
        let mut substitutions = crate::ty::Substitution::new();
        for (parameter, argument) in parameters.iter().zip(args) {
            let Type::Var(variable) = parameter else {
                return false;
            };
            if parameter != argument {
                substitutions.insert(*variable, argument.clone());
            }
        }
        let payloads = Type::Tuple(
            cases
                .values()
                .filter(|part| **part != Type::Unit)
                .cloned()
                .collect(),
        );
        match payloads.try_apply_subst(&substitutions) {
            Ok(instantiated) => covers_result_product(&instantiated, expected),
            Err(_) => false,
        }
    }

    fn callable_result_source_covers(
        &self,
        scheme: &crate::context::TypeScheme,
        source: &CallableResultInput,
        leaves: &Set<crate::ty::TypeVar>,
        span: Span,
    ) -> bool {
        let Type::Function { params, .. } = &scheme.ty else {
            return false;
        };
        let Some(mut field) = params.get(usize::from(source.input)).cloned() else {
            return false;
        };
        for component in &source.fields {
            let Some(nested) = self.lookup_field_type(&field, component) else {
                return false;
            };
            field = nested;
        }
        let signature = match &field {
            Type::Var(variable) => self.unifier.rigid_fn_bound_ref(*variable).or_else(|| {
                scheme
                    .var_type_bounds
                    .get(variable)?
                    .iter()
                    .find(|ty| matches!(ty, Type::Function { .. }))
            }),
            ty => Some(ty),
        };
        let Some(Type::Function {
            return_type,
            contexts,
            ..
        }) = signature
        else {
            return false;
        };
        if contexts.as_ref().is_some_and(|cs| !cs.is_empty()) {
            return false;
        }
        if leaves.len() == 1
            && leaves
                .iter()
                .any(|v| self.types_equivalent(return_type, &Type::Var(*v)))
        {
            return true;
        }
        self.unifier
            .try_apply(return_type, span)
            .is_ok_and(|result| self.covers_callable_result(&result, leaves))
    }

    /// Proofs here belong to the value supplied at this expression. An
    /// uninspected function, record update, or mutable alias supplies none.
    pub(super) fn independent_callable_fields(&mut self, value: &Expr) -> List<List<Text>> {
        let mut known = List::new();
        let mut work = List::from_single((value, List::<Text>::new()));
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        while let Some((value, path)) = work.pop() {
            let Some(left) = remaining.checked_sub(1) else {
                return List::new();
            };
            remaining = left;
            let value = unparen(value);
            match &value.kind {
                ExprKind::Record {
                    fields, base: None, ..
                } if path.len() < 64 && fields.len() <= remaining => {
                    for field in fields {
                        let mut nested = path.clone();
                        nested.push(field.name.name.clone());
                        if let Some(value) = &field.value {
                            work.push((value, nested));
                        } else if !self.ctx.env.binding_place_is_mutable(&field.name.name)
                            && let Some(scheme) = self.ctx.env.lookup(&field.name.name)
                        {
                            Self::append_independent_paths(
                                &mut known,
                                &nested,
                                &scheme.independent_callable_fields,
                            );
                        }
                    }
                }
                ExprKind::Path(_) | ExprKind::Closure { .. } | ExprKind::Field { .. } => {
                    if let Some((root, selected)) = selector(value)
                        && !self.ctx.env.binding_place_is_mutable(root)
                        && let Some(scheme) = self.ctx.env.lookup(root)
                    {
                        for item in &scheme.independent_callable_fields {
                            if let Some(suffix) = item.as_slice().strip_prefix(selected.as_slice())
                            {
                                Self::append_independent_paths(
                                    &mut known,
                                    &path,
                                    &[List::from(suffix)],
                                );
                            }
                        }
                    }
                    let typed = self
                        .observed_operand_type(value)
                        .or_else(|| self.type_registry.lookup_expr(value.span).cloned());
                    if matches!(typed, Some(Type::Function { .. }))
                        && (self
                            .source_type_registration
                            .bound_method_external_storage
                            .get(&value.span)
                            == Some(&true)
                            || self.single_copied_reference_origin(value).is_some()
                            || self.is_stored_shared_reference_callable(value)
                            || self.callable_has_closed_environment(value))
                        && !known.contains(&path)
                    {
                        known.push(path);
                    }
                }
                _ => {}
            }
            if work.len() > remaining || known.len() > MAX_SOURCE_CALL_STEPS {
                return List::new();
            }
        }
        known
    }

    fn append_independent_paths(
        known: &mut List<List<Text>>,
        prefix: &[Text],
        paths: &[List<Text>],
    ) {
        for suffix in paths {
            if prefix.len().saturating_add(suffix.len()) <= 64
                && known.len() < MAX_SOURCE_CALL_STEPS
            {
                let mut path = List::from(prefix);
                path.extend(suffix.iter().cloned());
                if !known.contains(&path) {
                    known.push(path);
                }
            }
        }
    }

    pub(super) fn observe_independent_call_inputs(
        &mut self,
        call: Span,
        operation: Span,
        args: &[Expr],
    ) {
        let required = self.required_callable_inputs(call, operation);
        let forwarding = self.may_forward_callable_inputs(call, operation);
        if required.is_empty() && !forwarding {
            return;
        }
        let mut observed = Set::new();
        let mut payloads = Set::new();
        for (index, argument) in args.iter().enumerate() {
            let Ok(input) = u16::try_from(index) else {
                break;
            };
            if forwarding || required.iter().any(|source| source.input == input) {
                if let Some(signature) = self.observed_operand_type(argument)
                    .or_else(|| self.type_registry.lookup_expr(argument.span).cloned())
                {
                    for slot in self.callback_payload_inputs(argument, &signature) {
                        payloads.insert((input, slot));
                    }
                }
                for fields in self.independent_callable_fields(argument) {
                    let selection = CallableResultInput { input, fields };
                    if forwarding || required.contains(&selection) {
                        observed.insert(selection);
                    }
                }
            }
        }
        for site in [call, operation] {
            self.source_type_registration.payload_callback_inputs.entry(site)
                .and_modify(|previous| previous.retain(|p| payloads.contains(p)))
                .or_insert_with(|| payloads.clone());
            self.source_type_registration
                .independent_callable_inputs
                .entry(site)
                .and_modify(|previous| previous.retain(|p| observed.contains(p)))
                .or_insert_with(|| observed.clone());
        }
    }

    pub(super) fn prove_callable_result(
        &mut self,
        requirement: &crate::context::CallableResultRequirement,
        site: Span,
    ) -> crate::Result<()> {
        let subject = self.unifier.try_apply(&requirement.subject, site)?;
        let source = requirement.condition.source.as_ref();
        let borrowed_ok = requirement.borrowed_argument.is_none_or(|argument| {
            source.is_some_and(|source| {
                source.fields.is_empty()
                    && self
                        .source_type_registration
                        .payload_callback_inputs
                        .get(&site)
                        .is_some_and(|inputs| inputs.contains(&(source.input, argument)))
            })
        });
        let captured_ok = requirement.borrowed_argument.is_some() && !requirement.check_environment
            || source.is_some_and(|source| {
                self.source_type_registration
                    .independent_callable_inputs
                    .get(&site)
                    .is_some_and(|inputs| inputs.contains(source))
            });
        if self.protocol_dispatch_type_is_known(&subject)
            && (!self.carries_stored_loan(&subject)
                || !self.may_store_writable_reference(&subject) && borrowed_ok && captured_ok)
        {
            return Ok(());
        }
        if let Some(forwarder) = &self.source_type_registration.callable_result_forwarder
            && (site == forwarder.callee || site == forwarder.call)
            && (self
                .type_registry
                .callable_declaration(forwarder.callee)
                .or_else(|| self.type_registry.callable_declaration(forwarder.call))
                .is_some() || requirement.borrowed_argument.is_some() && self.type_registry.bound_member(forwarder.call).is_some())
        {
            let mut source = requirement.condition.source.clone();
            if let Some(source) = &mut source {
                source.input = forwarder
                    .inputs
                    .get(usize::from(source.input))
                    .and_then(|entry| *entry)
                    .ok_or_else(|| TypeError::OtherWithCodeSpanned {
                        code: "E312".into(),
                        msg: "missing forwarded input for the captured callable result".into(),
                        span: site,
                    })?;
            }
            if let Some(argument) = requirement.borrowed_argument {
                let Some(input) = source.filter(|input| input.fields.is_empty()) else {
                    return Err(TypeError::OtherWithCodeSpanned { code: "E312".into(),
                        msg: "missing the ordinary input of a forwarded mapper".into(), span: site });
                };
                let nested: List<_> = forwarder.nested_results.iter().filter_map(|(condition, declared)| {
                    (condition.callback == input.input && condition.argument == argument
                        && self.types_equivalent(declared, &subject)).then_some(*condition)
                }).collect();
                if !nested.is_empty() {
                    for condition in nested {
                        if requirement.check_environment {
                            self.type_registry.retain_captured_callback_result(forwarder.function, condition);
                        } else {
                            self.type_registry.retain_borrowed_callback_result(forwarder.function, condition);
                        }
                    }
                    return Ok(());
                }
                if !requirement.check_environment && let Type::Var(variable) = &subject && let Some(&parameter) = forwarder.binders.get(variable) {
                    self.type_registry.retain_borrowed_callback_result(forwarder.function,
                        verum_ast::source_signature::BorrowedCallbackResult { result_parameter: parameter, callback: input.input, argument });
                    return Ok(());
                }
            } else if let Type::Var(variable) = &subject && let Some(&parameter) = forwarder.binders.get(variable) {
                self.type_registry.retain_callable_result(forwarder.function, CallableResultCondition { parameter, source });
                return Ok(());
            }
        }
        if requirement.condition.source.is_none()
            && requirement.borrowed_argument.is_none()
            && let Some((enclosing_fn, binders)) = &self.source_type_registration.enclosing_callable_result_scope
            && let Type::Var(variable) = &subject
            && let Some(&parameter) = binders.get(variable)
        {
            self.type_registry.retain_callable_result(
                *enclosing_fn,
                CallableResultCondition {
                    parameter,
                    source: None,
                },
            );
            return Ok(());
        }
        if let Some(argument) = requirement.borrowed_argument
            && (!requirement.check_environment || !borrowed_ok)
        {
            return Err(TypeError::OtherWithCodeSpanned { code: "E312".into(), msg: format!(
                "cannot establish that the mapper's {subject} result outlives the storage of its borrowed argument {}", usize::from(argument) + 1).into(), span: site });
        }
        Err(TypeError::OtherWithCodeSpanned { code:"E312".into(),msg:format!(
            "cannot establish that the reusable callable's {subject} result is independent of its captured storage").into(),span:site })
    }

    /// Reconstruct the declaration telescope after a caller passes entire
    /// inputs through one or more direct generic forwarders.
    pub(super) fn check_forwarded_callable_results(
        &mut self,
        scheme: &crate::context::TypeScheme,
        arguments: &[Type],
        positions: &[u16],
        site: Span,
    ) -> crate::Result<()> {
        if scheme.callable_results.is_empty() {
            return Ok(());
        }
        let invalid = || TypeError::OtherWithCodeSpanned {
            code: "E312".into(),
            msg: "missing checked input for the forwarded callable result".into(),
            span: site,
        };
        let instance = scheme.try_instantiate().map_err(|_| invalid())?;
        let Type::Function { params, .. } = &instance.ty else {
            return Err(invalid());
        };
        let mut matcher = crate::unify::Unifier::new();
        if params.len() != arguments.len()
            || params
                .iter()
                .zip(arguments)
                .any(|(formal, actual)| matcher.unify(formal, actual, site).is_err())
        {
            return Err(invalid());
        }
        for mut requirement in instance.callable_results {
            requirement.subject = matcher.try_apply(&requirement.subject, site)?;
            if let Some(source) = &mut requirement.condition.source {
                source.input = *positions
                    .get(usize::from(source.input))
                    .ok_or_else(invalid)?;
            }
            self.prove_callable_result(&requirement, site)?;
        }
        Ok(())
    }

    /// Discharge only the capture storage belonging to the selected operand.
    /// Loans arriving in the value of an input still belong to the caller.
    pub(super) fn condition_captured_call_result(
        &mut self,
        span: Span,
        operation: &Expr,
        args: &[Expr],
        result: &Type,
        origins: &mut List<crate::ty::RecordReceiver>,
    ) -> bool {
        if let Some(site) = self
            .source_type_registration
            .captured_callable_sites
            .rank2_delegations
            .get(&span)
            .cloned()
        {
            return self.condition_rank2_delegation(span, operation, args, result, origins, &site);
        }
        let Some(sites) = self
            .source_type_registration
            .captured_callable_sites
            .calls
            .get(&span)
            .cloned()
        else {
            return false;
        };
        let Some(scope) = &self.closure_return_scope else {
            return false;
        };
        let selected = self
            .observed_operand_type(operation)
            .or_else(|| self.type_registry.lookup_expr(operation.span).cloned());
        let selected = match selected {
            Some(Type::Var(variable)) => self.unifier.rigid_fn_bound_ref(variable).cloned(),
            signature => signature,
        };
        if !matches!(selected, Some(Type::Function { return_type, contexts, .. })
            if self.types_equivalent(&return_type,result) && contexts.as_ref().is_none_or(|cs|cs.is_empty()))
        {
            return false;
        }

        // Every leaf of the selected result must correspond to an actual
        // rigid binder in the declaring function. An extra reference field
        // must never be discharged by the receipt for a sibling.
        let mut expected = Set::new();
        for site in &sites {
            let Some(Type::Var(variable)) = self.ctx.lookup_type(site.binder.as_str()) else {
                return false;
            };
            if !self.unifier.is_rigid(*variable) {
                return false;
            }
            expected.insert(*variable);
        }
        let Ok(resolved) = self.unifier.try_apply(result, span) else {
            return false;
        };
        if !self.covers_callable_result(&resolved, &expected) {
            return false;
        }
        let Some(first) = sites.first() else {
            return false;
        };
        let source = first.condition.source.as_ref();
        if sites
            .iter()
            .any(|site| site.condition.source.as_ref() != source)
        {
            return false;
        }
        if source.is_some() {
            let Some((root, _)) = selector(operation) else {
                return false;
            };
            let Some(slot) = self.ctx.env.record_source(root, false) else {
                return false;
            };
            if !scope.copied_slots.contains(&slot.binding) {
                return false;
            }
            origins.retain(|place| place.binding != slot.binding);
        } else {
            origins.clear();
        }
        for site in sites {
            self.type_registry
                .retain_callable_result(site.function, site.condition);
        }
        true
    }

    /// Parametric rank-2 delegation: inside a closure `move |acc, a, sink| helper(captured..., acc, a, sink)`
    /// returning `Wrap<R>`, where `R` is a rigid rank-2 accumulator absent from every captured
    /// argument's type and `sink: (R, C) -> Wrap<R>` is the sole channel into `R`, any loan from
    /// the captured slots can enter `Wrap<R>` only through `C`. Publishing
    /// `CallableResultCondition { parameter: C, source: None }` therefore soundly discharges the
    /// captured slots' invocation-local `copied_slots` while retaining all external and caller loans.
    fn condition_rank2_delegation(
        &mut self,
        span: Span,
        operation: &Expr,
        args: &[Expr],
        result: &Type,
        origins: &mut List<crate::ty::RecordReceiver>,
        site: &Rank2DelegationSite,
    ) -> bool {
        let Some(scope) = &self.closure_return_scope else {
            return false;
        };
        let Some(Type::Var(c_var)) = self.ctx.lookup_type(site.condition_binder.as_str()).cloned() else {
            return false;
        };
        if !self.unifier.is_rigid(c_var) {
            return false;
        }
        let callee_ty = self
            .type_registry
            .lookup_call_target(span)
            .cloned()
            .or_else(|| self.observed_operand_type(operation))
            .or_else(|| self.type_registry.lookup_expr(operation.span).cloned())
            .map(|ty| self.unifier.apply(&ty));
        let Some(Type::Function {
            params,
            return_type,
            contexts,
            ..
        }) = callee_ty
        else {
            return false;
        };
        if params.len() != args.len()
            || !contexts.as_ref().is_none_or(|cs| cs.is_empty())
            || !self.types_equivalent(&return_type, result)
        {
            return false;
        }
        let Some(sink_expr) = args.get(site.sink_arg) else {
            return false;
        };
        let sink_ty = self
            .observed_operand_type(sink_expr)
            .or_else(|| self.type_registry.lookup_expr(sink_expr.span).cloned())
            .map(|ty| self.unifier.apply(&ty));
        let Some(Type::Function {
            params: sink_params,
            return_type: sink_ret,
            contexts: sink_contexts,
            ..
        }) = sink_ty
        else {
            return false;
        };
        if !sink_contexts.as_ref().is_none_or(|cs| cs.is_empty())
            || !self.types_equivalent(&sink_ret, result)
        {
            return false;
        }
        let [r_param, c_param] = sink_params.as_slice() else {
            return false;
        };
        let r_ty = self.unifier.apply(r_param);
        let is_rank2_skolem = matches!(
            &r_ty,
            Type::Named { path, args }
                if args.is_empty()
                    && path
                        .as_ident()
                        .is_some_and(|id| id.as_str().starts_with("?forall-bound#"))
        );
        if !is_rank2_skolem {
            return false;
        }
        let Ok(resolved_c) = self.unifier.try_apply(c_param, span) else {
            return false;
        };
        let mut expected_c = Set::new();
        expected_c.insert(c_var);
        if !self.covers_callable_result(&resolved_c, &expected_c) {
            return false;
        }
        let Ok(resolved_result) = self.unifier.try_apply(result, span) else {
            return false;
        };
        if !self.covers_skolem_result(&resolved_result, &r_ty) {
            return false;
        }
        let mut captured_bindings = Set::new();
        for captured_name in &site.captured_args {
            let Some(slot) = self.ctx.env.record_source(captured_name, false) else {
                return false;
            };
            if !scope.copied_slots.contains(&slot.binding) {
                return false;
            }
            let Some(scheme) = self.ctx.env.lookup(captured_name) else {
                return false;
            };
            let Ok(captured_ty) = self.unifier.try_apply(&scheme.ty, span) else {
                return false;
            };
            if captured_ty.contains_type(|part| part == &r_ty) {
                return false;
            }
            captured_bindings.insert(slot.binding);
        }
        origins.retain(|place| !captured_bindings.contains(&place.binding));
        self.type_registry
            .retain_callable_result(site.function, site.condition.clone());
        true
    }

    /// True when every non-Unit payload leaf of `result` (directly or through a
    /// declared sum variant) equals the rank-2 skolem type `skolem`.
    fn covers_skolem_result(&self, result: &Type, skolem: &Type) -> bool {
        fn all_leaves_equal(ty: &Type, skolem: &Type) -> bool {
            let mut found = false;
            let mut work = List::from_single(ty);
            let mut remaining = MAX_SOURCE_CALL_STEPS;
            while let Some(part) = work.pop() {
                let Some(left) = remaining.checked_sub(1) else {
                    return false;
                };
                remaining = left;
                match part {
                    Type::Tuple(parts) if parts.len().saturating_add(work.len()) <= remaining => {
                        work.extend(parts);
                    }
                    other if other == skolem => {
                        found = true;
                    }
                    _ => return false,
                }
            }
            found
        }
        if all_leaves_equal(result, skolem) {
            return true;
        }
        let Some((name, args)) = self.conversion_nominal_head(result) else {
            return false;
        };
        let owner = if name.contains(".") {
            name
        } else {
            let Some((declaration, module)) = self.declaring_source_type_declaration(&name) else {
                return false;
            };
            Self::source_type_declaration_key(&module, &declaration.name.name)
        };
        let Some((parameters, Type::Variant(cases))) =
            self.unifier.declared_variant_template(&owner)
        else {
            return false;
        };
        if parameters.len() != args.len()
            || parameters.len() > MAX_SOURCE_CALL_STEPS
            || cases.is_empty()
            || cases.len() > MAX_SOURCE_CALL_STEPS
        {
            return false;
        }
        let mut substitutions = crate::ty::Substitution::new();
        for (parameter, argument) in parameters.iter().zip(args) {
            let Type::Var(variable) = parameter else {
                return false;
            };
            if parameter != argument {
                substitutions.insert(*variable, argument.clone());
            }
        }
        let payloads = Type::Tuple(
            cases
                .values()
                .filter(|part| **part != Type::Unit)
                .cloned()
                .collect(),
        );
        match payloads.try_apply_subst(&substitutions) {
            Ok(instantiated) => all_leaves_equal(&instantiated, skolem),
            Err(_) => false,
        }
    }

    pub(super) fn condition_copied_argument_read(
        &mut self,
        source: &crate::ty::RecordReceiver,
        write: Span,
    ) -> bool {
        let Some((input, site)) = self
            .source_type_registration
            .captured_callable_sites
            .later_reads
            .get(&write)
            .cloned()
        else {
            return false;
        };
        if self.closure_return_scope.is_none()
            || !source.fields.is_empty()
            || self.ctx.env.record_source(&input, false).as_ref() != Some(source)
        {
            return false;
        }
        let Some(Type::Var(variable)) = self.ctx.lookup_type(site.binder.as_str()) else {
            return false;
        };
        let subject = Type::Var(*variable);
        let Some(method) = self.type_registry.bound_member(write) else {
            return false;
        };
        if !self.unifier.is_rigid(*variable)
            || method.kind != crate::core_metadata::ReceiverKind::SelfRef
            || !self.types_equivalent(&method.receiver, &subject)
            || !method.arguments.is_empty()
            || !matches!(self.type_registry.lookup_call_target(write),Some(Type::Function{params,return_type,contexts,..})
                if params.is_empty() && self.types_equivalent(return_type,&subject) && contexts.as_ref().is_none_or(|cs|cs.is_empty()))
        {
            return false;
        }
        self.type_registry
            .retain_callable_result(site.function, site.condition);
        true
    }
}
