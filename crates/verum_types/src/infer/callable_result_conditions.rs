//! Loan requirements for a computation kept in a returned, reusable closure.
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

#[derive(Default, Debug)]
pub(super) struct CaptureResultSites {
    calls: Map<Span, List<ResultSite>>,
    later_reads: Map<Span, (Text, ResultSite)>,
}

#[derive(Debug)]
pub(super) struct CallableResultForwarder {
    function: Span,
    call: Span,
    callee: Span,
    binders: Map<crate::ty::TypeVar, u16>,
    inputs: List<u16>,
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
            if let Some(initializer) = name(value).and_then(|n| locals.get(n)) {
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
            let forwarded = args
                .iter()
                .all(|arg| name(arg).is_some_and(|n| arguments.contains_key(n)));
            // The input witness describes the whole callback result. It
            // cannot identify the argument borrowed by a component of a
            // returned tuple, so those components each require owned storage.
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
            if self.calls.insert(value.span, required).is_some() {
                return false;
            }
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
        !self.calls.is_empty() || !self.later_reads.is_empty()
    }

    fn conditions(&self) -> impl Iterator<Item = &CallableResultCondition> {
        self.calls
            .values()
            .flatten()
            .chain(self.later_reads.values().map(|(_, site)| site))
            .map(|site| &site.condition)
    }
}

impl TypeChecker {
    pub(super) fn callable_result_forwarder(
        &self,
        function: &FunctionDecl,
    ) -> Option<CallableResultForwarder> {
        if self.in_impl_block
            || !verum_ast::source_signature::needs_checked_callable_results(function)
        {
            return None;
        }
        let value = Self::source_forwarding_expression(function)?;
        let ExprKind::Call { func, args, .. } = &value.kind else {
            return None;
        };
        if !matches!(unparen(func).kind, ExprKind::Path(_)) || args.len() > MAX_SOURCE_CALL_STEPS {
            return None;
        }
        let inputs = args
            .iter()
            .map(|arg| {
                u16::try_from(super::callable_properties::forwarded_parameter_index(
                    function, arg,
                )?)
                .ok()
            })
            .collect::<Option<List<_>>>()?;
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
        Some(CallableResultForwarder {
            function: function.span,
            call: value.span,
            callee: func.span,
            inputs,
            binders,
        })
    }

    pub(super) fn signature_callable_results(
        &self,
        function: &FunctionDecl,
        scheme: &crate::context::TypeScheme,
    ) -> crate::Result<List<crate::context::CallableResultRequirement>> {
        if !verum_ast::source_signature::needs_checked_callable_results(function) {
            return Ok(List::new());
        }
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
            // A forward reference sees the same conservative premises as the
            // body. Only a completely checked declaration publishes a header.
            conditions.extend(
                CaptureResultSites::for_function(function)
                    .conditions()
                    .cloned(),
            );
        }
        let mut required = List::new();
        for condition in conditions {
            let invalid = || TypeError::OtherWithCodeSpanned {
                code: "E312".into(),
                msg: "invalid captured callable result in this declaration's telescope".into(),
                span: function.span,
            };
            let Some(GenericParamKind::Type { name, .. }) = function
                .generics
                .get(usize::from(condition.parameter))
                .map(|p| &p.kind)
            else {
                return Err(invalid());
            };
            let subject = self
                .ctx
                .lookup_type(name.as_str())
                .filter(|ty| matches!(ty, Type::Var(_)))
                .cloned()
                .ok_or_else(invalid)?;
            if let Some(source) = &condition.source {
                let Type::Function { params, .. } = &scheme.ty else {
                    return Err(invalid());
                };
                let mut field = params
                    .get(usize::from(source.input))
                    .cloned()
                    .ok_or_else(invalid)?;
                for component in &source.fields {
                    field = self
                        .lookup_field_type(&field, component)
                        .ok_or_else(invalid)?;
                }
                let signature = match &field {
                    Type::Var(variable) => {
                        self.unifier.rigid_fn_bound_ref(*variable).or_else(|| {
                            scheme
                                .var_type_bounds
                                .get(variable)?
                                .iter()
                                .find(|ty| matches!(ty, Type::Function { .. }))
                        })
                    }
                    ty => Some(ty),
                };
                if !matches!(signature, Some(Type::Function { return_type, contexts, .. })
                    if self.types_equivalent(return_type,&subject) && contexts.as_ref().is_none_or(|cs|cs.is_empty()))
                {
                    return Err(invalid());
                }
            }
            required.push(crate::context::CallableResultRequirement { condition, subject });
        }
        Ok(required)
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
        operation: &Expr,
        args: &[Expr],
    ) {
        let required = self.required_callable_inputs(call, operation.span);
        let forwarding = self.may_forward_callable_inputs(call, operation.span);
        if required.is_empty() && !forwarding {
            return;
        }
        let mut observed = Set::new();
        for (index, argument) in args.iter().enumerate() {
            let Ok(input) = u16::try_from(index) else {
                break;
            };
            if forwarding || required.iter().any(|source| source.input == input) {
                for fields in self.independent_callable_fields(argument) {
                    let selection = CallableResultInput { input, fields };
                    if forwarding || required.contains(&selection) {
                        observed.insert(selection);
                    }
                }
            }
        }
        for site in [call, operation.span] {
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
        if self.protocol_dispatch_type_is_known(&subject)
            && (!self.carries_stored_loan(&subject)
                || !self.may_store_writable_reference(&subject)
                    && requirement.condition.source.as_ref().is_some_and(|source| {
                        self.source_type_registration
                            .independent_callable_inputs
                            .get(&site)
                            .is_some_and(|inputs| inputs.contains(source))
                    }))
        {
            return Ok(());
        }
        if let Some(forwarder) = &self.source_type_registration.callable_result_forwarder
            && (site == forwarder.callee || site == forwarder.call)
            && self
                .type_registry
                .callable_declaration(forwarder.callee)
                .or_else(|| self.type_registry.callable_declaration(forwarder.call))
                .is_some()
            && let Type::Var(variable) = &subject
            && let Some(&parameter) = forwarder.binders.get(variable)
        {
            let mut source = requirement.condition.source.clone();
            if let Some(source) = &mut source {
                source.input =
                    *forwarder
                        .inputs
                        .get(usize::from(source.input))
                        .ok_or_else(|| TypeError::OtherWithCodeSpanned {
                            code: "E312".into(),
                            msg: "missing forwarded input for the captured callable result".into(),
                            span: site,
                        })?;
            }
            self.type_registry.retain_callable_result(
                forwarder.function,
                CallableResultCondition { parameter, source },
            );
            return Ok(());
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
        result: &Type,
        origins: &mut List<crate::ty::RecordReceiver>,
    ) -> bool {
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
        let mut found = Set::new();
        let Ok(resolved) = self.unifier.try_apply(result, span) else {
            return false;
        };
        let mut types = List::from_single(&resolved);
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
        if found != expected {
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
