//! Value binders in first-class function types.
use super::TypeChecker;
use crate::{
    Result, Type, TypeError,
    ty::{EqTerm, NeutralHead, NeutralTerm},
};
use verum_ast::{Expr, Span, TypeKind};
use verum_common::{List, Map, Text};

fn named_slot(parameter: &verum_ast::Type) -> Option<(&verum_ast::Ident, &verum_ast::Type)> {
    match &parameter.kind {
        TypeKind::CallableInput { name, domain } => Some((name, domain)),
        _ => None,
    }
}

fn visit_terms(
    node: &mut Type,
    mut transform: impl FnMut(&mut NeutralTerm, usize) -> Result<Option<Type>>,
) -> Result<()> {
    let mut pending = List::from_single((node, 0usize));
    while let Some((node, depth)) = pending.pop() {
        if let Type::Neutral(term) = node
            && let Some(value) = transform(term, depth)?
        {
            *node = value;
            continue;
        }
        let depth = depth + usize::from(matches!(node, Type::Function { .. }));
        node.for_each_child_mut(|child| pending.push((child, depth)));
    }
    Ok(())
}

fn close_eq_term_params(root: &mut EqTerm, fn_depth: usize, names: &Map<Text, usize>) {
    const MAX_NODES: usize = 2048;

    enum Work<'a> {
        Visit(&'a mut EqTerm),
        PopShadow(Text),
    }

    let mut stack: List<Work<'_>> = List::from_single(Work::Visit(root));
    let mut shadowed: Map<Text, usize> = Map::new();
    let mut visited = 0usize;

    while let Some(step) = stack.pop() {
        match step {
            Work::PopShadow(param) => {
                if let Some(count) = shadowed.get_mut(&param) {
                    if *count <= 1 {
                        shadowed.remove(&param);
                    } else {
                        *count -= 1;
                    }
                }
            }
            Work::Visit(node) => {
                visited += 1;
                if visited > MAX_NODES {
                    continue;
                }
                match node {
                    EqTerm::Var(name) => {
                        if !shadowed.contains_key(name)
                            && let Some(&slot) = names.get(name)
                        {
                            *node = EqTerm::Param {
                                depth: fn_depth,
                                slot,
                            };
                        }
                    }
                    EqTerm::App { func, args } => {
                        for arg in args.iter_mut().rev() {
                            stack.push(Work::Visit(arg));
                        }
                        stack.push(Work::Visit(func));
                    }
                    EqTerm::Lambda { param, body } => {
                        *shadowed.entry(param.clone()).or_insert(0) += 1;
                        stack.push(Work::PopShadow(param.clone()));
                        stack.push(Work::Visit(body));
                    }
                    EqTerm::Proj { pair, .. } | EqTerm::Refl(pair) => {
                        stack.push(Work::Visit(pair));
                    }
                    EqTerm::J {
                        proof,
                        motive,
                        base,
                    } => {
                        stack.push(Work::Visit(base));
                        stack.push(Work::Visit(motive));
                        stack.push(Work::Visit(proof));
                    }
                    EqTerm::Const(_) | EqTerm::Type(_) | EqTerm::Param { .. } => {}
                }
            }
        }
    }
}

fn open_eq_term_params(
    root: &EqTerm,
    fn_depth: usize,
    shift_outer: bool,
    arg_for_slot: &mut impl FnMut(usize) -> Option<EqTerm>,
) -> EqTerm {
    const MAX_NODES: usize = 2048;

    enum Step<'a> {
        Visit(&'a EqTerm),
        RebuildApp { arg_count: usize },
        RebuildLambda { param: Text },
        RebuildProj { component: crate::ty::ProjComponent },
        RebuildRefl,
        RebuildJ,
    }

    let mut stack: List<Step<'_>> = List::from_single(Step::Visit(root));
    let mut out: List<EqTerm> = List::new();
    let mut visited = 0usize;

    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(node) => {
                visited += 1;
                if visited > MAX_NODES {
                    out.push(node.clone());
                    continue;
                }
                match node {
                    EqTerm::Param { depth, slot } => {
                        if *depth == fn_depth {
                            if let Some(replacement) = arg_for_slot(*slot) {
                                out.push(replacement);
                            } else {
                                out.push(node.clone());
                            }
                        } else if shift_outer && *depth > fn_depth {
                            out.push(EqTerm::Param {
                                depth: *depth - 1,
                                slot: *slot,
                            });
                        } else {
                            out.push(node.clone());
                        }
                    }
                    EqTerm::Var(_) | EqTerm::Const(_) | EqTerm::Type(_) => out.push(node.clone()),
                    EqTerm::App { func, args } => {
                        stack.push(Step::RebuildApp {
                            arg_count: args.len(),
                        });
                        for arg in args.iter().rev() {
                            stack.push(Step::Visit(arg));
                        }
                        stack.push(Step::Visit(func));
                    }
                    EqTerm::Lambda { param, body } => {
                        stack.push(Step::RebuildLambda {
                            param: param.clone(),
                        });
                        stack.push(Step::Visit(body));
                    }
                    EqTerm::Proj { pair, component } => {
                        stack.push(Step::RebuildProj {
                            component: *component,
                        });
                        stack.push(Step::Visit(pair));
                    }
                    EqTerm::Refl(inner) => {
                        stack.push(Step::RebuildRefl);
                        stack.push(Step::Visit(inner));
                    }
                    EqTerm::J {
                        proof,
                        motive,
                        base,
                    } => {
                        stack.push(Step::RebuildJ);
                        stack.push(Step::Visit(base));
                        stack.push(Step::Visit(motive));
                        stack.push(Step::Visit(proof));
                    }
                }
            }
            Step::RebuildApp { arg_count } => {
                let mut args = List::with_capacity(arg_count);
                for _ in 0..arg_count {
                    args.push(out.pop().unwrap_or_else(|| EqTerm::Var("_".into())));
                }
                args.reverse();
                let func = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                out.push(crate::expr_to_eqterm::simplify_eq_app(func, args));
            }
            Step::RebuildLambda { param } => {
                let body = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                out.push(EqTerm::Lambda {
                    param,
                    body: Box::new(body),
                });
            }
            Step::RebuildProj { component } => {
                let pair = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                out.push(EqTerm::Proj {
                    pair: Box::new(pair),
                    component,
                });
            }
            Step::RebuildRefl => {
                let inner = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                out.push(EqTerm::Refl(Box::new(inner)));
            }
            Step::RebuildJ => {
                let base = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                let motive = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                let proof = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                out.push(EqTerm::J {
                    proof: Box::new(proof),
                    motive: Box::new(motive),
                    base: Box::new(base),
                });
            }
        }
    }

    out.pop().unwrap_or_else(|| root.clone())
}

impl TypeChecker {
    /// Lower an AST expression to an `EqTerm` and expand any transparent
    /// immutable lexical `let` bindings currently in scope.
    pub(in crate::infer) fn expr_to_eq_term_in_scope(&self, expr: &Expr) -> EqTerm {
        // When `expr` names a type-parameter mirror or type path in expression
        // position (e.g. `sym(A, B, p)` where `p: HottPath<Type>(A, B)`),
        // lower it to `EqTerm::Type` to match type-level `HottPath<Type>(A, B)`.
        let mut inner = expr;
        while let verum_ast::ExprKind::Paren(p) = &inner.kind {
            inner = p;
        }
        if let verum_ast::ExprKind::Path(path) = &inner.kind
            && let Some(ident) = path.as_ident()
        {
            let name = ident.as_str();
            let is_type_expr = self.ctx.env.is_type_parameter_mirror(name)
                || (!self.ctx.env.is_bound_value(name)
                    && self.lookup_function_in_module(name).is_none());
            if is_type_expr
                && let Some(resolved) = self.ctx.lookup_type(name)
            {
                return EqTerm::Type(Box::new(self.unifier.apply(resolved)));
            }
        }
        let raw = crate::expr_to_eqterm::expr_to_eq_term(expr);
        if !self.ctx.env.has_eq_term_bindings() {
            return raw;
        }
        self.expand_eq_term_bindings(&raw)
    }

    /// Resolve a variable name against transparent lexical `let` bindings, or
    /// return `EqTerm::Var(name)` if no transparent alias is in scope.
    pub(in crate::infer) fn resolve_eq_term_var(&self, name: &Text) -> EqTerm {
        if let Some(bound) = self.ctx.env.lookup_eq_term_binding(name) {
            self.expand_eq_term_bindings(bound)
        } else {
            EqTerm::Var(name.clone())
        }
    }

    /// When projecting `obj.field_name` out of a dependent record whose field
    /// type mentions earlier sibling fields inside `Type::Eq` endpoints,
    /// substitute each earlier field `f` with `obj.f`.
    pub(in crate::infer) fn substitute_record_sibling_fields(
        &self,
        obj: &Expr,
        earlier: &[Text],
        mut resolved_ty: Type,
    ) -> Type {
        if earlier.is_empty() || !resolved_ty.contains_type(|t| matches!(t, Type::Eq { .. })) {
            return resolved_ty;
        }
        self.seen_eq_type.set(true);
        let obj_term = self.expr_to_eq_term_in_scope(obj);
        for prev in earlier {
            let field_term = EqTerm::App {
                func: Box::new(EqTerm::Var(Text::from(format!("field:{prev}")))),
                args: List::from_single(obj_term.clone()),
            };
            resolved_ty = self.substitute_term_in_type(&resolved_ty, prev, &field_term);
        }
        resolved_ty
    }

    fn expand_eq_term_bindings(&self, root: &EqTerm) -> EqTerm {
        const MAX_NODES: usize = 512;
        const MAX_DEPTH: usize = 4;

        enum Step<'a> {
            Visit(&'a EqTerm, usize),
            RebuildApp { arg_count: usize },
            RebuildLambda { param: Text },
            RebuildProj { component: crate::ty::ProjComponent },
            RebuildRefl,
            RebuildJ,
        }

        let mut stack: List<Step<'_>> = List::from_single(Step::Visit(root, 0));
        let mut out: List<EqTerm> = List::new();
        let mut shadowed: Map<Text, usize> = Map::new();
        let mut visited = 0usize;

        while let Some(step) = stack.pop() {
            match step {
                Step::Visit(node, depth) => {
                    visited += 1;
                    if visited > MAX_NODES {
                        out.push(node.clone());
                        continue;
                    }
                    match node {
                        EqTerm::Var(name) => {
                            if depth < MAX_DEPTH
                                && !shadowed.contains_key(name)
                                && let Some(bound) = self.ctx.env.lookup_eq_term_binding(name)
                            {
                                stack.push(Step::Visit(bound, depth + 1));
                            } else {
                                out.push(node.clone());
                            }
                        }
                        EqTerm::Const(_) | EqTerm::Type(_) | EqTerm::Param { .. } => {
                            out.push(node.clone())
                        }
                        EqTerm::App { func, args } => {
                            stack.push(Step::RebuildApp {
                                arg_count: args.len(),
                            });
                            for arg in args.iter().rev() {
                                stack.push(Step::Visit(arg, depth));
                            }
                            stack.push(Step::Visit(func, depth));
                        }
                        EqTerm::Lambda { param, body } => {
                            *shadowed.entry(param.clone()).or_insert(0) += 1;
                            stack.push(Step::RebuildLambda {
                                param: param.clone(),
                            });
                            stack.push(Step::Visit(body, depth));
                        }
                        EqTerm::Proj { pair, component } => {
                            stack.push(Step::RebuildProj {
                                component: *component,
                            });
                            stack.push(Step::Visit(pair, depth));
                        }
                        EqTerm::Refl(inner) => {
                            stack.push(Step::RebuildRefl);
                            stack.push(Step::Visit(inner, depth));
                        }
                        EqTerm::J {
                            proof,
                            motive,
                            base,
                        } => {
                            stack.push(Step::RebuildJ);
                            stack.push(Step::Visit(base, depth));
                            stack.push(Step::Visit(motive, depth));
                            stack.push(Step::Visit(proof, depth));
                        }
                    }
                }
                Step::RebuildApp { arg_count } => {
                    let mut args = List::with_capacity(arg_count);
                    for _ in 0..arg_count {
                        args.push(out.pop().unwrap_or_else(|| EqTerm::Var("_".into())));
                    }
                    args.reverse();
                    let func = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                    out.push(crate::expr_to_eqterm::simplify_eq_app(func, args));
                }
                Step::RebuildLambda { param } => {
                    if let Some(count) = shadowed.get_mut(&param) {
                        if *count <= 1 {
                            shadowed.remove(&param);
                        } else {
                            *count -= 1;
                        }
                    }
                    let body = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                    out.push(EqTerm::Lambda {
                        param,
                        body: Box::new(body),
                    });
                }
                Step::RebuildProj { component } => {
                    let pair = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                    out.push(EqTerm::Proj {
                        pair: Box::new(pair),
                        component,
                    });
                }
                Step::RebuildRefl => {
                    let inner = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                    out.push(EqTerm::Refl(Box::new(inner)));
                }
                Step::RebuildJ => {
                    let base = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                    let motive = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                    let proof = out.pop().unwrap_or_else(|| EqTerm::Var("_".into()));
                    out.push(EqTerm::J {
                        proof: Box::new(proof),
                        motive: Box::new(motive),
                        base: Box::new(base),
                    });
                }
            }
        }

        out.pop().unwrap_or_else(|| root.clone())
    }

    pub(in crate::infer) fn function_type_telescope(
        &mut self,
        params: &[verum_ast::Type],
        result: &verum_ast::Type,
        span: Span,
    ) -> Result<(List<Type>, Type)> {
        if !params.iter().any(|param| named_slot(param).is_some()) {
            let domains = params
                .iter()
                .map(|param| self.declared_type(param))
                .collect::<Result<_>>()?;
            return Ok((domains, self.declared_type(result)?));
        }
        let scope = self
            .source_type_registration
            .term_parameters
            .clone()
            .unwrap_or_default();
        let previous = self.source_type_registration.term_parameters.replace(scope);
        let lexical = self.source_type_registration.lexical_telescope;
        self.source_type_registration.lexical_telescope = lexical || previous.is_none();
        let owner: Text = format!("{}.fn@{}", self.current_module_path, span.start).into();
        let formation = (|| {
            let mut domains = List::with_capacity(params.len());
            let mut bound = verum_common::Set::new();
            let mut bound_slots = Map::<Text, usize>::new();
            for (slot, param) in params.iter().enumerate() {
                let kind = named_slot(param);
                let domain = self.declared_type(kind.map_or(param, |(_, ty)| ty))?;
                if let Some((name, _)) = kind {
                    if !bound.insert(name.name.clone()) {
                        return Err(TypeError::OtherWithCodeSpanned {
                            code: "E405".into(),
                            msg: format!("duplicate function type parameter `{name}`").into(),
                            span: name.span,
                        });
                    }
                    bound_slots.insert(name.name.clone(), slot);
                    self.source_type_registration
                        .term_parameters
                        .as_mut()
                        .unwrap()
                        .insert(
                            name.name.clone(),
                            Some(Type::Neutral(Box::new(NeutralTerm {
                                head: NeutralHead::Parameter {
                                    owner: owner.clone(),
                                    slot,
                                },
                                operands: List::new(),
                                sort: domain.clone(),
                            }))),
                        );
                }
                domains.push(domain);
            }
            let mut output = self.declared_type(result)?;
            Self::close_callable_parameters(&mut domains, &mut output, &owner)?;
            Self::close_callable_eq_parameters(&mut domains, &mut output, &bound_slots);
            Ok((domains, output))
        })();
        self.source_type_registration.term_parameters = previous;
        self.source_type_registration.lexical_telescope = lexical;
        formation
    }

    pub(in crate::infer) fn close_callable_parameters(
        domains: &mut [Type],
        output: &mut Type,
        owner: &Text,
    ) -> Result<()> {
        for ty in domains.iter_mut().chain(std::iter::once(output)) {
            visit_terms(ty, |term, depth| {
                if let NeutralHead::Parameter {
                    owner: declared,
                    slot,
                } = &term.head
                    && declared == owner
                {
                    term.head = NeutralHead::FunctionInput { depth, slot: *slot };
                }
                Ok(None)
            })?;
        }
        Ok(())
    }

    /// Close named parameter references inside `Type::Eq` endpoints into
    /// positional `EqTerm::Param { depth, slot }` binders.
    pub(in crate::infer) fn close_callable_eq_parameters(
        domains: &mut [Type],
        output: &mut Type,
        names: &Map<Text, usize>,
    ) {
        if names.is_empty() {
            return;
        }
        for ty in domains.iter_mut().chain(std::iter::once(output)) {
            let mut pending = List::from_single((ty, 0usize));
            while let Some((node, depth)) = pending.pop() {
                if let Type::Eq { lhs, rhs, .. } = node {
                    close_eq_term_params(lhs, depth, names);
                    close_eq_term_params(rhs, depth, names);
                }
                let depth = depth + usize::from(matches!(node, Type::Function { .. }));
                node.for_each_child_mut(|child| pending.push((child, depth)));
            }
        }
    }

    /// Open positional `EqTerm::Param` binders in a `Type::Function` using the
    /// caller's actual argument terms or closure parameter names.
    pub(in crate::infer) fn open_callable_eq_parameters(
        callable: &mut Type,
        shift_outer: bool,
        mut arg_for_slot: impl FnMut(usize) -> Option<EqTerm>,
    ) {
        let Type::Function {
            params,
            return_type,
            ..
        } = callable
        else {
            return;
        };
        for ty in params
            .iter_mut()
            .chain(std::iter::once(return_type.as_mut()))
        {
            let mut pending = List::from_single((ty, 0usize));
            while let Some((node, depth)) = pending.pop() {
                if let Type::Eq { lhs, rhs, .. } = node {
                    **lhs = open_eq_term_params(lhs, depth, shift_outer, &mut arg_for_slot);
                    **rhs = open_eq_term_params(rhs, depth, shift_outer, &mut arg_for_slot);
                }
                let depth = depth + usize::from(matches!(node, Type::Function { .. }));
                node.for_each_child_mut(|child| pending.push((child, depth)));
            }
        }
    }

    /// Open the exact callable under fresh rigid inputs when checking a
    /// closure, or under the caller's actual terms when applying it.
    pub(in crate::infer) fn open_callable_parameters(
        callable: &mut Type,
        mut input: impl FnMut(usize, &Type) -> Result<Type>,
    ) -> Result<()> {
        let Type::Function {
            params,
            return_type,
            ..
        } = callable
        else {
            return Ok(());
        };
        for ty in params
            .iter_mut()
            .chain(std::iter::once(return_type.as_mut()))
        {
            visit_terms(ty, |term, depth| {
                if let NeutralHead::FunctionInput { depth: level, slot } = term.head
                    && level == depth
                {
                    return input(slot, &term.sort).map(Some);
                }
                Ok(None)
            })?;
        }
        Ok(())
    }

    pub(in crate::infer) fn apply_function_term_arguments(
        &mut self,
        callable: &mut Type,
        args: &[Expr],
        span: Span,
    ) -> Result<()> {
        let mut cache = Map::<usize, Type>::new();
        Self::open_callable_parameters(callable, |slot, _| {
            if let Some(actual) = cache.get(&slot) {
                return Ok(actual.clone());
            }
            let arg = args
                .get(slot)
                .ok_or_else(|| TypeError::OtherWithCodeSpanned {
                    code: "E405".into(),
                    msg: "dependent callable input is missing".into(),
                    span,
                })?;
            let actual = self.index_expression(arg)?;
            cache.insert(slot, actual.clone());
            Ok(actual)
        })?;
        if callable.contains_type(|t| matches!(t, Type::Eq { .. })) {
            let arg_terms: List<EqTerm> = args
                .iter()
                .map(|arg| self.expr_to_eq_term_in_scope(arg))
                .collect();
            Self::open_callable_eq_parameters(callable, true, |slot| arg_terms.get(slot).cloned());
        }
        Ok(())
    }
}
