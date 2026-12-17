//! Ordered, value-indexed tuple slots; ordinal identity survives alpha-renaming.
use super::{ApplicationForm, InferResult, TypeChecker};
use crate::context::TypeScheme;
use crate::{
    Result, Type, TypeError,
    ty::{NeutralHead, NeutralTerm},
};
use verum_ast::{Expr, Span, TypeKind};
use verum_ast::{Pattern, PatternKind};
use verum_common::{List, Map, Set, Text};

fn invalid(span: Span, message: &str) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E405".into(),
        msg: message.into(),
        span,
    }
}

fn value(head: NeutralHead, operands: List<Type>, sort: Type) -> Type {
    Type::Neutral(Box::new(NeutralTerm {
        head,
        operands,
        sort,
    }))
}

fn visit(
    node: &mut Type,
    mut rewrite: impl FnMut(&mut NeutralTerm, usize) -> Result<Option<Type>>,
) -> Result<()> {
    let mut pending = List::from_single((node, 0usize));
    while let Some((node, depth)) = pending.pop() {
        if let Type::Neutral(term) = node
            && let Some(replacement) = rewrite(term, depth)?
        {
            *node = replacement;
            continue;
        }
        let depth = depth + usize::from(matches!(node, Type::Tuple(_)));
        node.for_each_child_mut(|child| pending.push((child, depth)));
    }
    Ok(())
}

fn open(domain: &Type, mut input: impl FnMut(usize) -> Result<Type>) -> Result<Type> {
    let mut domain = domain.clone();
    visit(&mut domain, |term, depth| {
        if let NeutralHead::TupleInput {
            depth: binder,
            slot,
        } = term.head
            && binder == depth
        {
            return input(slot).map(Some);
        }
        Ok(None)
    })?;
    Ok(domain)
}

fn bounded_copy(ty: &Type, budget: &mut usize, span: Span) -> Result<Type> {
    use std::ops::ControlFlow;
    if ty
        .find_type(|_| match budget.checked_sub(1) {
            Some(next) => {
                *budget = next;
                ControlFlow::Continue(true)
            }
            None => ControlFlow::Break(()),
        })
        .is_some()
    {
        return Err(invalid(
            span,
            "dependent tuple projection exceeds its structural limit",
        ));
    }
    Ok(ty.clone())
}

impl TypeChecker {
    pub(in crate::infer) fn tuple_telescope(
        &mut self,
        types: &[verum_ast::Type],
        form: ApplicationForm,
    ) -> Result<Type> {
        if !types.iter().any(|t| {
            matches!(
                &t.kind,
                TypeKind::CallableInput { .. } | TypeKind::Refined { .. }
            )
        }) {
            return types
                .iter()
                .map(|t| self.ast_to_type_with_form(t, form))
                .collect::<Result<_>>()
                .map(Type::tuple);
        }
        let inherited = self
            .source_type_registration
            .term_parameters
            .clone()
            .unwrap_or_default();
        let prior = self
            .source_type_registration
            .term_parameters
            .replace(inherited);
        let prior_predicates = self.source_type_registration.tuple_predicate_inputs.clone();
        // Source locations may coincide in independently produced declarations.
        // This temporary identity disappears when the tuple is closed below.
        let owner: Text = format!("tuple#{}", crate::ty::TypeVar::fresh().id()).into();
        let result = (|| {
            let mut domains = List::with_capacity(types.len());
            let mut bound = Set::new();
            for (slot, source) in types.iter().enumerate() {
                let TypeKind::CallableInput { name, domain } = &source.kind else {
                    domains.push(self.ast_to_type_with_form(source, form)?);
                    if let TypeKind::Refined { predicate, .. } = &source.kind
                        && let Some(name) = &predicate.binding
                        && self.index_binding(name.as_str()).is_none()
                        && self.ctx.env.lookup(name.as_str()).is_none()
                    {
                        self.source_type_registration
                            .tuple_predicate_inputs
                            .entry(name.name.clone())
                            .or_insert(None);
                    }
                    continue;
                };
                let domain = self.ast_to_type_with_form(domain, form)?;
                if !bound.insert(name.name.clone()) {
                    return Err(invalid(name.span, "duplicate tuple component binding"));
                }
                let parameter = value(
                    NeutralHead::Parameter {
                        owner: owner.clone(),
                        slot,
                    },
                    List::new(),
                    domain.clone(),
                );
                self.source_type_registration
                    .tuple_predicate_inputs
                    .insert(name.name.clone(), Some(parameter.clone()));
                self.source_type_registration
                    .term_parameters
                    .as_mut()
                    .unwrap()
                    .insert(name.name.clone(), Some(parameter));
                domains.push(domain);
            }
            for domain in &mut domains {
                visit(domain, |term, depth| {
                    if let NeutralHead::Parameter {
                        owner: source,
                        slot,
                    } = &term.head
                        && source == &owner
                    {
                        term.head = NeutralHead::TupleInput { depth, slot: *slot };
                    }
                    Ok(None)
                })?;
            }
            Ok(Type::tuple(domains))
        })();
        self.source_type_registration.term_parameters = prior;
        self.source_type_registration.tuple_predicate_inputs = prior_predicates;
        result
    }

    pub(in crate::infer) fn check_tuple_refinement_scope(
        &self,
        predicate: &verum_ast::ty::RefinementPredicate,
    ) -> Result<()> {
        use verum_ast::visitor::{Visitor, walk_expr};
        if self
            .source_type_registration
            .tuple_predicate_inputs
            .is_empty()
        {
            return Ok(());
        }
        struct Names<'a> {
            checker: &'a TypeChecker,
            binder: Option<&'a str>,
            found: Option<TypeError>,
            depth: usize,
            budget: usize,
        }
        impl Visitor for Names<'_> {
            fn visit_expr(&mut self, expression: &Expr) {
                if self.found.is_some() {
                    return;
                }
                if self.depth == 48 || self.budget == 0 {
                    self.found = Some(invalid(
                        expression.span,
                        "tuple refinement exceeds its structural limit",
                    ));
                    return;
                }
                self.budget -= 1;
                if let verum_ast::ExprKind::Path(path) = &expression.kind
                    && let Some(name) = path.as_ident()
                    && self.binder != Some(name.as_str())
                    && !matches!(name.as_str(), "it" | "self" | "result")
                    && let Some(binding) = self
                        .checker
                        .source_type_registration
                        .tuple_predicate_inputs
                        .get(&name.name)
                {
                    let reason = match binding {
                        Some(term)
                            if self.checker.index_binding(name.as_str()).as_ref() == Some(term) =>
                        {
                            Some(
                                "a tuple component in a refinement predicate requires a checked dependent predicate",
                            )
                        }
                        None if self.checker.index_binding(name.as_str()).is_none()
                            && self.checker.ctx.env.lookup(name.as_str()).is_none() =>
                        {
                            Some("a refinement binder is local to its own tuple component")
                        }
                        _ => None,
                    };
                    if let Some(reason) = reason {
                        self.found = Some(invalid(expression.span, reason));
                        return;
                    }
                }
                self.depth += 1;
                walk_expr(self, expression);
                self.depth -= 1;
            }
        }
        let mut names = Names {
            checker: self,
            binder: predicate.binding.as_ref().map(|name| name.as_str()),
            found: None,
            depth: 0,
            budget: 4096,
        };
        names.visit_expr(&predicate.expr);
        names.found.map_or(Ok(()), Err)
    }

    pub(in crate::infer) fn tuple_domain_has_inputs(domain: &Type) -> bool {
        domain.contains_tuple_input(None)
    }

    pub(in crate::infer) fn check_tuple_field_write(
        domains: &[Type],
        slot: usize,
        span: Span,
    ) -> Result<()> {
        if domains
            .iter()
            .skip(slot + 1)
            .any(|domain| domain.contains_tuple_input(Some(slot)))
        {
            return Err(invalid(
                span,
                "later tuple component depends on this value; replace the complete tuple",
            ));
        }
        Ok(())
    }

    pub(in crate::infer) fn check_dependent_tuple(
        &mut self,
        members: &[Expr],
        domains: &[Type],
        span: Span,
    ) -> Result<InferResult> {
        if members.len() != domains.len() {
            return Err(invalid(span, "tuple has the wrong number of components"));
        }
        let mut keys = Map::<usize, Type>::new();
        let mut result = InferResult::new(Type::tuple(domains.iter().cloned().collect()));
        for (slot, (expr, domain)) in members.iter().zip(domains).enumerate() {
            let expected = open(domain, |index| {
                if index >= slot {
                    return Err(invalid(span, "tuple component depends on a later input"));
                }
                if let Some(key) = keys.get(&index) {
                    return Ok(key.clone());
                }
                let key = self.index_expression(&members[index])?;
                keys.insert(index, key.clone());
                Ok(key)
            })?;
            result.vcs.extend(self.check_expr(expr, &expected)?.vcs);
        }
        Ok(result)
    }

    pub(in crate::infer) fn tuple_index_term(
        &self,
        receiver: Type,
        slot: usize,
        span: Span,
    ) -> Result<Type> {
        if let Type::Neutral(term) = &receiver
            && term.head == NeutralHead::TupleValue
        {
            return term
                .operands
                .get(slot)
                .cloned()
                .ok_or_else(|| invalid(span, "tuple projection is out of range"));
        }
        let Type::Tuple(domains) = self.projection_carrier(&receiver.type_of(), span)?.ty else {
            return Err(invalid(span, "numeric index requires a tuple"));
        };
        if slot >= domains.len() {
            return Err(invalid(span, "tuple projection is out of range"));
        }
        let mut types = List::<Type>::with_capacity(slot + 1);
        let mut budget = 4096usize;
        for domain in domains.iter().take(slot + 1) {
            let sort = open(domain, |input| {
                let ty = types
                    .get(input)
                    .ok_or_else(|| invalid(span, "tuple component depends on a later input"))?;
                Ok(value(
                    NeutralHead::TupleProjection(input),
                    List::from_single(bounded_copy(&receiver, &mut budget, span)?),
                    bounded_copy(ty, &mut budget, span)?,
                ))
            })?;
            types.push(sort);
        }
        Ok(value(
            NeutralHead::TupleProjection(slot),
            List::from_single(receiver),
            types.pop().unwrap(),
        ))
    }

    pub(in crate::infer) fn with_tuple_pattern_receiver<R>(
        &mut self,
        pattern: &Pattern,
        receiver: Option<Type>,
        work: impl FnOnce(&mut Self) -> Result<R>,
    ) -> Result<R> {
        let prior = std::mem::replace(
            &mut self.source_type_registration.tuple_pattern_receiver,
            receiver.map(|value| (pattern.span, value)),
        );
        let result = work(self);
        self.source_type_registration.tuple_pattern_receiver = prior;
        result
    }

    pub(in crate::infer) fn bind_pattern_from_value(
        &mut self,
        pattern: &Pattern,
        scheme: TypeScheme,
        source: &Expr,
    ) -> Result<()> {
        if !matches!(pattern.kind, PatternKind::Tuple(_)) || !scheme.ty.contains_type(|part| matches!(part, Type::Neutral(term) if matches!(term.head, NeutralHead::TupleInput {..}))) {
            return self.bind_pattern_scheme(pattern, scheme);
        }
        let receiver = self.index_expression(source).ok();
        self.with_tuple_pattern_receiver(pattern, receiver, |checker| {
            checker.bind_pattern_scheme(pattern, scheme)
        })
    }

    pub(in crate::infer) fn tuple_pattern_receiver(
        &self,
        domains: &[Type],
        span: Span,
    ) -> Option<Type> {
        if !domains.iter().any(Self::tuple_domain_has_inputs) {
            return None;
        }
        if let Some((source_span, receiver)) = &self.source_type_registration.tuple_pattern_receiver
            && *source_span == span
        {
            return Some(receiver.clone());
        }
        Some(value(
            NeutralHead::TuplePattern(crate::ty::TypeVar::fresh()),
            List::new(),
            Type::tuple(domains.iter().cloned().collect()),
        ))
    }

    /// A tuple literal can inhabit a dependent domain once its earlier, actual
    /// components have been substituted in the remaining component types.
    pub(in crate::infer) fn accepts_index_argument(
        &self,
        actual: &Type,
        expected: &Type,
        span: Span,
    ) -> Result<bool> {
        let mut work = List::from_single((actual, expected.clone()));
        let mut budget = 4096usize;
        while let Some((actual, domain)) = work.pop() {
            if self.types_equivalent(&actual.type_of(), &domain) {
                continue;
            }
            let (Type::Neutral(tuple), Type::Tuple(domains)) = (actual, domain) else {
                return Ok(false);
            };
            if tuple.head != NeutralHead::TupleValue || tuple.operands.len() != domains.len() {
                return Ok(false);
            }
            for (slot, (member, domain)) in tuple.operands.iter().zip(&domains).enumerate() {
                let expected = open(domain, |input| {
                    if input >= slot {
                        return Err(invalid(span, "tuple component depends on a later input"));
                    }
                    bounded_copy(&tuple.operands[input], &mut budget, span)
                })?;
                work.push((member, expected));
            }
        }
        Ok(true)
    }
}
