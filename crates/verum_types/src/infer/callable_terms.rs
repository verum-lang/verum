//! Value binders in first-class function types.
use super::TypeChecker;
use crate::{
    Result, Type, TypeError,
    ty::{NeutralHead, NeutralTerm},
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

impl TypeChecker {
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
        let owner: Text = format!("{}.fn@{}", self.current_module_path, span.start).into();
        let formation = (|| {
            let mut domains = List::with_capacity(params.len());
            let mut bound = verum_common::Set::new();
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
            Ok((domains, output))
        })();
        self.source_type_registration.term_parameters = previous;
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
        })
    }
}
