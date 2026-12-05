use super::*;
use crate::context::ConstructorIdentity;
use verum_ast::pattern::MatchArm;

fn receiver_match(function: &FunctionDecl) -> Option<&[MatchArm]> {
    let FunctionBody::Block(block) = function.body.as_ref()? else { return None };
    if !block.stmts.is_empty() { return None; }
    let ExprKind::Match { expr, arms } = &block.expr.as_ref()?.kind else { return None };
    is_receiver(expr).then_some(arms)
}

/// The arm may only read a constructor or apply one to its bindings. The
/// declaring checker verifies the identity of that constructor below.
fn constructor_parts(body: &Expr) -> Option<(Option<&Text>, &Text, &[Expr])> {
    fn name(value: &Expr) -> Option<&Text> {
        let ExprKind::Path(path) = &value.kind else { return None };
        Some(&path.as_ident()?.name)
    }
    Some(match &body.kind {
        ExprKind::Call { func, args, type_args } if type_args.is_empty() =>
            (None, name(func)?, args.as_slice()),
        ExprKind::MethodCall { receiver, method, args, type_args } if type_args.is_empty() =>
            (Some(name(receiver)?), &method.name, args.as_slice()),
        ExprKind::Path(_) => (None, name(body)?, &[]),
        ExprKind::Field { expr, field } => (Some(name(expr)?), &field.name, &[]),
        _ => return None,
    })
}

impl TypeChecker {
    pub(super) fn sum_reborrow_candidate(&self, receiver: &Type, result: &Type, function: &FunctionDecl) -> bool {
        function.generics.is_empty() && has_explicit_source_semantics(function)
            && matches!(function.params.as_slice(), [p] if matches!(p.kind, FunctionParamKind::SelfRefMut))
            && receiver_match(function).is_some()
            && self.conversion_nominal_head(receiver).zip(self.conversion_nominal_head(result))
                .is_some_and(|((source, _), (target, args))| source == target
                    && args.iter().any(|arg| matches!(arg, Type::Reference { mutable: true, .. }))
                    && self.source_type_registration.completed_declaration(&source)
                        .is_some_and(|declaration| declaration.body.is_variant()))
    }

    /// Each arm rebuilds its own tag with references to its in-place fields.
    /// No payload is moved or dropped, and the result still borrows the sum.
    pub(super) fn check_sum_reborrow(&self, receiver: &Type, function: &FunctionDecl, remaining: &mut usize) -> Option<()> {
        let (owner, _) = self.conversion_nominal_head(receiver)?;
        let TypeDeclBody::Variant(cases) = &self.source_type_registration.completed_declaration(&owner)?.body else { return None };
        let arms = receiver_match(function)?;
        *remaining = remaining.checked_sub(cases.len().checked_add(arms.len())?)?;
        if cases.len() != arms.len() || cases.is_empty() { return None; }
        let mut variants = Map::new();
        for case in cases {
            let arity = match &case.data {
                None => 0,
                Some(verum_ast::decl::VariantData::Tuple(parts)) => parts.len(),
                _ => return None,
            };
            if !case.generic_params.is_empty() || case.where_clause.is_some() || case.path_endpoints.is_some()
                || !case.attributes.is_empty() || variants.insert(case.name.name.clone(), arity).is_some() { return None; }
        }
        for arm in arms {
            if !arm.attributes.is_empty() || arm.guard.is_some() || arm.with_clause.is_some() { return None; }
            let PatternKind::Variant { path, data } = &arm.pattern.kind else { return None };
            let PathSegment::Name(tag) = path.segments.last()? else { return None };
            let arity = variants.remove(&tag.name)?;
            let fields = match data {
                Some(VariantPatternData::Tuple(parts)) => parts.as_slice(),
                None => &[],
                _ => return None,
            };
            let (qualifier, name, args) = constructor_parts(&arm.body)?;
            if name != &tag.name || fields.len() != arity || args.len() != arity { return None; }
            *remaining = remaining.checked_sub(arity)?;
            for (field, argument) in fields.iter().zip(args) {
                let PatternKind::Ident { name: binding, by_ref: true, mutable: true, subpattern: None } = &field.kind else { return None };
                let ExprKind::Path(path) = &argument.kind else { return None };
                if path.as_ident()?.name != binding.name || Some(&binding.name) == qualifier
                    || (qualifier.is_none() && name == &binding.name) { return None; }
            }
            if let Some(qualifier) = qualifier {
                if self.ctx.env.is_bound_value(qualifier) || self.declared_sum_key(qualifier).as_ref() != Some(&owner) { return None; }
            } else {
                let value = self.ctx.env.lookup(name)?.value_declaration.as_ref()?;
                if self.explicit_value_outranks_constructor(name) || value.name != *name
                    || !matches!(&value.constructor, Some(ConstructorIdentity::Case(key)) if key == &owner) { return None; }
            }
            if self.type_registry.callable_declaration(arm.body.span).is_some() { return None; }
        }
        Some(())
    }
}
