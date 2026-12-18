//! Context can select a builtin's result type, but cannot supply the value
//! that introduces an indexed Glue. Check the inferred result once per body.
use super::super::{MAX_INFERENCE_DEPTH, TypeChecker, callable_properties::MAX_SOURCE_CALL_STEPS};
use crate::{Result, Type, TypeError};
use std::ops::ControlFlow::{Break, Continue};
use verum_ast::Span;
use verum_common::{List, Map, Text};

impl TypeChecker {
    pub(super) fn check_contextual_builtin_results(&mut self, start: usize) -> Result<()> {
        let mut unresolved = List::new();
        for &(slot, span) in self
            .source_type_registration
            .pending_contextual_results
            .iter()
            .skip(start)
        {
            let result = self.unifier.try_apply(&Type::Var(slot), span)?;
            if self.check_contextual_result(result, span)? {
                // A standalone statement can leave a local slot open. Its next
                // checked use may select the actual type in a later statement.
                unresolved.push((slot, span));
            }
        }
        self.source_type_registration
            .pending_contextual_results
            .truncate(start);
        self.source_type_registration
            .pending_contextual_results
            .extend(unresolved);
        Ok(())
    }

    fn check_contextual_result(&self, result: Type, span: Span) -> Result<bool> {
        let limit = || TypeError::InvalidCubicalDeclaration {
            message: "contextual builtin result exceeded the type traversal limit".into(),
            span,
        };
        let mut pending = List::from_single((result, 0u32));
        let mut visited: Map<Text, List<Type>> = Map::new();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let mut unresolved = false;
        while let Some((root, depth)) = pending.pop() {
            if depth > MAX_INFERENCE_DEPTH {
                return Err(limit());
            }
            let failure = root.find_type(|ty| {
                let Some(left) = remaining.checked_sub(1) else {
                    return Break(limit());
                };
                remaining = left;
                if Self::glue_signature(ty).is_some() {
                    return Break(TypeError::InvalidCubicalDeclaration {
                        message: "a contextual builtin result cannot supply a checked Glue witness"
                            .into(),
                        span,
                    });
                }
                match ty {
                    Type::Var(_) => unresolved = true,
                    // A proof over an existing value and an input supplied by
                    // the caller do not introduce the types they mention.
                    Type::PathType { .. }
                    | Type::Eq { .. }
                    | Type::Neutral(_)
                    | Type::Meta { .. } => return Continue(false),
                    Type::Function { return_type, .. } | Type::Pi { return_type, .. } => {
                        pending.push(((**return_type).clone(), depth + 1));
                        return Continue(false);
                    }
                    _ => {}
                }
                let Some((name, args)) = self.conversion_nominal_head(ty) else {
                    return Continue(true);
                };
                // A recursive declaration can grow its arguments at every
                // instantiation. Charge their size before cloning or expanding
                // them. An argument alone does not provide a stored witness.
                for arg in args {
                    if arg
                        .find_type(|_| {
                            let Some(left) = remaining.checked_sub(1) else {
                                return Break(());
                            };
                            remaining = left;
                            Continue(true)
                        })
                        .is_some()
                    {
                        return Break(limit());
                    }
                }
                let seen = visited.entry(name.clone()).or_default();
                if seen.contains(ty) {
                    return Continue(false);
                }
                seen.push(ty.clone());
                // Resolve the selected declaration, including records with no
                // generic parameters whose fields still contain indexed data.
                if let Some(target) = self.ctx.type_aliases.get(&name) {
                    pending.push((
                        self.substitute_with_params(name.as_str(), target, args),
                        depth + 1,
                    ));
                    return Continue(false);
                }
                if let Some(fields) = self.resolve_to_record_type(ty) {
                    pending.extend(fields.into_values().map(|field| (field, depth + 1)));
                    return Continue(false);
                }
                if self.unifier.declared_variant_template(&name).is_some() {
                    match self.expand_generic_to_variant(ty) {
                        Ok(variant @ Type::Variant(_)) => {
                            pending.push((variant, depth + 1));
                            return Continue(false);
                        }
                        Err(error) => return Break(error),
                        _ => {}
                    }
                }
                Continue(true)
            });
            if let Some(error) = failure {
                return Err(error);
            }
        }
        Ok(unresolved)
    }
}
