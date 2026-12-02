//! Verify the supplied receiver and operations before making a context available.
use super::TypeChecker;
use crate::context::TypeScheme;
use crate::{Result, Type, TypeError};
use verum_ast::Span;
use verum_common::{List, Text};

impl TypeChecker {
    pub(super) fn check_context_provider(
        &mut self,
        context: &Text,
        ty: &Type,
        span: Span,
    ) -> Result<()> {
        use crate::protocol::{ProtocolBound, WhereClause};
        let provider = self.unifier.apply(ty);
        if let Some(identity) = self.context_protocol_binding(context).cloned() {
            let protocol = Self::text_to_path(&identity);
            let args = self.protocol_application_arguments(&protocol, &[], Some(&provider))?;
            return self.prove_protocol_application_requirements(
                List::from_single(WhereClause {
                    ty: provider,
                    bounds: List::from_single(ProtocolBound::positive(protocol, args)),
                }),
                span,
            );
        }
        let Some(declaration) = self.context_declarations.get(context).cloned() else {
            // Name admission, including unknown contexts, belongs to provide_context.
            return Ok(());
        };
        self.lazy_load_receiver_methods(&provider);
        let mut methods = List::new();
        for method in &declaration.methods {
            let missing = || TypeError::OtherWithCodeSpanned {
                code: "E405".into(),
                span,
                msg: format!(
                    "provider `{provider}` does not implement context `{context}` method `{}`",
                    method.name
                )
                .into(),
            };
            // A provider may lend a receiver through ordinary or checked references.
            // Only a mutable path can supply a mutable operation. Prefer a method
            // declared for the reference itself before following its referent.
            use verum_ast::method_dispatch::ReceiverKind;
            let permission = ReceiverKind::from_declaration(method);
            let mut target = &provider;
            let scheme = loop {
                let candidate = {
                    let methods = self.inherent_methods.read();
                    self.inherent_method_owners(target)
                        .iter()
                        .find_map(|owner| {
                            let scheme = methods.get(owner)?.get(&method.name.name)?;
                            (scheme.declared_inherent
                                && self.inherent_receiver_allows(target, scheme))
                            .then(|| scheme.clone())
                        })
                };
                if let Some(candidate) = candidate {
                    break candidate;
                }
                target = match target {
                    Type::Reference { inner, mutable }
                    | Type::CheckedReference { inner, mutable }
                        if matches!(permission, ReceiverKind::None | ReceiverKind::SelfRef)
                            || permission == ReceiverKind::SelfMut && *mutable =>
                    {
                        inner
                    }
                    _ => return Err(missing()),
                };
            };
            self.check_source_method_visibility(target, &method.name.name, span)?;
            let (owner, source) = scheme.callable_source.as_ref().ok_or_else(missing)?;
            let receiver = method
                .params
                .first()
                .and_then(|param| param.kind.receiver_type_spelling())
                .unwrap_or("&Self");
            let actual_receiver = source
                .params
                .first()
                .and_then(|param| param.kind.receiver_type_spelling());
            if actual_receiver != Some(receiver)
                || source.is_unsafe && !method.is_unsafe
                || source.is_async != method.is_async
                || source.is_variadic != method.is_variadic
                || source.extern_abi != method.extern_abi
                || source.is_meta != method.is_meta
            {
                return Err(missing());
            }
            let required = self
                .context_method_scheme(context, &declaration, method)?
                .try_instantiate()
                .map_err(|message| TypeError::UniverseBinding { message, span })?;
            let mut scheme = scheme.clone();
            // Inherent dispatch stores DI separately from its argument/result carrier.
            if !source.contexts.is_empty() {
                let requirements = self.with_source_signature_scope(owner, |checker| {
                    checker.resolve_declared_callable_contexts(&source.contexts, span)
                })?;
                if let Type::Function { contexts, .. } = &mut scheme.ty {
                    *contexts = Some(crate::di::requirement::ContextExpr::Concrete(requirements));
                }
            }
            self.check_provider_method_scheme(target, &scheme, &required, span)?;
            methods.push(verum_ast::stmt::ContextMethodSelection {
                member: method.name.name.clone(), owner: owner.clone(), span: source.span,
            });
        }
        self.type_registry.register_context_provider(span, crate::type_registry::StructuralContextProvider {
            context: self.context_checker.context_identity(context).into(),
            receiver: self.unifier.apply(&provider),
            methods,
        });
        Ok(())
    }

    fn check_provider_method_scheme(
        &mut self,
        provider: &Type,
        scheme: &TypeScheme,
        required: &crate::context::InstantiatedScheme,
        span: Span,
    ) -> Result<()> {
        use crate::context::GenericBinder;
        use crate::protocol::WhereClause;

        let mismatch = || TypeError::Mismatch {
            expected: required.ty.diagnostic_text(),
            actual: scheme.ty.diagnostic_text(),
            span,
        };
        let snapshot = self.unifier.rigid_snapshot();
        let subst = self.unifier.save_substitution();
        let protocols = self.source_type_registration.projection_assumptions.len();
        let callables = self.source_type_registration.callable_assumptions.len();
        let equations = self.source_type_registration.type_equalities.len();
        self.unifier
            .enter_rigid_scope(required.fresh_vars.iter().map(|v| {
                (
                    *v,
                    "context method parameter".into(),
                    false,
                    required
                        .type_bounds
                        .get(v)
                        .and_then(|bounds| bounds.first())
                        .cloned(),
                )
            }));
        self.source_type_registration
            .projection_assumptions
            .extend(required.where_clauses.iter().cloned());
        self.source_type_registration.projection_assumptions.extend(
            required
                .protocol_bounds
                .iter()
                .map(|(var, bounds)| WhereClause {
                    ty: Type::Var(*var),
                    bounds: bounds.clone(),
                }),
        );
        for (var, bounds) in &required.type_bounds {
            self.source_type_registration
                .callable_assumptions
                .extend(bounds.iter().map(|bound| (Type::Var(*var), bound.clone())));
        }
        self.source_type_registration
            .type_equalities
            .extend(required.type_equalities.iter().cloned());
        let result = self.with_value_obligation_scope(true, |checker| {
            let actual = checker.instantiate_value_instance(scheme, span)?;
            let pattern = actual.impl_self_type.as_ref().ok_or_else(mismatch)?;
            let receiver =
                crate::protocol::inherent_receiver_view(pattern, provider, actual.receiver_kind);
            checker.unifier.unify(pattern, receiver.as_ref(), span)?;
            let actual_vars = actual.explicit_method_vars.as_deref().unwrap_or(&[]);
            let required_vars = required.explicit_method_vars.as_deref().unwrap_or(&[]);
            if actual_vars.len() != required_vars.len() {
                return Err(mismatch());
            }
            for (actual, required) in actual_vars.iter().zip(required_vars) {
                match (actual, required) {
                    (Some(GenericBinder::Type(a)), Some(GenericBinder::Type(r))) => {
                        checker
                            .unifier
                            .unify(&Type::Var(*a), &Type::Var(*r), span)?;
                    }
                    (Some(GenericBinder::ErasedLifetime), Some(GenericBinder::ErasedLifetime)) => {}
                    _ => return Err(mismatch()),
                }
            }

            let actual_ty = checker.unifier.try_apply(&actual.ty, span)?;
            checker.check_callable_header(&actual_ty, &required.ty, span)?;
            let (
                Type::Function {
                    params,
                    return_type,
                    ..
                },
                Type::Function {
                    params: wanted,
                    return_type: output,
                    ..
                },
            ) = (&actual_ty, &required.ty)
            else {
                return Err(mismatch());
            };
            {
                let registry = checker.protocol_checker.read();
                if params.len() != wanted.len()
                    || !registry.types_structurally_equal(return_type, output)
                    || !params
                        .iter()
                        .zip(wanted)
                        .all(|(a, b)| registry.types_structurally_equal(a, b))
                {
                    return Err(TypeError::Mismatch {
                        expected: required.ty.diagnostic_text(),
                        actual: actual_ty.diagnostic_text(),
                        span,
                    });
                }
            }
            let mut goals: List<_> = actual
                .where_clauses
                .iter()
                .map(|clause| WhereClause {
                    ty: checker.unifier.apply(&clause.ty),
                    bounds: clause
                        .bounds
                        .iter()
                        .map(|b| b.map_types(|ty| checker.unifier.apply(ty)))
                        .collect(),
                })
                .collect();
            goals.extend(actual.protocol_bounds.iter().map(|(var, bounds)| {
                WhereClause {
                    ty: checker.unifier.apply(&Type::Var(*var)),
                    bounds: bounds
                        .iter()
                        .map(|b| b.map_types(|ty| checker.unifier.apply(ty)))
                        .collect(),
                }
            }));
            checker.prove_protocol_application_requirements(goals, span)
        });
        self.source_type_registration
            .projection_assumptions
            .truncate(protocols);
        self.source_type_registration
            .callable_assumptions
            .truncate(callables);
        self.source_type_registration
            .type_equalities
            .truncate(equations);
        self.unifier.restore_substitution(subst);
        self.unifier.exit_rigid_scope(snapshot);
        result
    }
}
