//! Infer a protocol's declaration arguments from an expected method result.
//!
//! The receiver alone may leave an implementation binder unsolved. A result
//! annotation can supply the missing argument. It cannot supply an associated
//! equality, authorize a conditional implementation, or select a protocol by name.
use super::{TypeChecker, associated_family_applications::checked_projection_parts};
use crate::{
    Result, TypeError,
    context::{GenericBinder, InstantiatedScheme},
    protocol::{ProtocolBound, ProtocolMethod, WhereClause},
    ty::{Type, TypeVar},
    unify::Unifier,
};
use std::sync::Arc;
use verum_ast::{Path, Span, method_dispatch::ReceiverKind};
use verum_common::{List, Map, Text};

pub(super) struct ResultSelectedMethod {
    pub protocol: Path,
    pub method: InstantiatedScheme,
    pub source: Option<(Text, Arc<verum_ast::decl::ImplDecl>, usize)>,
}

fn ground(value: &Type) -> bool {
    !value.has_value_inference()
        && !value.contains_type(|part| matches!(part, Type::Unknown | Type::Var(_)))
}

fn owners_from_result(
    declaration: &ProtocolMethod,
    receiver: &Type,
    expected: &Type,
    span: Span,
) -> Option<List<Type>> {
    let binders = &declaration.scope.as_ref()?.binders;
    if binders.owner.is_empty()
        || !binders.local.is_empty()
        || matches!(declaration.receiver_kind(), None | Some(ReceiverKind::None))
        || binders
            .owner
            .iter()
            .enumerate()
            .any(|(index, (position, binder))| {
                index != *position || !matches!(binder, GenericBinder::Type(_))
            })
    {
        return None;
    }
    let variables: List<_> = binders
        .owner
        .iter()
        .map(|_| Type::Var(TypeVar::fresh()))
        .collect();
    let applied = declaration.apply_owner(&variables, receiver).ok()?;
    let Type::Function {
        mut return_type, ..
    } = applied.ty
    else {
        return None;
    };
    // These private variables isolate projections from inference. An associated
    // output does not determine the argument of a potentially non-injective family.
    let mut pending = List::new();
    pending.push(return_type.as_mut());
    while let Some(part) = pending.pop() {
        if checked_projection_parts(part).is_some() {
            *part = Type::Var(TypeVar::fresh());
        } else {
            part.for_each_child_mut(|child| pending.push(child));
        }
    }
    let mut probe = Unifier::new();
    probe.unify(&return_type, expected, span).ok()?;
    variables
        .iter()
        .map(|variable| {
            let value = probe.try_apply(variable, span).ok()?;
            ground(&value).then_some(value)
        })
        .collect()
}

impl TypeChecker {
    /// Called only when ordinary dispatch has not already selected a member.
    /// The chosen instance rejoins that dispatch for operand checking,
    /// receiver permission, call evidence, and result validation.
    pub(super) fn select_by_method_result(
        &mut self,
        receiver: &Type,
        method: &Text,
        span: Span,
        premises: &[WhereClause],
        callables: &Map<TypeVar, Type>,
    ) -> Result<Option<ResultSelectedMethod>> {
        let Some((site, expected)) = &self.source_type_registration.expected_method_result else {
            return Ok(None);
        };
        if *site != span || !ground(receiver) {
            return Ok(None);
        }
        let expected = self.unifier.try_apply(expected, span)?;
        if !ground(&expected) || self.has_associated_projection(&expected) {
            return Ok(None);
        }
        let mut selected = None;
        let checker = self.protocol_checker.read();
        let environment = self
            .source_type_registration
            .proof_environment(premises, callables);
        for protocol in checker.all_protocols() {
            let Some(declaration) = protocol.methods.get(method) else {
                continue;
            };
            let Some(arguments) = owners_from_result(declaration, receiver, &expected, span) else {
                continue;
            };
            let path = Self::text_to_path(&protocol.name);
            let Some((implementation, _)) =
                checker.find_impl_for_instantiation(receiver, &path, &arguments)
            else {
                continue;
            };
            let source = checker.method_source_for_implementation(implementation, method);
            if source.is_none()
                && !implementation.methods.contains_key(method)
                && !declaration.has_default
            {
                continue;
            }
            let owner = ProtocolBound::positive(path.clone(), arguments.clone());
            let scheme = self.inherited_protocol_method_scheme(
                declaration,
                &arguments,
                receiver,
                &List::new(),
            )?;
            let mut instance = scheme.try_instantiate().map_err(TypeError::Other)?;
            let Type::Function { return_type, .. } = &mut instance.ty else {
                continue;
            };
            // Only the verified implementation can fill a projected result.
            // Retain its exact protocol arguments, including through nested carriers.
            let mut pending = List::new();
            pending.push(return_type.as_mut());
            let mut complete = true;
            while let Some(part) = pending.pop() {
                if let Some((subject, name, inputs)) = checked_projection_parts(part) {
                    if !checker.types_structurally_equal(subject, receiver) {
                        complete = false;
                        break;
                    }
                    let Some(family) = checker
                        .resolve_owned_associated_family_in(
                            subject,
                            &owner,
                            &name,
                            inputs,
                            environment,
                        )
                        .map_err(TypeError::Other)?
                    else {
                        complete = false;
                        break;
                    };
                    *part = family.result;
                } else {
                    part.for_each_child_mut(|child| pending.push(child));
                }
            }
            if !complete
                || !ground(return_type)
                || !checker.types_structurally_equal(return_type, &expected)
            {
                continue;
            }
            if selected.is_some() {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E405".into(),
                    msg: format!(
                        "ambiguous method '{method}' for '{receiver}' returning '{expected}'"
                    )
                    .into(),
                    span,
                });
            }
            selected = Some((
                owner,
                ResultSelectedMethod {
                    protocol: path,
                    method: instance,
                    source,
                },
            ));
        }
        drop(checker);
        let Some((owner, result)) = selected else {
            return Ok(None);
        };
        self.prove_associated_bounds(receiver, &[owner], premises, callables, span)?;
        Ok(Some(result))
    }
}
