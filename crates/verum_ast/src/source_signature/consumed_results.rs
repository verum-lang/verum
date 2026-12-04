use crate::decl::{FunctionDecl, FunctionParamKind};
use crate::ty::{
    ConsumedResultCondition, ConsumedResultSubject, GenericParamKind, WhereClause, WherePredicate,
    WherePredicateKind,
};
use crate::{Type, TypeKind};
use verum_common::{List, Set};

pub fn checked_consumed_results(function: &FunctionDecl) -> Option<&[ConsumedResultCondition]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::ConsumedResults(conditions) | WherePredicateKind::ConsumedReceiverResults(conditions) => Some(conditions.as_slice()),
            _ => None,
        })
}

pub(super) enum ConsumingInput {
    Parameter,
    Nominal,
}

/// A positive protocol parameter can occur directly at the call or inside
/// an owned nominal argument. In either case its selected consuming method
/// may affect storage even when the caller returns a scalar.
pub(super) fn consuming_input(function: &FunctionDecl) -> Option<ConsumingInput> {
    if function.is_method() || function.extern_abi.is_some() || function.generics.is_empty() {
        return None;
    }
    let parameters = protocol_type_parameters(function);
    if parameters.is_empty() {
        return None;
    }
    let inputs = function.params.iter().filter_map(|parameter| match &parameter.kind {
        FunctionParamKind::Regular { ty, .. } => Some(ty),
        _ => None,
    });
    if inputs.clone().any(|ty| names_parameter(ty, &parameters)) {
        Some(ConsumingInput::Parameter)
    } else {
        contains_nominal_parameter(inputs, &parameters).then_some(ConsumingInput::Nominal)
    }
}

pub fn has_consuming_input(function: &FunctionDecl) -> bool {
    consuming_input(function).is_some()
}

/// A consumed value can be supplied as a bare protocol parameter or owned
/// inside a nominal application. Either declaration can depend on the
/// implementation chosen by its caller.
pub fn needs_checked_consumed_results(function: &FunctionDecl) -> bool {
    if function.is_method() || function.extern_abi.is_some() || function.generics.is_empty() {
        return false;
    }
    if has_consuming_input(function) {
        return true;
    }
    let Some(output) = function.return_type.as_ref() else {
        return false;
    };
    if matches!(
        output.kind,
        TypeKind::Unit
            | TypeKind::Never
            | TypeKind::Bool
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::Char
            | TypeKind::Text
    ) {
        return false;
    }
    let parameters: Set<_> = function
        .generics
        .iter()
        .filter_map(|binder| {
            if let GenericParamKind::Type { name, .. } = &binder.kind {
                Some(name.as_str())
            } else {
                None
            }
        })
        .collect();
    if parameters.is_empty() {
        return false;
    }
    let is_parameter = |ty: &Type| names_parameter(ty, &parameters);
    let inputs = function
        .params
        .iter()
        .filter_map(|parameter| match &parameter.kind {
            FunctionParamKind::Regular { ty, .. } => Some(ty),
            _ => None,
        });
    if super::needs_checked_receiver_results(function) && inputs.clone().any(is_parameter) {
        return true;
    }
    contains_nominal_parameter(inputs, &parameters)
}

/// Generic type parameters with a named positive protocol bound, including
/// bounds introduced in the declaration's where clause.
pub fn protocol_type_parameters(function: &FunctionDecl) -> Set<&str> {
    use crate::ty::{TypeBound, TypeBoundKind};
    let has_protocol = |bounds: &[TypeBound]| bounds.iter().any(|bound| {
        matches!(&bound.kind, TypeBoundKind::Protocol(_) | TypeBoundKind::GenericProtocol(_))
    });
    let constraints: Set<_> = function.generic_where_clause.iter()
        .flat_map(|clause| &clause.predicates)
        .filter_map(|predicate| {
            let WherePredicateKind::Type { ty, bounds } = &predicate.kind else { return None };
            let TypeKind::Path(path) = &ty.kind else { return None };
            has_protocol(bounds).then_some(path.as_ident()?.as_str())
        }).collect();
    function.generics.iter().filter_map(|generic| {
        let GenericParamKind::Type { name, bounds, .. } = &generic.kind else { return None };
        (has_protocol(bounds) || constraints.contains(&name.as_str())).then_some(name.as_str())
    }).collect()
}

/// A free function can remove a value from an exclusive slot and consume it
/// through a protocol selected by the caller. A scalar result can still leave
/// the updated value in that slot.
pub fn needs_checked_slot_applications(function: &FunctionDecl) -> bool {
    if function.is_method() || function.extern_abi.is_some() || function.generics.is_empty()
        || function.is_async || function.is_generator || function.is_unsafe || function.is_variadic
    {
        return false;
    }
    let slots = function.params.iter().filter_map(|parameter| {
        let FunctionParamKind::Regular { ty, .. } = &parameter.kind else { return None };
        let TypeKind::Reference { mutable: true, inner } = &ty.kind else { return None };
        matches!(inner.kind, TypeKind::Generic { .. }).then_some(inner.as_ref())
    });
    if slots.clone().next().is_none() {
        return false;
    }
    let parameters = protocol_type_parameters(function);
    !parameters.is_empty() && contains_nominal_parameter(slots, &parameters)
}

fn names_parameter(ty: &Type, parameters: &Set<&str>) -> bool {
    matches!(&ty.kind, TypeKind::Path(path)
        if path.as_ident().is_some_and(|name| parameters.contains(&name.as_str())))
}

/// Follow owned arguments of nested nominal applications. A reference,
/// projection or function argument belongs to a different source.
fn contains_nominal_parameter<'a>(
    inputs: impl Iterator<Item = &'a Type>,
    parameters: &Set<&str>,
) -> bool {
    visit_nominal_arguments(inputs, |name| parameters.contains(&name)).unwrap_or(true)
}

/// Visit names under owned nominal applications. A caller can stop at its
/// first match. An exhausted traversal budget leaves the outcome unknown.
pub(super) fn visit_nominal_arguments<'a>(
    inputs: impl Iterator<Item = &'a Type>,
    mut found: impl FnMut(&'a str) -> bool,
) -> Option<bool> {
    use crate::ty::GenericArg;
    let mut pending = List::new();
    let mut remaining = super::MAX_NODES;
    for input in inputs {
        if !matches!(input.kind, TypeKind::Generic { .. }) {
            continue;
        }
        pending.push(input);
        while let Some(ty) = pending.pop() {
            remaining = remaining.checked_sub(1)?;
            if let TypeKind::Path(path) = &ty.kind && let Some(name) = path.as_ident() && found(name.as_str()) {
                return Some(true);
            }
            if let TypeKind::Generic { args, .. } = &ty.kind {
                if args.len() > remaining.saturating_sub(pending.len()) {
                    return None;
                }
                pending.extend(args.iter().filter_map(|arg| match arg {
                    GenericArg::Type(inner) => Some(inner),
                    _ => None,
                }));
            }
        }
    }
    Some(false)
}

pub fn needs_checked_consumed_default(function: &FunctionDecl) -> bool {
    let Some((receiver, arguments)) = function.params.split_first() else { return false };
    if !matches!(receiver.kind, FunctionParamKind::SelfValue | FunctionParamKind::SelfValueMut) {
        return false;
    }
    // A generic value operand has the same lifetime boundary as a move into
    // an ordinary function. Any loan it carries is still tracked at the call.
    let values = if arguments.is_empty() {
        function.generics.is_empty() || !super::result_mutator_parameters(function).is_empty()
    } else {
        function.generics.iter().all(|binder| matches!(binder.kind, GenericParamKind::Type { .. }))
            && arguments.iter().all(|parameter| {
                let FunctionParamKind::Regular { ty, default_value: None, .. } = &parameter.kind else { return false };
                let crate::TypeKind::Path(path) = &ty.kind else { return false };
                parameter.attributes.is_empty() && path.as_ident().is_some_and(|argument|
                    function.generics.iter().any(|binder| matches!(&binder.kind,
                        GenericParamKind::Type { name, .. } if name.name == argument.name)))
            })
    };
    values && !function.is_async
        && !function.is_unsafe
        && !function.is_generator
        && !function.is_variadic
        && function.extern_abi.is_none()
        && function.contexts.is_empty()
        && function.return_type.as_ref().is_some_and(|ty| {
            !matches!(
                ty.kind,
                crate::TypeKind::Unit
                    | crate::TypeKind::Never
                    | crate::TypeKind::Int
                    | crate::TypeKind::Float
                    | crate::TypeKind::Char
                    | crate::TypeKind::Text
            )
        })
}

pub fn has_checked_consumed_receiver_borrows(function: &FunctionDecl) -> bool {
    function.generic_where_clause.iter().flat_map(|clause| &clause.predicates)
        .any(|predicate| matches!(predicate.kind, WherePredicateKind::ConsumedReceiverBorrows))
}

pub fn set_checked_consumed_results(
    function: &mut FunctionDecl,
    conditions: &[ConsumedResultCondition],
) {
    let span = function.span;
    let mut conditions = List::from(conditions);
    conditions.sort();
    conditions.dedup();
    let consuming_receiver = needs_checked_consumed_default(function);
    let checks_borrows = consuming_receiver || has_consuming_input(function);
    let kind = if consuming_receiver {
        WherePredicateKind::ConsumedReceiverResults(conditions)
    } else {
        WherePredicateKind::ConsumedResults(conditions)
    };
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|predicate| matches!(predicate.kind, WherePredicateKind::ConsumedResults(_) | WherePredicateKind::ConsumedReceiverResults(_)))
    {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate {
            kind,
            span,
        });
    }
    if checks_borrows && !clause.predicates.iter().any(|predicate| matches!(predicate.kind, WherePredicateKind::ConsumedReceiverBorrows)) {
        clause.predicates.push(WherePredicate { kind: WherePredicateKind::ConsumedReceiverBorrows, span });
    }

}

pub(super) fn valid(function: &FunctionDecl, conditions: &[ConsumedResultCondition], checked_projections: bool) -> bool {
    conditions.windows(2).all(|pair| pair[0] < pair[1])
        && conditions.iter().all(|condition| {
            let subject = match condition.subject {
                ConsumedResultSubject::ReceiverProjection { ref owner, ref member } => {
                    checked_projections && needs_checked_consumed_default(function)
                        && owner.contains(".") && owner.as_str().split('.').all(|segment| !segment.is_empty())
                        && !member.is_empty() && !member.contains(".")
                }
                ConsumedResultSubject::Receiver => {
                    function.params.first().is_some_and(|parameter| {
                        matches!(
                            parameter.kind,
                            FunctionParamKind::SelfValue | FunctionParamKind::SelfValueMut
                        )
                    })
                }
                ConsumedResultSubject::ParameterCall { arguments: 0, .. } => false,
                ConsumedResultSubject::Parameter(index) | ConsumedResultSubject::ParameterCall { parameter: index, .. } => function
                    .generics
                    .get(usize::from(index))
                    .is_some_and(|parameter| {
                        matches!(parameter.kind, GenericParamKind::Type { .. })
                    }),
            };
            subject
                && condition.protocol.contains(".")
                && condition
                    .protocol
                    .as_str()
                    .split('.')
                    .all(|part| !part.is_empty())
                && !condition.method.is_empty()
                && !condition.method.contains(".")
        })
}
