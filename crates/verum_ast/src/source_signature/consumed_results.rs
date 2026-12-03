use crate::decl::{FunctionDecl, FunctionParamKind};
use crate::ty::{
    ConsumedResultCondition, ConsumedResultSubject, GenericParamKind, WhereClause, WherePredicate,
    WherePredicateKind,
};
use verum_common::List;

pub fn checked_consumed_results(function: &FunctionDecl) -> Option<&[ConsumedResultCondition]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::ConsumedResults(conditions) => Some(conditions.as_slice()),
            _ => None,
        })
}

/// A producer with an owned, bounded type parameter can inherit a consuming
/// default. Distinguish an unrestricted checked body from an older header.
pub fn needs_checked_consumed_results(function: &FunctionDecl) -> bool {
    super::needs_checked_receiver_results(function) && function.params.iter().any(|parameter| {
        let FunctionParamKind::Regular { ty, .. } = &parameter.kind else { return false };
        let crate::TypeKind::Path(path) = &ty.kind else { return false };
        path.as_ident().is_some_and(|name| function.generics.iter().any(|binder|
            matches!(&binder.kind, GenericParamKind::Type { name: parameter, .. } if parameter.name == name.name)))
    })
}

pub fn needs_checked_consumed_default(function: &FunctionDecl) -> bool {
    matches!(function.params.as_slice(), [parameter] if matches!(parameter.kind,
        FunctionParamKind::SelfValue | FunctionParamKind::SelfValueMut))
        && function.generics.is_empty()
        && !function.is_async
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
                    | crate::TypeKind::Bool
                    | crate::TypeKind::Int
                    | crate::TypeKind::Float
                    | crate::TypeKind::Char
                    | crate::TypeKind::Text
            )
        })
}

pub fn set_checked_consumed_results(
    function: &mut FunctionDecl,
    conditions: &[ConsumedResultCondition],
) {
    let span = function.span;
    let mut conditions = List::from(conditions);
    conditions.sort();
    conditions.dedup();
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|predicate| matches!(predicate.kind, WherePredicateKind::ConsumedResults(_)))
    {
        predicate.kind = WherePredicateKind::ConsumedResults(conditions);
    } else {
        clause.predicates.push(WherePredicate {
            kind: WherePredicateKind::ConsumedResults(conditions),
            span,
        });
    }
}

pub(super) fn valid(function: &FunctionDecl, conditions: &[ConsumedResultCondition]) -> bool {
    conditions.windows(2).all(|pair| pair[0] < pair[1])
        && conditions.iter().all(|condition| {
            let subject = match condition.subject {
                ConsumedResultSubject::Receiver => {
                    function.params.first().is_some_and(|parameter| {
                        matches!(
                            parameter.kind,
                            FunctionParamKind::SelfValue | FunctionParamKind::SelfValueMut
                        )
                    })
                }
                ConsumedResultSubject::Parameter(index) => function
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
