use crate::decl::{FunctionDecl, FunctionParamKind};
use crate::ty::{
    ConsumedApplicationCondition, GenericParamKind, ReceiverResultCondition, TypeKind, WhereClause, WherePredicate,
    WherePredicateKind,
};
use verum_common::{List, Set};

pub fn checked_borrowed_parameter_results(
    function: &FunctionDecl,
) -> Option<&[ReceiverResultCondition]> {
    function
        .generic_where_clause
        .as_ref()?
        .predicates
        .iter()
        .find_map(|predicate| {
            if let WherePredicateKind::BorrowedParameterResults(conditions) | WherePredicateKind::AwaitedParameterResults { parameters: conditions, .. } = &predicate.kind {
                Some(conditions.as_slice())
            } else {
                None
            }
        })
}

pub fn has_checked_parameter_await(function: &FunctionDecl) -> bool {
    function.generic_where_clause.iter().flat_map(|clause| &clause.predicates)
        .any(|predicate| matches!(predicate.kind, WherePredicateKind::AwaitedParameterResults { .. }))
}

pub fn awaited_applications(function: &FunctionDecl) -> &[ConsumedApplicationCondition] {
    function.generic_where_clause.iter().flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::AwaitedParameterResults { applications, .. } => Some(applications.as_slice()),
            _ => None,
        }).unwrap_or_default()
}

pub fn set_checked_awaited_parameter_results(
    function: &mut FunctionDecl, parameters: &[ReceiverResultCondition], applications: &[ConsumedApplicationCondition],
) {
    let mut applications = List::from(applications);
    applications.sort();
    applications.dedup();
    set_results(function, parameters, |parameters| WherePredicateKind::AwaitedParameterResults { parameters, applications });
}

pub fn needs_checked_parameter_await(function: &FunctionDecl) -> bool {
    if function.is_method() && !function.is_async || function.extern_abi.is_some() || function.is_generator || function.is_unsafe || function.is_variadic { return false; }
    let bound = super::protocol_type_parameters(function);
    function.params.iter().any(|p| {
        let FunctionParamKind::Regular { ty, .. } = &p.kind else { return false; };
        matches!(&ty.kind, TypeKind::Path(path) if path.as_ident().is_some_and(|name| bound.contains(&name.as_str())))
    })
}

pub fn checked_static_borrowed_parameter_results(
    function: &FunctionDecl,
) -> Option<&[ReceiverResultCondition]> {
    function.generic_where_clause.as_ref()?.predicates.iter().find_map(|predicate| {
        match &predicate.kind {
            WherePredicateKind::StaticBorrowedParameterResults(conditions) => Some(conditions.as_slice()),
            _ => None,
        }
    })
}

pub fn checked_implementation_parameter_results(
    function: &FunctionDecl,
) -> Option<&[ReceiverResultCondition]> {
    function.generic_where_clause.as_ref()?.predicates.iter().find_map(|predicate| {
        match &predicate.kind {
            WherePredicateKind::ImplementationParameterResults(conditions) => Some(conditions.as_slice()),
            _ => None,
        }
    })
}

pub fn set_checked_implementation_parameter_results(
    function: &mut FunctionDecl,
    conditions: &[ReceiverResultCondition],
) {
    set_results(function, conditions, WherePredicateKind::ImplementationParameterResults);
}

pub fn set_checked_borrowed_parameter_results(
    function: &mut FunctionDecl,
    conditions: &[ReceiverResultCondition],
) {
    set_results(function, conditions, WherePredicateKind::BorrowedParameterResults);
}

pub fn set_checked_static_borrowed_parameter_results(
    function: &mut FunctionDecl,
    conditions: &[ReceiverResultCondition],
) {
    set_results(function, conditions, WherePredicateKind::StaticBorrowedParameterResults);
}

fn set_results(
    function: &mut FunctionDecl,
    conditions: &[ReceiverResultCondition],
    make_predicate: impl FnOnce(List<ReceiverResultCondition>) -> WherePredicateKind,
) {
    let span = function.span;
    let mut conditions = List::from(conditions);
    conditions.sort();
    conditions.dedup();
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    let kind = make_predicate(conditions);
    if let Some(predicate) = clause.predicates.iter_mut().find(|predicate| {
        matches!(
            predicate.kind,
            WherePredicateKind::BorrowedParameterResults(_) | WherePredicateKind::AwaitedParameterResults { .. } | WherePredicateKind::StaticBorrowedParameterResults(_)
                | WherePredicateKind::ImplementationParameterResults(_)
        )
    }) {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate { kind, span });
    }
}

/// A mutable implementation can retain a value obtained by borrowing its
/// own by-value parameter, even when the method returns Unit.
pub fn needs_checked_parameter_writes(function: &FunctionDecl) -> bool {
    if function.extern_abi.is_some() || !matches!(function.params.first().map(|parameter| &parameter.kind), Some(FunctionParamKind::SelfRefMut)) {
        return false;
    }
    let bounded: Set<_> = function.generics.iter().filter_map(|parameter| match &parameter.kind {
        GenericParamKind::Type { name, bounds, .. } if !bounds.is_empty() => Some(name.as_str()),
        _ => None,
    }).chain(function.generic_where_clause.iter().flat_map(|clause| &clause.predicates).filter_map(|predicate| {
        let WherePredicateKind::Type { ty, bounds } = &predicate.kind else { return None };
        let TypeKind::Path(path) = &ty.kind else { return None };
        (!bounds.is_empty()).then(|| path.as_ident()).flatten().map(|name| name.as_str())
    })).collect();
    function.params.iter().any(|parameter| {
        let FunctionParamKind::Regular { ty, .. } = &parameter.kind else { return false };
        matches!(&ty.kind, TypeKind::Path(path) if path.as_ident().is_some_and(|name| bounded.contains(&name.as_str())))
    })
}

pub(super) fn valid(function: &FunctionDecl, conditions: &[ReceiverResultCondition]) -> bool {
    if !(super::needs_checked_consumed_results(function) || needs_checked_parameter_writes(function) || has_checked_parameter_await(function) && needs_checked_parameter_await(function)) || conditions.len() > super::MAX_NODES {
        return false;
    }
    let owned: Set<_> = function
        .params
        .iter()
        .filter_map(|parameter| {
            let FunctionParamKind::Regular { ty, .. } = &parameter.kind else {
                return None;
            };
            let TypeKind::Path(path) = &ty.kind else {
                return None;
            };
            Some(path.as_ident()?.as_str())
        })
        .collect();
    conditions.windows(2).all(|pair| pair[0] < pair[1])
        && conditions.iter().all(|condition| {
            let Some(GenericParamKind::Type { name, .. }) = function
                .generics
                .get(usize::from(condition.parameter))
                .map(|parameter| &parameter.kind)
            else {
                return false;
            };
            condition.protocol.contains(".")
                && condition
                    .protocol
                    .as_str()
                    .split('.')
                    .all(|segment| !segment.is_empty())
                && !condition.method.is_empty()
                && !condition.method.contains(".")
                && owned.contains(&name.as_str())
        })
}
