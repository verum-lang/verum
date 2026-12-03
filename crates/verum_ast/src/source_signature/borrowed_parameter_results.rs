use crate::decl::{FunctionDecl, FunctionParamKind};
use crate::ty::{
    GenericParamKind, ReceiverResultCondition, TypeKind, WhereClause, WherePredicate,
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
            if let WherePredicateKind::BorrowedParameterResults(conditions) = &predicate.kind {
                Some(conditions.as_slice())
            } else {
                None
            }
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

pub fn set_checked_borrowed_parameter_results(
    function: &mut FunctionDecl,
    conditions: &[ReceiverResultCondition],
) {
    set_results(function, conditions, false);
}

pub fn set_checked_static_borrowed_parameter_results(
    function: &mut FunctionDecl,
    conditions: &[ReceiverResultCondition],
) {
    set_results(function, conditions, true);
}

fn set_results(function: &mut FunctionDecl, conditions: &[ReceiverResultCondition], is_static: bool) {
    let span = function.span;
    let mut conditions = List::from(conditions);
    conditions.sort();
    conditions.dedup();
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    let kind = if is_static {
        WherePredicateKind::StaticBorrowedParameterResults(conditions)
    } else {
        WherePredicateKind::BorrowedParameterResults(conditions)
    };
    if let Some(predicate) = clause.predicates.iter_mut().find(|predicate| {
        matches!(
            predicate.kind,
            WherePredicateKind::BorrowedParameterResults(_) | WherePredicateKind::StaticBorrowedParameterResults(_)
        )
    }) {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate { kind, span });
    }
}

pub(super) fn valid(function: &FunctionDecl, conditions: &[ReceiverResultCondition]) -> bool {
    if !super::needs_checked_consumed_results(function) || conditions.len() > super::MAX_NODES {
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
