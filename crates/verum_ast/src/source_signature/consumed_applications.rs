use crate::decl::FunctionDecl;
use crate::ty::{
    ConsumedApplicationCondition, ConsumedApplicationPart, GenericParamKind, WhereClause,
    WherePredicate, WherePredicateKind,
};
use verum_common::List;

pub fn checked_consumed_applications(
    function: &FunctionDecl,
) -> Option<&[ConsumedApplicationCondition]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| {
            if let WherePredicateKind::ConsumedApplications(conditions) = &predicate.kind {
                Some(conditions.as_slice())
            } else {
                None
            }
        })
}

pub fn set_checked_consumed_applications(
    function: &mut FunctionDecl,
    conditions: &[ConsumedApplicationCondition],
) {
    let mut conditions = List::from(conditions);
    conditions.sort();
    conditions.dedup();
    let span = function.span;
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|predicate| matches!(predicate.kind, WherePredicateKind::ConsumedApplications(_)))
    {
        predicate.kind = WherePredicateKind::ConsumedApplications(conditions);
    } else {
        clause.predicates.push(WherePredicate {
            kind: WherePredicateKind::ConsumedApplications(conditions),
            span,
        });
    }
}

/// The exact declaration lookup owns identifier spelling and visibility. At
/// the carrier boundary every nominal is a qualified path of nonempty names.
fn qualified(name: &str) -> bool {
    name.contains('.') && name.split('.').all(|segment| !segment.is_empty())
}

pub(super) fn valid(function: &FunctionDecl, conditions: &[ConsumedApplicationCondition]) -> bool {
    // A consuming protocol default has no free-function telescope. Its empty
    // marker attests that the checked body also tracked scalar-result mutation.
    if function.is_method() {
        return conditions.is_empty() && super::needs_checked_consumed_default(function);
    }
    valid_receivers(function, conditions)
}

pub(super) fn valid_receivers(function: &FunctionDecl, conditions: &[ConsumedApplicationCondition]) -> bool {
    if !function
        .generics
        .iter()
        .any(|binder| matches!(binder.kind, GenericParamKind::Type { .. }))
        || conditions.windows(2).any(|pair| pair[0] >= pair[1])
    {
        return false;
    }
    let mut remaining = super::MAX_NODES;
    let mut depths = List::new();
    for condition in conditions {
        let Some(next) = remaining.checked_sub(condition.receiver.len().saturating_add(1)) else {
            return false;
        };
        remaining = next;
        if !matches!(condition.receiver.last(), Some(ConsumedApplicationPart::Nominal { arguments, .. }) if *arguments > 0)
            || !qualified(condition.protocol.as_str())
            || condition.method.is_empty()
            || condition.method.contains(".")
        {
            return false;
        }
        depths.clear();
        let mut uses_binder = false;
        for part in &condition.receiver {
            let depth = match part {
                ConsumedApplicationPart::Parameter(index) => {
                    if !function
                        .generics
                        .get(usize::from(*index))
                        .is_some_and(|binder| matches!(binder.kind, GenericParamKind::Type { .. }))
                    {
                        return false;
                    }
                    uses_binder = true;
                    1usize
                }
                ConsumedApplicationPart::Nominal { owner, arguments } => {
                    let Some(first) = depths.len().checked_sub(usize::from(*arguments)) else {
                        return false;
                    };
                    if !qualified(owner.as_str()) {
                        return false;
                    }
                    let depth = 1 + depths.as_slice()[first..]
                        .iter()
                        .copied()
                        .max()
                        .unwrap_or(0);
                    if depth > super::MAX_DEPTH {
                        return false;
                    }
                    depths.truncate(first);
                    depth
                }
            };
            depths.push(depth);
        }
        if depths.len() != 1 || !uses_binder {
            return false;
        }
    }
    true
}
