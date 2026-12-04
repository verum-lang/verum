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

/// A synchronous, context-free factory supplies the caller's choice of future
/// each time the function invokes it. Its returned type has its own poll witness.
pub fn awaited_factory_binder(ty: &crate::Type) -> Option<&str> {
    let TypeKind::Function { is_async: false, calling_convention: None, params, contexts, return_type } = &ty.kind else {
        return None;
    };
    if !params.is_empty() || !contexts.is_empty() { return None; }
    let TypeKind::Path(path) = &return_type.kind else { return None };
    Some(path.as_ident()?.as_str())
}

/// A checked await may consume a caller-chosen future after moving it out of
/// an owned nominal input. References and function parameters do not expose
/// owned children. Checking the actual move still belongs to the loan checker.
pub fn nominal_await_binders(function: &FunctionDecl) -> Set<&str> {
    let mut names = Set::new();
    if !function.is_async || function.is_method() { return names; }
    let bounded = super::protocol_type_parameters(function);
    if bounded.is_empty() { return names; }
    let inputs = function.params.iter().filter_map(|p| match &p.kind {
        FunctionParamKind::Regular { ty, .. } => Some(ty),
        _ => None,
    });
    let complete = super::consumed_results::visit_nominal_arguments(inputs, |name| {
        if bounded.contains(&name) { names.insert(name); }
        false
    });
    if complete.is_none() { names.clear(); }
    names
}

fn is_future_poll(condition: &ReceiverResultCondition) -> bool {
    let future = verum_common::well_known_types::WellKnownProtocol::Future;
    let Some((owner, name)) = condition.protocol.as_str().rsplit_once('.') else { return false };
    condition.method.as_str() == "poll" && name == future.as_str()
        && future.canonical_archive_modules().first() == Some(&owner)
}

fn factory_only_parameters(function: &FunctionDecl) -> Set<&str> {
    let mut factories = Set::new();
    let mut direct = Set::new();
    for parameter in &function.params {
        let FunctionParamKind::Regular { ty, .. } = &parameter.kind else { continue };
        if let Some(name) = awaited_factory_binder(ty) {
            factories.insert(name);
        } else if let TypeKind::Path(path) = &ty.kind && let Some(name) = path.as_ident() {
            direct.insert(name.as_str());
        }
    }
    factories.retain(|name| !direct.contains(name));
    factories
}

pub(super) fn has_factory_await_condition(function: &FunctionDecl, conditions: &[ReceiverResultCondition]) -> bool {
    let factories = factory_only_parameters(function);
    conditions.iter().any(|condition| {
        is_future_poll(condition) && matches!(
            function.generics.get(usize::from(condition.parameter)).map(|parameter| &parameter.kind),
            Some(GenericParamKind::Type { name, .. }) if factories.contains(&name.as_str())
        )
    })
}

fn has_direct_or_factory_await_input(function: &FunctionDecl) -> bool {
    let bound = super::protocol_type_parameters(function);
    function.params.iter().any(|p| {
        let FunctionParamKind::Regular { ty, .. } = &p.kind else { return false; };
        matches!(&ty.kind, TypeKind::Path(path) if path.as_ident().is_some_and(|name| bound.contains(&name.as_str())))
            || awaited_factory_binder(ty).is_some_and(|name| bound.contains(&name))
    })
}

pub fn needs_checked_parameter_await(function: &FunctionDecl) -> bool {
    if function.is_method() && !function.is_async || function.extern_abi.is_some() || function.is_generator || function.is_unsafe || function.is_variadic { return false; }
    has_direct_or_factory_await_input(function) || !nominal_await_binders(function).is_empty()
}

pub(super) fn uses_nominal_await(function: &FunctionDecl, conditions: &[ReceiverResultCondition]) -> bool {
    let mut nominal = nominal_await_binders(function);
    if nominal.is_empty() { return false; }
    if !has_direct_or_factory_await_input(function) { return true; }
    for input in &function.params {
        let FunctionParamKind::Regular { ty, .. } = &input.kind else { continue };
        if let TypeKind::Path(path) = &ty.kind && let Some(name) = path.as_ident() {
            nominal.remove(&name.as_str());
        } else if let Some(name) = awaited_factory_binder(ty) {
            nominal.remove(&name);
        }
    }
    conditions.iter().any(|condition| is_future_poll(condition)
        && matches!(function.generics.get(usize::from(condition.parameter)).map(|parameter| &parameter.kind),
            Some(GenericParamKind::Type { name, .. }) if nominal.contains(&name.as_str())))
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
    let mut indirect = if has_checked_parameter_await(function) { factory_only_parameters(function) } else { Set::new() };
    if has_checked_parameter_await(function) { indirect.extend(nominal_await_binders(function)); }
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
                && (owned.contains(&name.as_str()) || is_future_poll(condition) && indirect.contains(&name.as_str()))
        })
}
