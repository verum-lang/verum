use crate::decl::{FunctionDecl, FunctionParamKind};
use crate::ty::{
    GenericParamKind, TypeBound, TypeBoundKind, TypeKind, WhereClause, WherePredicate,
    WherePredicateKind,
};
use crate::{PatternKind, Type};
use verum_common::{List, Map, Text};

/// Ordinals belong to this declaration. The callback ordinal excludes the
/// receiver. The argument ordinal addresses the callback's own parameter list.
#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    verum_ast_derive::DefinitionNode,
)]
pub struct BorrowedCallbackResult {
    pub result_parameter: u16,
    pub callback: u16,
    pub argument: u16,
}

fn identifier(ty: &Type) -> Option<&Text> {
    match &ty.kind {
        TypeKind::Path(path) => Some(&path.as_ident()?.name),
        _ => None,
    }
}

fn collect_bound<'a>(bounds: &'a [TypeBound], slot: &mut Option<Option<&'a Type>>) {
    for bound in bounds {
        if let TypeBoundKind::Callable(signature) = &bound.kind {
            *slot = Some(if slot.is_none() {
                Some(signature)
            } else {
                None
            });
        }
    }
}

/// A nominal or tuple result is checked as a whole at the caller. The
/// ordinal identifies an actual declaration binder underneath that output.
fn output_binders(ty: &Type, parameters: &Map<Text, u16>, nested_only: bool) -> List<u16> {
    use crate::ty::GenericArg;
    let mut found = List::new();
    if let Some(name) = identifier(ty) {
        if !nested_only && let Some(parameter) = parameters.get(name) {
            found.push(*parameter);
        }
        return found;
    }
    let mut work = List::from_single(ty);
    let mut remaining = super::MAX_NODES;
    while let Some(ty) = work.pop() {
        let Some(left) = remaining.checked_sub(1) else {
            return List::new();
        };
        remaining = left;
        match &ty.kind {
            TypeKind::Path(_) => {
                if let Some(parameter) = identifier(ty).and_then(|name| parameters.get(name)) {
                    found.push(*parameter);
                }
            }
            TypeKind::Generic { base, args }
                if matches!(base.kind, TypeKind::Path(_))
                    && args.len() <= remaining.saturating_sub(work.len()) =>
            {
                for arg in args {
                    let GenericArg::Type(inner) = arg else {
                        return List::new();
                    };
                    work.push(inner);
                }
            }
            TypeKind::Tuple(items) if items.len() <= remaining.saturating_sub(work.len()) => {
                work.extend(items);
            }
            TypeKind::Reference { inner, .. }
            | TypeKind::CheckedReference { inner, .. }
            | TypeKind::UnsafeReference { inner, .. }
                if work.len() < remaining =>
            {
                work.push(inner)
            }
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::Char
            | TypeKind::Text => {}
            _ => return List::new(),
        }
    }
    found.sort_unstable();
    found.dedup();
    found
}

/// A checked source can require an ordinary callback argument to contribute
/// only the references already stored in it. The signature names both the
/// callback and the generic result type on which this requirement depends.
pub fn borrowed_callback_parameters(function: &FunctionDecl) -> List<BorrowedCallbackResult> {
    callback_parameters(function, std::iter::empty(), false)
}

pub fn nested_callback_parameters(function: &FunctionDecl) -> List<BorrowedCallbackResult> {
    callback_parameters(function, std::iter::empty(), true)
}

/// Include enclosing `implement<...>` type parameters after `function.generics`
/// when resolving a method callback's generic result type (e.g. `F: fn(&K) -> V`).
pub fn borrowed_callback_parameters_with_owner<'a>(
    function: &FunctionDecl,
    owner_type_params: impl IntoIterator<Item = &'a Text>,
) -> List<BorrowedCallbackResult> {
    callback_parameters(function, owner_type_params, false)
}

pub fn nested_callback_parameters_with_owner<'a>(
    function: &FunctionDecl,
    owner_type_params: impl IntoIterator<Item = &'a Text>,
) -> List<BorrowedCallbackResult> {
    callback_parameters(function, owner_type_params, true)
}

fn callback_parameters<'a>(
    function: &FunctionDecl,
    owner_type_params: impl IntoIterator<Item = &'a Text>,
    nested_only: bool,
) -> List<BorrowedCallbackResult> {
    let mut subjects = List::new();
    let owner_params: List<&Text> = owner_type_params.into_iter().collect();
    if (function.generics.is_empty() && owner_params.is_empty())
        || function.is_async
        || function.is_generator
        || function.is_unsafe
        || function.is_variadic
        || function.extern_abi.is_some()
        || !function.contexts.is_empty()
    {
        return subjects;
    }
    let mut result_parameters = Map::new();
    let mut callbacks = Map::new();
    for (index, parameter) in function.generics.iter().enumerate() {
        if let GenericParamKind::Type { name, bounds, .. } = &parameter.kind {
            if let Ok(index) = u16::try_from(index) {
                result_parameters.insert(name.name.clone(), index);
            }
            let mut selected = None;
            collect_bound(bounds, &mut selected);
            callbacks.insert(name.name.clone(), selected);
        }
    }
    let base = function.generics.len();
    for (offset, owner_name) in owner_params.iter().enumerate() {
        if !result_parameters.contains_key(*owner_name)
            && let Ok(index) = u16::try_from(base.saturating_add(offset))
        {
            result_parameters.insert((*owner_name).clone(), index);
        }
    }
    for predicate in function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
    {
        if let WherePredicateKind::Type { ty, bounds } = &predicate.kind
            && let Some(slot) = identifier(ty).and_then(|name| callbacks.get_mut(name))
        {
            collect_bound(bounds, slot);
        }
    }
    let ordinary = function
        .params
        .iter()
        .filter_map(|parameter| match &parameter.kind {
            FunctionParamKind::Regular {
                ty,
                pattern,
                default_value,
            } => Some((ty, pattern, default_value)),
            _ => None,
        });
    for (index, (ty, pattern, default_value)) in ordinary.enumerate() {
        let Ok(callback) = u16::try_from(index) else {
            break;
        };
        if !matches!(
            pattern.kind,
            PatternKind::Ident {
                mutable: false,
                by_ref: false,
                subpattern: None,
                ..
            }
        ) || default_value.is_some()
        {
            continue;
        }
        let signature = match &ty.kind {
            TypeKind::Function { .. } => ty,
            _ => {
                let Some(Some(Some(signature))) =
                    identifier(ty).and_then(|name| callbacks.get(name))
                else {
                    continue;
                };
                signature
            }
        };
        if let TypeKind::Function {
            is_async: false,
            params,
            return_type,
            contexts,
            calling_convention: None,
        } = &signature.kind
            && contexts.is_empty()
        {
            let ordinals = output_binders(return_type, &result_parameters, nested_only);
            if ordinals.is_empty() || params.len().saturating_mul(ordinals.len()) > super::MAX_NODES.saturating_sub(subjects.len()) {
                continue;
            }
            for (index, ty) in params.iter().enumerate() {
                let Ok(argument) = u16::try_from(index) else {
                    break;
                };
                if matches!(ty.kind, TypeKind::Reference { mutable: false, .. }) {
                    subjects.extend(ordinals.iter().map(|&result_parameter| BorrowedCallbackResult {
                        result_parameter, callback, argument,
                    }));
                }
            }
        }
    }
    subjects.sort_unstable();
    subjects
}

/// Earlier headers examined only callbacks producing the enclosing function's
/// declared result. A body can also retain a result through a local binding.
pub fn returns_callback_parameter(function: &FunctionDecl, condition: BorrowedCallbackResult) -> bool {
    let Some(GenericParamKind::Type { name, .. }) = function.generics.get(usize::from(condition.result_parameter)).map(|parameter| &parameter.kind) else {
        return false;
    };
    function.return_type.as_ref().and_then(identifier) == Some(&name.name)
}

fn checks_retained_results(function: &FunctionDecl) -> bool {
    borrowed_callback_parameters(function).iter().any(|condition| !returns_callback_parameter(function, *condition))
}

pub fn checked_borrowed_callback_results(
    function: &FunctionDecl,
) -> Option<&[BorrowedCallbackResult]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::CapturedCallbackResults { borrowed, .. } => Some(borrowed.as_slice()),
            WherePredicateKind::NestedCallbackResults(conditions) if !nested_callback_parameters(function).is_empty() => Some(conditions.as_slice()),
            WherePredicateKind::RetainedCallbackResults(conditions) if nested_callback_parameters(function).is_empty() => Some(conditions.as_slice()),
            WherePredicateKind::BorrowedCallbackResults(conditions) if !checks_retained_results(function) && nested_callback_parameters(function).is_empty() => Some(conditions.as_slice()),
            _ => None,
        })
}

pub fn checked_captured_callback_results(
    function: &FunctionDecl,
) -> Option<&[BorrowedCallbackResult]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::CapturedCallbackResults { captured, .. } => {
                Some(captured.as_slice())
            }
            _ => None,
        })
}

/// Add only the captures established by checking this declaration. Each
/// captured row refers to a result whose borrowed argument was checked too.
pub fn set_checked_captured_callback_results(
    function: &mut FunctionDecl,
    captures: &[BorrowedCallbackResult],
) {
    if captures.is_empty() {
        return;
    }
    let Some(clause) = &mut function.generic_where_clause else {
        return;
    };
    for predicate in &mut clause.predicates {
        if let WherePredicateKind::NestedCallbackResults(borrowed)
        | WherePredicateKind::CapturedCallbackResults { borrowed, .. } = &predicate.kind
        {
            let mut captured = List::from(captures);
            captured.sort_unstable();
            captured.dedup();
            predicate.kind = WherePredicateKind::CapturedCallbackResults {
                borrowed: borrowed.clone(),
                captured,
            };
            return;
        }
    }
}

pub(super) fn valid_captured(
    function: &FunctionDecl,
    borrowed: &[BorrowedCallbackResult],
    captured: &[BorrowedCallbackResult],
) -> bool {
    if function.is_method() || captured.is_empty() || !valid(function, borrowed, false, true) {
        return false;
    }
    let nested = nested_callback_parameters(function);
    captured.windows(2).all(|pair| pair[0] < pair[1])
        && captured.iter().all(|row| {
            borrowed.binary_search(row).is_ok() && nested.as_slice().binary_search(row).is_ok()
        })
}

pub fn set_checked_borrowed_callback_results(
    function: &mut FunctionDecl,
    conditions: &[BorrowedCallbackResult],
) {
    let span = function.span;
    let mut conditions = List::from(conditions);
    conditions.sort_unstable();
    conditions.dedup();
    let kind = if !nested_callback_parameters(function).is_empty() {
        WherePredicateKind::NestedCallbackResults(conditions)
    } else if checks_retained_results(function) {
        WherePredicateKind::RetainedCallbackResults(conditions)
    } else {
        WherePredicateKind::BorrowedCallbackResults(conditions)
    };
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    if let Some(predicate) = clause.predicates.iter_mut().find(|predicate| {
        matches!(
            predicate.kind,
            WherePredicateKind::BorrowedCallbackResults(_) | WherePredicateKind::RetainedCallbackResults(_) | WherePredicateKind::NestedCallbackResults(_) | WherePredicateKind::CapturedCallbackResults { .. }
        )
    }) {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate { kind, span });
    }
}

/// Returns `true` iff `conditions` can be published on `function`'s standalone
/// signature without referencing enclosing `implement<...>` type parameters.
pub fn can_publish_borrowed_callback_results(
    function: &FunctionDecl,
    conditions: &[BorrowedCallbackResult],
) -> bool {
    let nested = !nested_callback_parameters(function).is_empty();
    let retained = !nested && checks_retained_results(function);
    let mut sorted = List::from(conditions);
    sorted.sort_unstable();
    sorted.dedup();
    valid(function, &sorted, retained, nested)
}

pub(super) fn valid(
    function: &FunctionDecl,
    conditions: &[BorrowedCallbackResult],
    retained: bool,
    nested: bool,
) -> bool {
    let mut possible = borrowed_callback_parameters(function);
    let wrapped = nested_callback_parameters(function);
    if nested {
        if wrapped.is_empty() {
            return false;
        }
    } else {
        possible.retain(|candidate| wrapped.as_slice().binary_search(candidate).is_err());
    }
    if !nested && retained {
        if possible.iter().all(|condition| returns_callback_parameter(function, *condition)) { return false; }
    } else if !nested {
        possible.retain(|condition| returns_callback_parameter(function, *condition));
    }
    !possible.is_empty()
        && conditions.windows(2).all(|pair| pair[0] < pair[1])
        && conditions
            .iter()
            .all(|condition| possible.as_slice().binary_search(condition).is_ok())
}
