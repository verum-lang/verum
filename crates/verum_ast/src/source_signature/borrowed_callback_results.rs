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

/// A checked source can require an ordinary callback argument to contribute
/// only the references already stored in it. The signature names both the
/// callback and the generic result type on which this requirement depends.
pub fn borrowed_callback_parameters(function: &FunctionDecl) -> List<BorrowedCallbackResult> {
    let mut subjects = List::new();
    if function.is_async
        || function.is_generator
        || function.is_unsafe
        || function.is_variadic
        || function.extern_abi.is_some()
        || !function.contexts.is_empty()
    {
        return subjects;
    }
    let Some(result) = function.return_type.as_ref().and_then(identifier) else {
        return subjects;
    };
    let mut result_parameter = None;
    let mut callbacks = Map::new();
    for (index, parameter) in function.generics.iter().enumerate() {
        if let GenericParamKind::Type { name, bounds, .. } = &parameter.kind {
            if &name.name == result {
                result_parameter = u16::try_from(index).ok();
            }
            let mut selected = None;
            collect_bound(bounds, &mut selected);
            callbacks.insert(name.name.clone(), selected);
        }
    }
    let Some(result_parameter) = result_parameter else {
        return subjects;
    };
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
            && identifier(return_type) == Some(result)
        {
            for (index, ty) in params.iter().enumerate() {
                let Ok(argument) = u16::try_from(index) else {
                    break;
                };
                if matches!(ty.kind, TypeKind::Reference { mutable: false, .. }) {
                    subjects.push(BorrowedCallbackResult {
                        result_parameter,
                        callback,
                        argument,
                    });
                }
            }
        }
    }
    subjects
}

pub fn checked_borrowed_callback_results(
    function: &FunctionDecl,
) -> Option<&[BorrowedCallbackResult]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::BorrowedCallbackResults(conditions) => Some(conditions.as_slice()),
            _ => None,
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
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    let kind = WherePredicateKind::BorrowedCallbackResults(conditions);
    if let Some(predicate) = clause.predicates.iter_mut().find(|predicate| {
        matches!(
            predicate.kind,
            WherePredicateKind::BorrowedCallbackResults(_)
        )
    }) {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate { kind, span });
    }
}

pub(super) fn valid(function: &FunctionDecl, conditions: &[BorrowedCallbackResult]) -> bool {
    let possible = borrowed_callback_parameters(function);
    !possible.is_empty()
        && conditions.windows(2).all(|pair| pair[0] < pair[1])
        && conditions
            .iter()
            .all(|condition| possible.as_slice().binary_search(condition).is_ok())
}
