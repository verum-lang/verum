use crate::decl::{FunctionDecl, FunctionParamKind};
use crate::ty::{
    GenericParamKind, TypeBound, TypeBoundKind, TypeKind, WhereClause, WherePredicate,
    WherePredicateKind,
};
use crate::{PatternKind, Type};
use verum_common::{List, Map, Text};

/// A verified shared-receiver method whose returned loans can originate from
/// `&self` only through invoking ordinary parameter `callback` with a shared
/// borrow derived from `&self` at callback argument position `argument`.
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
pub struct SharedReceiverMapper {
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

pub fn can_publish_shared_receiver_mappers(function: &FunctionDecl) -> bool {
    use crate::attr::{FromAttribute, InlineAttr};
    matches!(
        function.params.first(),
        Some(receiver)
            if matches!(receiver.kind, FunctionParamKind::SelfRef)
                && receiver.attributes.is_empty()
    ) && function.params.len() > 1
        && function.return_type.is_some()
        && !function.is_async
        && !function.is_unsafe
        && !function.is_meta
        && !function.is_generator
        && !function.is_variadic
        && function.extern_abi.is_none()
        && function.contexts.is_empty()
        && function.std_attr.is_none()
        && function.throws_clause.is_none()
        && function
            .attributes
            .iter()
            .all(|attribute| InlineAttr::from_attribute(attribute).is_ok())
}

pub fn checked_shared_receiver_mappers(
    function: &FunctionDecl,
) -> Option<&[SharedReceiverMapper]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::SharedReceiverMappers(mappers) => Some(mappers.as_slice()),
            _ => None,
        })
}

pub fn set_checked_shared_receiver_mappers(
    function: &mut FunctionDecl,
    mappers: &[SharedReceiverMapper],
) {
    let span = function.span;
    let mut normalized = List::from(mappers);
    normalized.sort_unstable();
    normalized.dedup();
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|predicate| matches!(predicate.kind, WherePredicateKind::SharedReceiverMappers(_)))
    {
        predicate.kind = WherePredicateKind::SharedReceiverMappers(normalized);
    } else {
        clause.predicates.push(WherePredicate {
            kind: WherePredicateKind::SharedReceiverMappers(normalized),
            span,
        });
    }
}

pub(super) fn valid_shared_receiver_mappers(
    function: &FunctionDecl,
    mappers: &[SharedReceiverMapper],
) -> bool {
    if !can_publish_shared_receiver_mappers(function)
        || mappers.is_empty()
        || mappers.len() > super::MAX_NODES
        || !mappers.windows(2).all(|pair| pair[0] < pair[1])
    {
        return false;
    }
    let mut callbacks = Map::new();
    for parameter in &function.generics {
        if let GenericParamKind::Type { name, bounds, .. } = &parameter.kind {
            let mut selected = None;
            collect_bound(bounds, &mut selected);
            callbacks.insert(name.name.clone(), selected);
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
    let ordinary: List<_> = function
        .params
        .iter()
        .filter_map(|parameter| match &parameter.kind {
            FunctionParamKind::Regular {
                ty,
                pattern,
                default_value,
            } => Some((ty, pattern, default_value)),
            _ => None,
        })
        .collect();
    for mapper in mappers {
        let Some((ty, pattern, default_value)) = ordinary.get(usize::from(mapper.callback)) else {
            return false;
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
            return false;
        }
        let signature = match &ty.kind {
            TypeKind::Function { .. } => *ty,
            _ => {
                let Some(Some(Some(signature))) =
                    identifier(ty).and_then(|name| callbacks.get(name))
                else {
                    return false;
                };
                signature
            }
        };
        let TypeKind::Function {
            is_async: false,
            params,
            contexts,
            calling_convention: None,
            ..
        } = &signature.kind
        else {
            return false;
        };
        if !contexts.is_empty()
            || !matches!(
                params
                    .get(usize::from(mapper.argument))
                    .map(|param| &param.kind),
                Some(TypeKind::Reference { mutable: false, .. })
            )
        {
            return false;
        }
    }
    true
}

pub fn can_publish_payload_only_inputs(function: &FunctionDecl) -> bool {
    use crate::attr::{FromAttribute, InlineAttr};
    !function.is_method()
        && function.return_type.is_some()
        && !function.is_async
        && !function.is_unsafe
        && !function.is_meta
        && !function.is_generator
        && !function.is_variadic
        && function.extern_abi.is_none()
        && function.contexts.is_empty()
        && function.std_attr.is_none()
        && function.throws_clause.is_none()
        && function
            .attributes
            .iter()
            .all(|attribute| InlineAttr::from_attribute(attribute).is_ok())
}

pub fn checked_payload_only_inputs(function: &FunctionDecl) -> Option<&[u16]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::PayloadOnlyInputs(inputs) => Some(inputs.as_slice()),
            _ => None,
        })
}

pub fn set_checked_payload_only_inputs(function: &mut FunctionDecl, inputs: &[u16]) {
    let span = function.span;
    let mut normalized = List::from(inputs);
    normalized.sort_unstable();
    normalized.dedup();
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|predicate| matches!(predicate.kind, WherePredicateKind::PayloadOnlyInputs(_)))
    {
        predicate.kind = WherePredicateKind::PayloadOnlyInputs(normalized);
    } else {
        clause.predicates.push(WherePredicate {
            kind: WherePredicateKind::PayloadOnlyInputs(normalized),
            span,
        });
    }
}

pub(super) fn valid_payload_only_inputs(function: &FunctionDecl, inputs: &[u16]) -> bool {
    if !can_publish_payload_only_inputs(function)
        || inputs.is_empty()
        || inputs.len() > super::MAX_NODES
        || !inputs.windows(2).all(|pair| pair[0] < pair[1])
    {
        return false;
    }
    let ordinary: List<_> = function
        .params
        .iter()
        .filter_map(|parameter| match &parameter.kind {
            FunctionParamKind::Regular {
                ty,
                pattern,
                default_value,
            } => Some((ty, pattern, default_value)),
            _ => None,
        })
        .collect();
    inputs.iter().all(|&index| {
        matches!(
            ordinary.get(usize::from(index)),
            Some((ty, pattern, None))
                if matches!(
                    pattern.kind,
                    PatternKind::Ident {
                        by_ref: false,
                        subpattern: None,
                        ..
                    }
                ) && matches!(ty.kind, TypeKind::Reference { mutable: false, .. })
        )
    })
}
