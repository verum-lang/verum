use crate::decl::{FunctionDecl, FunctionParamKind};
use crate::ty::{
    CallableResultCondition, GenericParamKind, TypeKind, WhereClause, WherePredicate,
    WherePredicateKind,
};
use verum_common::List;

pub fn checked_callable_results(function: &FunctionDecl) -> Option<&[CallableResultCondition]> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::CallableResults(conditions)
            | WherePredicateKind::PureCallableResults(conditions) => Some(conditions.as_slice()),
            _ => None,
        })
}

pub fn has_protocol_pure_callable_results(function: &FunctionDecl) -> bool {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .any(|predicate| {
            matches!(
                predicate.kind,
                WherePredicateKind::ProtocolPureCallableResults
            )
        })
}

pub fn mark_protocol_pure_callable_results(function: &mut FunctionDecl) {
    if !needs_pure_callable_results(function) || has_protocol_pure_callable_results(function) {
        return;
    }
    let span = function.span;
    function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span))
        .predicates
        .push(WherePredicate {
            kind: WherePredicateKind::ProtocolPureCallableResults,
            span,
        });
}

pub fn set_checked_callable_results(
    function: &mut FunctionDecl,
    conditions: &[CallableResultCondition],
) {
    let span = function.span;
    let mut conditions = List::from(conditions);
    conditions.sort();
    conditions.dedup();
    let kind = if needs_pure_callable_results(function) {
        WherePredicateKind::PureCallableResults(conditions)
    } else {
        WherePredicateKind::CallableResults(conditions)
    };
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    if let Some(predicate) = clause.predicates.iter_mut().find(|predicate| {
        matches!(
            predicate.kind,
            WherePredicateKind::CallableResults(_) | WherePredicateKind::PureCallableResults(_)
        )
    }) {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate { kind, span });
    }
}

/// A checked body can add a callable-environment condition to a returned
/// function, including a function stored inside a generic record. Primitive
/// results cannot themselves contain such a value.
pub fn needs_checked_callable_results(function: &FunctionDecl) -> bool {
    needs_callable_results_with(function, TypeKind::callable_form)
}

/// These declarations first acquired a checked result contract when purity
/// qualifiers became transparent to the classifier. Older importers ignored
/// even an explicitly retained ordinary requirement for this signature.
pub fn needs_pure_callable_results(function: &FunctionDecl) -> bool {
    needs_checked_callable_results(function) && !needs_callable_results_with(function, |ty| ty)
}

fn needs_callable_results_with(function: &FunctionDecl, shape: fn(&TypeKind) -> &TypeKind) -> bool {
    !function.is_method()
        && function.extern_abi.is_none()
        && function.params.iter().any(|param| {
            let FunctionParamKind::Regular { ty, .. } = &param.kind else {
                return false;
            };
            match shape(&ty.kind) {
                TypeKind::Function { .. } | TypeKind::Generic { .. } => true,
                TypeKind::Path(path) => path.as_ident().is_some_and(|input| {
                    function.generics.iter().any(|generic| {
                        matches!(&generic.kind, GenericParamKind::Type { name, bounds, .. }
                            if name.name == input.name && bounds.iter().any(|bound|
                                matches!(&bound.kind, crate::ty::TypeBoundKind::Callable(_))))
                    })
                }),
                _ => false,
            }
        })
        && function
            .generics
            .iter()
            .any(|generic| matches!(generic.kind, GenericParamKind::Type { .. }))
        && function.return_type.as_ref().is_some_and(|ty| {
            matches!(
                shape(&ty.kind),
                TypeKind::Function { .. } | TypeKind::Generic { .. } | TypeKind::Tuple(_)
            )
        })
}

pub(super) fn valid_callable_results(
    function: &FunctionDecl,
    conditions: &[CallableResultCondition],
) -> bool {
    conditions.windows(2).all(|pair| pair[0] < pair[1])
        && conditions.iter().all(|condition| {
            matches!(
                function
                    .generics
                    .get(usize::from(condition.parameter))
                    .map(|parameter| &parameter.kind),
                Some(GenericParamKind::Type { .. })
            ) && condition.source.as_ref().is_none_or(|source| {
                usize::from(source.input) < function.params.len()
                    && source.fields.len() <= 64
                    && source
                        .fields
                        .iter()
                        .all(|field| !field.is_empty() && !field.contains("."))
            })
        })
}
