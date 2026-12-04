use crate::decl::FunctionParamKind;
use crate::ty::{GenericParamKind, WhereClause, WherePredicate, WherePredicateKind};
use crate::{FunctionDecl, TypeKind};
use verum_common::Text;

/// A consuming method returns its result type parameter by passing its receiver
/// to the static member of this protocol. The member's chosen implementation
/// determines which operations it performs on the consumed value.
#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    serde::Serialize,
    serde::Deserialize,
    verum_ast_derive::DefinitionNode,
)]
pub struct ResultFactory {
    pub parameter: u16,
    pub protocol: Text,
    pub member: Text,
}

pub fn result_factory_parameter(function: &FunctionDecl) -> Option<u16> {
    if function.is_async
        || function.is_unsafe
        || function.is_generator
        || function.is_variadic
        || function.extern_abi.is_some()
        || !function.contexts.is_empty()
        || !matches!(function.params.as_slice(), [p] if matches!(p.kind, FunctionParamKind::SelfValue | FunctionParamKind::SelfValueMut))
    {
        return None;
    }
    let TypeKind::Path(path) = &function.return_type.as_ref()?.kind else {
        return None;
    };
    let result = path.as_ident()?.as_str();
    if !super::protocol_type_parameters(function).contains(&result) {
        return None;
    }
    let slot = function.generics.iter().position(
        |g| matches!(&g.kind, GenericParamKind::Type{name,..} if name.as_str()==result),
    )?;
    u16::try_from(slot).ok()
}

pub fn checked_result_factory(function: &FunctionDecl) -> Option<&Option<ResultFactory>> {
    function
        .generic_where_clause
        .as_ref()?
        .predicates
        .iter()
        .find_map(|p| match &p.kind {
            WherePredicateKind::ConsumedFactoryResult(fact) => Some(fact),
            _ => None,
        })
}

pub fn set_checked_result_factory(function: &mut FunctionDecl, fact: Option<ResultFactory>) {
    let span = function.span;
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    let kind = WherePredicateKind::ConsumedFactoryResult(fact);
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|p| matches!(&p.kind, WherePredicateKind::ConsumedFactoryResult(_)))
    {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate { kind, span });
    }
}

pub(super) fn valid(function: &FunctionDecl, fact: &Option<ResultFactory>) -> bool {
    let Some(parameter) = result_factory_parameter(function) else {
        return false;
    };
    fact.as_ref().is_none_or(|fact| {
        fact.parameter == parameter
            && fact.protocol.contains(".")
            && fact
                .protocol
                .as_str()
                .split('.')
                .all(super::forwarded_borrow::identifier)
            && super::forwarded_borrow::identifier(fact.member.as_str())
    })
}
