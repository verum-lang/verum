use crate::decl::{FunctionDecl, FunctionParamKind};
use crate::ty::{WhereClause, WherePredicate, WherePredicateKind};
use verum_common::{List, Set, Text};

/// A checked implementation method whose entire computation calls a borrowed
/// protocol member on one field, borrowing its operands from disjoint fields.
/// Field names are relative to the outer receiver. The protocol is qualified.
#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    verum_ast_derive::DefinitionNode,
)]
pub struct ForwardedBorrowedCall {
    pub receiver_field: Text,
    pub mutable_receiver: bool,
    pub protocol: Text,
    pub member: Text,
    pub arguments: List<BorrowedCallField>,
}

#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    verum_ast_derive::DefinitionNode,
)]
pub struct BorrowedCallField {
    pub field: Text,
    pub mutable: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForwardedReceiver {
    Field,
    DereferencedField,
}

pub fn checked_forwarded_borrowed_call(
    function: &FunctionDecl,
) -> Option<(&ForwardedBorrowedCall, ForwardedReceiver)> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::ForwardedBorrowedCall(call) => {
                Some((call, ForwardedReceiver::Field))
            }
            WherePredicateKind::ReborrowedFieldCall(call) => {
                Some((call, ForwardedReceiver::DereferencedField))
            }
            _ => None,
        })
}

pub fn set_checked_forwarded_borrowed_call(
    function: &mut FunctionDecl,
    call: ForwardedBorrowedCall,
    receiver: ForwardedReceiver,
) {
    let kind = match receiver {
        ForwardedReceiver::Field => WherePredicateKind::ForwardedBorrowedCall(call),
        ForwardedReceiver::DereferencedField => WherePredicateKind::ReborrowedFieldCall(call),
    };
    let span = function.span;
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    if let Some(predicate) = clause.predicates.iter_mut().find(|predicate| {
        matches!(
            predicate.kind,
            WherePredicateKind::ForwardedBorrowedCall(_)
                | WherePredicateKind::ReborrowedFieldCall(_)
        )
    }) {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate { kind, span });
    }
}

pub(super) fn identifier(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|first| first == '_' || first.is_alphabetic())
        && chars.all(|ch| ch == '_' || ch.is_alphanumeric())
}

pub(super) fn valid(function: &FunctionDecl, call: &ForwardedBorrowedCall) -> bool {
    use crate::attr::{FromAttribute, InlineAttr};
    let [receiver] = function.params.as_slice() else {
        return false;
    };
    let mutable = match receiver.kind {
        FunctionParamKind::SelfRef => false,
        FunctionParamKind::SelfRefMut => true,
        _ => return false,
    };
    if function.is_async
        || function.is_unsafe
        || function.is_generator
        || function.is_variadic
        || function.is_meta
        || function.extern_abi.is_some()
        || !function.contexts.is_empty()
        || function.std_attr.is_some()
        || function.throws_clause.is_some()
        || !function.requires.is_empty()
        || !function.ensures.is_empty()
        || !function
            .attributes
            .iter()
            .all(|attribute| InlineAttr::from_attribute(attribute).is_ok())
        || !function.generics.is_empty()
        || function.return_type.is_none()
        || call.mutable_receiver && !mutable
        || !identifier(&call.receiver_field)
        || !identifier(&call.member)
        || !call.protocol.contains(".")
        || !call.protocol.as_str().split('.').all(identifier)
        || call.arguments.len() > super::MAX_NODES
    {
        return false;
    }
    let mut fields = Set::from_iter([&call.receiver_field]);
    call.arguments
        .iter()
        .all(|arg| (!arg.mutable || mutable) && identifier(&arg.field) && fields.insert(&arg.field))
}
