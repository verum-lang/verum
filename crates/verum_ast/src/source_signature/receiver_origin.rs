use crate::FunctionDecl;
use crate::decl::FunctionParamKind;
use crate::ty::{WhereClause, WherePredicate, WherePredicateKind};
use verum_common::{List, Text};

/// The lifetimes that can be retained by the result of a selected shared method.
/// Field names identify shared references read from the receiver's record. A
/// fresh address into the receiver requires its own live storage as well.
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
pub struct SharedReceiverOrigin {
    pub borrows_receiver: bool,
    pub shared_fields: List<Text>,
}

pub fn checked_shared_receiver_origin(function: &FunctionDecl) -> Option<&SharedReceiverOrigin> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::SharedReceiverOrigin(origin) => Some(origin),
            _ => None,
        })
}

pub fn set_checked_shared_receiver_origin(
    function: &mut FunctionDecl,
    origin: SharedReceiverOrigin,
) {
    let span = function.span;
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|predicate| matches!(predicate.kind, WherePredicateKind::SharedReceiverOrigin(_)))
    {
        predicate.kind = WherePredicateKind::SharedReceiverOrigin(origin);
    } else {
        clause.predicates.push(WherePredicate {
            kind: WherePredicateKind::SharedReceiverOrigin(origin),
            span,
        });
    }
}

pub fn can_publish_shared_receiver_origin(function: &FunctionDecl) -> bool {
    use crate::attr::{FromAttribute, InlineAttr};
    matches!(function.params.as_slice(), [receiver]
        if matches!(receiver.kind, FunctionParamKind::SelfRef) && receiver.attributes.is_empty())
        && function.generics.is_empty()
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
        && function.requires.is_empty()
        && function.ensures.is_empty()
        && function
            .attributes
            .iter()
            .all(|attribute| InlineAttr::from_attribute(attribute).is_ok())
}

// Every stored field must have a distinct checked projection in the producer's
// bounded returned-value graph. Apply the same upper bound to imported data.
const MAX_SHARED_RECEIVER_FIELDS: usize = 4096;

pub(super) fn valid(function: &FunctionDecl, origin: &SharedReceiverOrigin) -> bool {
    can_publish_shared_receiver_origin(function)
        && origin.shared_fields.len() <= MAX_SHARED_RECEIVER_FIELDS
        && origin
            .shared_fields
            .iter()
            .all(|field| super::forwarded_borrow::identifier(field))
        && origin
            .shared_fields
            .as_slice()
            .windows(2)
            .all(|pair| pair[0] < pair[1])
}
