use crate::decl::{FunctionDecl, ImplDecl, ImplItemKind};
use crate::ty::{WhereClause, WherePredicate, WherePredicateKind};
use verum_common::{List, Map, Text};

/// The selected method forwards its ordinary arguments, in declaration order,
/// to a consuming member of one nominal type argument of its receiver.
#[derive(
    Debug,
    Clone,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    serde::Serialize,
    serde::Deserialize,
    verum_ast_derive::DefinitionNode,
)]
pub struct DelegatedReceiverResult {
    pub method: Text,
    pub receiver_parameter: u16,
    pub protocol: Text,
    pub selected_method: Text,
    pub arguments: u16,
}

pub fn can_delegate_receiver_result(method: &FunctionDecl) -> bool {
    !method.generics.is_empty()
        && method.params.len() > 1
        && super::needs_checked_consumed_default(method)
}

pub fn needs_checked_delegated_results(block: &ImplDecl) -> bool {
    !block.is_unsafe
        && super::implementation_receiver_slots(block).is_some()
        && block.items.iter().any(|item| {
            matches!(&item.kind,
            ImplItemKind::Function(method) if can_delegate_receiver_result(method))
        })
}

pub fn checked_delegated_results(block: &ImplDecl) -> Option<&[DelegatedReceiverResult]> {
    block
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match &predicate.kind {
            WherePredicateKind::DelegatedReceiverResults(results) => Some(results.as_slice()),
            _ => None,
        })
}

pub fn set_checked_delegated_results(
    block: &mut ImplDecl,
    mut results: List<DelegatedReceiverResult>,
) {
    results.sort();
    results.dedup();
    let span = block.span;
    let clause = block
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    let kind = WherePredicateKind::DelegatedReceiverResults(results);
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|p| matches!(p.kind, WherePredicateKind::DelegatedReceiverResults(_)))
    {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate { kind, span });
    }
}

pub(super) fn valid(block: &ImplDecl, results: &[DelegatedReceiverResult]) -> bool {
    let Some(slots) = super::implementation_receiver_slots(block) else {
        return false;
    };
    if block.is_unsafe
        || results.len() > super::MAX_NODES
        || !results
            .windows(2)
            .all(|pair| pair[0].method < pair[1].method)
    {
        return false;
    }
    let mut eligible = Map::new();
    for item in &block.items {
        if let ImplItemKind::Function(method) = &item.kind
            && can_delegate_receiver_result(method)
            && eligible
                .insert(method.name.name.clone(), method.params.len() - 1)
                .is_some()
        {
            return false;
        }
    }
    !eligible.is_empty()
        && results.iter().all(|fact| {
            eligible.get(&fact.method).copied() == Some(usize::from(fact.arguments))
                && slots.contains(&usize::from(fact.receiver_parameter))
                && super::forwarded_borrow::identifier(&fact.selected_method)
                && fact.protocol.contains(".")
                && fact
                    .protocol
                    .as_str()
                    .split('.')
                    .all(super::forwarded_borrow::identifier)
        })
}
