use crate::decl::FunctionParamKind;
use crate::ty::{
    GenericArg, GenericParamKind, ReceiverResultCondition, WhereClause, WherePredicate,
    WherePredicateKind,
};
use crate::{FunctionDecl, TypeKind};
use verum_common::{List, Set};

/// A checked unary mutator can leave its receiver holding earlier receiver
/// loans and loans carried by the value input. It cannot publish a borrow
/// of either local storage slot through the input or unrelated storage.
#[derive(
    Debug,
    Clone,
    Default,
    PartialEq,
    Eq,
    serde::Serialize,
    serde::Deserialize,
    verum_ast_derive::DefinitionNode,
)]
pub struct ReceiverWriteContract {
    pub input_bounded: bool,
    /// Methods selected on independently quantified result types by this body.
    pub required: List<ReceiverResultCondition>,
}

fn ordinary(function: &FunctionDecl) -> bool {
    !function.is_async
        && !function.is_unsafe
        && !function.is_generator
        && !function.is_variadic
        && function.extern_abi.is_none()
        && function.contexts.is_empty()
        && function.throws_clause.is_none()
}

pub fn unary_mutator(function: &FunctionDecl) -> bool {
    ordinary(function)
        && function.generics.is_empty()
        && matches!(function.params.as_slice(), [receiver, input]
            if matches!(receiver.kind, FunctionParamKind::SelfRefMut)
                && matches!(input.kind, FunctionParamKind::Regular { default_value: None, .. })
                && receiver.attributes.is_empty() && input.attributes.is_empty())
        && function
            .return_type
            .as_ref()
            .is_none_or(|ty| matches!(ty.kind, TypeKind::Unit))
}

/// Rigid parameters whose values are returned directly, or in a nominal
/// container or tuple. A function type in the result has its own inputs.
pub fn result_mutator_parameters(function: &FunctionDecl) -> List<u16> {
    let mut found = List::new();
    if !ordinary(function) || function.generics.is_empty() {
        return found;
    }
    let Some(output) = function.return_type.as_ref() else {
        return found;
    };
    let bounded = super::protocol_type_parameters(function);
    if bounded.is_empty() {
        return found;
    }
    let mut names = Set::new();
    let mut pending = List::from_single(output);
    let mut remaining = super::MAX_NODES;
    while let Some(ty) = pending.pop() {
        let Some(next) = remaining.checked_sub(1) else {
            return List::new();
        };
        remaining = next;
        match &ty.kind {
            TypeKind::Path(path) => {
                if let Some(id) = path.as_ident()
                    && bounded.contains(&id.as_str())
                {
                    names.insert(id.as_str());
                }
            }
            TypeKind::Generic { args, .. }
                if args.len() <= remaining.saturating_sub(pending.len()) =>
            {
                pending.extend(args.iter().filter_map(|arg| match arg {
                    GenericArg::Type(inner) => Some(inner),
                    _ => None,
                }));
            }
            TypeKind::Tuple(items) if items.len() <= remaining.saturating_sub(pending.len()) => {
                pending.extend(items.iter());
            }
            TypeKind::Generic { .. } | TypeKind::Tuple(_) => return List::new(),
            _ => {}
        }
    }
    for (index, binder) in function.generics.iter().enumerate() {
        if let GenericParamKind::Type { name, .. } = &binder.kind
            && names.contains(&name.as_str())
            && let Ok(index) = u16::try_from(index)
        {
            found.push(index);
        }
    }
    found
}

pub fn checked_receiver_writes(function: &FunctionDecl) -> Option<&ReceiverWriteContract> {
    function
        .generic_where_clause
        .as_ref()?
        .predicates
        .iter()
        .find_map(|p| match &p.kind {
            WherePredicateKind::ReceiverWrites(contract) => Some(contract),
            _ => None,
        })
}

pub fn set_checked_receiver_writes(
    function: &mut FunctionDecl,
    mut contract: ReceiverWriteContract,
) {
    contract.required.sort();
    contract.required.dedup();
    let span = function.span;
    let clause = function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span));
    let kind = WherePredicateKind::ReceiverWrites(contract);
    if let Some(predicate) = clause
        .predicates
        .iter_mut()
        .find(|p| matches!(p.kind, WherePredicateKind::ReceiverWrites(_)))
    {
        predicate.kind = kind;
    } else {
        clause.predicates.push(WherePredicate { kind, span });
    }
}

pub(super) fn valid(function: &FunctionDecl, contract: &ReceiverWriteContract) -> bool {
    let parameters = result_mutator_parameters(function);
    let mutator = unary_mutator(function);
    (mutator || !parameters.is_empty())
        && (!contract.input_bounded || mutator)
        && contract.required.len() <= super::MAX_NODES
        && contract.required.windows(2).all(|pair| pair[0] < pair[1])
        && contract.required.iter().all(|condition| {
            parameters.contains(&condition.parameter)
                && condition.protocol.contains(".")
                && condition
                    .protocol
                    .as_str()
                    .split('.')
                    .all(super::forwarded_borrow::identifier)
                && super::forwarded_borrow::identifier(condition.method.as_str())
        })
}
