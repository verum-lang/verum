use super::{Result, can_supply_nominal_pure_output, nominal_pure_outputs::explicit_pure_result};
use crate::{
    FunctionDecl,
    ty::{WhereClause, WherePredicate, WherePredicateKind},
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PureWriteEvidence {
    Body,
    Output,
    Protocol,
}

impl PureWriteEvidence {
    pub fn supplied(function: &FunctionDecl) -> Self {
        if function.is_pure || function.is_meta {
            Self::Body
        } else {
            Self::Output
        }
    }
}

/// Pure inputs constrain the caller. A pure declaration or pure returned
/// callable supplies a guarantee to the caller, including through tuples.
pub fn needs_pure_write_evidence(function: &FunctionDecl) -> bool {
    function.is_pure || function.is_meta || explicit_pure_result(function)
}

pub(super) fn valid_evidence_scope(function: &FunctionDecl, kind: &WherePredicateKind) -> bool {
    match kind {
        WherePredicateKind::CheckedPureWrites => function.is_pure || function.is_meta,
        WherePredicateKind::CheckedPureOutput => {
            !function.is_pure
                && !function.is_meta
                && (explicit_pure_result(function) || can_supply_nominal_pure_output(function))
        }
        WherePredicateKind::ProtocolPureWrites => {
            needs_pure_write_evidence(function) || can_supply_nominal_pure_output(function)
        }
        _ => false,
    }
}

pub fn pure_write_evidence(function: &FunctionDecl) -> Option<PureWriteEvidence> {
    function
        .generic_where_clause
        .iter()
        .flat_map(|clause| &clause.predicates)
        .find_map(|predicate| match predicate.kind {
            WherePredicateKind::CheckedPureWrites => Some(PureWriteEvidence::Body),
            WherePredicateKind::CheckedPureOutput => Some(PureWriteEvidence::Output),
            WherePredicateKind::ProtocolPureWrites => Some(PureWriteEvidence::Protocol),
            _ => None,
        })
}

pub fn set_pure_write_evidence(function: &mut FunctionDecl, evidence: PureWriteEvidence) {
    let kind = match evidence {
        PureWriteEvidence::Body => WherePredicateKind::CheckedPureWrites,
        PureWriteEvidence::Output => WherePredicateKind::CheckedPureOutput,
        PureWriteEvidence::Protocol => WherePredicateKind::ProtocolPureWrites,
    };
    if !valid_evidence_scope(function, &kind) || pure_write_evidence(function).is_some() {
        return;
    }
    let span = function.span;
    function
        .generic_where_clause
        .get_or_insert_with(|| WhereClause::empty(span))
        .predicates
        .push(WherePredicate { kind, span });
}

pub fn check_pure_write_evidence(function: &FunctionDecl, allow_protocol: bool) -> Result<()> {
    let evidence = pure_write_evidence(function);
    if evidence == Some(PureWriteEvidence::Protocol) && !allow_protocol {
        return Err("a pure write requirement belongs to its protocol".into());
    }
    if needs_pure_write_evidence(function) {
        if evidence != Some(PureWriteEvidence::supplied(function))
            && !(allow_protocol && evidence == Some(PureWriteEvidence::Protocol))
        {
            return Err(format!(
                "{} lacks checked pure write evidence; rebuild from its declaring source",
                function.name.name
            )
            .into());
        }
    }
    Ok(())
}
