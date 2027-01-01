//! Bind a cross-width control to one second publication, before its reply.
//! The verifier of the first observation supplies an authenticated Prefix.
//! This is a typed chain composition, not a single-contact paid_admission.
//! freeze covers one selection. coverage::freeze_all checks the entire
//! second publication. The registrar owns cue interpretation, target
//! decisions and the authenticity of both stages.
pub mod coverage;
use crate::{
    paid_chain as chain,
    paid_continuation::Prefix,
    paid_embedding_cross as cross, paid_embedding_cross_control as control,
    paid_embedding_slots::Submission,
    paid_provenance::renaming::{self as model, Record},
};

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Chain(chain::Failure),
    Publication,
    Roster,
    Program { local: usize, original: usize },
    Control(control::Error),
    Prediction { local: usize, original: usize },
}

/// The mapping originates in chain replay. Equal readings do not merge IDs.
pub struct Frozen<'a> {
    original: Box<[usize]>,
    selected: usize,
    remaining: u64,
    token: control::Frozen<'a>,
}

impl<'a> Frozen<'a> {
    pub fn original(&self) -> &[usize] {
        &self.original
    }

    pub fn selected_original(&self) -> usize {
        self.selected
    }

    /// First entry only. No debit or execution of the second offer is inferred.
    pub fn remaining(&self) -> u64 {
        self.remaining
    }

    pub fn into_control(self) -> control::Frozen<'a> {
        self.token
    }
}

/// The independently fixed lesson roster contains exactly the live programs
/// in second-publication order. goal.program is local to that roster. The
/// first step's plan and program registry retain the complete original order.
pub fn freeze<'a>(
    prefix: Prefix<'_>,
    publication: chain::Forecast<'_>,
    approved: [u8; 32],
    registered: control::Registration<'a>,
    goal: cross::Goal<'a>,
    item: Submission<'a>,
    evidence: cross::Evidence<'a>,
) -> Result<Frozen<'a>, Failure> {
    let checked = history(prefix, publication)?;
    if registered.offer != publication.pin || registered.probe != publication.probe {
        return Err(Failure::Publication);
    }
    let live = goal.pair.programs;
    shape(prefix, &checked, live)?;
    let token =
        control::freeze(approved, registered, goal, item, evidence).map_err(Failure::Control)?;
    programs(prefix, &checked, live)?;
    let local = goal.program;
    let original = *checked.first_active.get(local).ok_or(Failure::Roster)?;
    prediction(publication, local, original, evidence.ledger)?;
    Ok(Frozen {
        original: checked.first_active,
        selected: original,
        remaining: checked.remaining,
        token,
    })
}

fn history(
    prefix: Prefix<'_>,
    publication: chain::Forecast<'_>,
) -> Result<chain::Transition, Failure> {
    chain::verify(
        prefix.plan,
        prefix.first,
        prefix.entry,
        publication,
        chain::Entry::Interrupted,
    )
    .map_err(Failure::Chain)
}

fn shape(
    prefix: Prefix<'_>,
    checked: &chain::Transition,
    live: &[model::Program<'_>],
) -> Result<(), Failure> {
    if prefix.programs.len() != prefix.plan.worlds.len()
        || !prefix
            .programs
            .iter()
            .map(|p| p.id)
            .eq(prefix.plan.worlds.iter().map(|w| w.id))
        || live.len() != checked.first_active.len()
    {
        return Err(Failure::Roster);
    }
    Ok(())
}

fn programs(
    prefix: Prefix<'_>,
    checked: &chain::Transition,
    live: &[model::Program<'_>],
) -> Result<(), Failure> {
    for (local, &original) in checked.first_active.iter().enumerate() {
        let p = prefix.programs[original];
        if live[local].id != p.id || live[local].rule_json != p.rule_json {
            return Err(Failure::Program { local, original });
        }
    }
    Ok(())
}

fn prediction<'a>(
    publication: chain::Forecast<'_>,
    local: usize,
    original: usize,
    ledger: model::Evidence<'a>,
) -> Result<Record<'a>, Failure> {
    // Only after full admission: cross::verify guarantees exactly one Copy
    // per side, in short-then-long order. Later rows need not contain a Copy.
    let declared = publication.predictions[local].observation;
    let word = declared
        .strip_prefix("[\"")
        .and_then(|s| s.strip_suffix("\"]"));
    let copy = ledger
        .records
        .iter()
        .rev()
        .copied()
        .find(|r| matches!(r, Record::Copy { .. }));
    match copy {
        Some(r @ Record::Copy { value, .. }) if Some(value) == word => Ok(r),
        _ => Err(Failure::Prediction { local, original }),
    }
}
