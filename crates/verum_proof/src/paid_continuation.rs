//! Second publication before acknowledgement, in the original world order.
//! The consumer fixes the complete plan, programs and independently checked
//! first observation before supplying the second admission. The request is
//! the original request with its empty journal. This profile checks neither
//! the physical channel nor any delivery or payment for the second probe.
use crate::{paid_admission as admission, paid_chain as chain, paid_provenance::Program};
use serde::Deserialize;

pub const PROFILE: &str = "verum-paid-continuation/1";

#[derive(Clone, Copy)]
pub struct Prefix<'a> {
    pub plan: chain::Plan<'a>,
    /// One independently approved program per original world, including
    /// eliminated worlds. Repeated target paths retain separate IDs.
    pub programs: &'a [Program<'a>],
    pub first: chain::Forecast<'a>,
    /// The caller supplies the verified local classification of this raw record.
    pub entry: chain::Entry<'a>,
}

#[derive(Debug)]
pub struct Frozen {
    /// The admission receipt identifies the six second-stage inputs only.
    pub admission: admission::Frozen,
    /// Second publication row -> original plan index, in publication order.
    pub original: Box<[usize]>,
    /// Balance after the first record. No second operation has been charged.
    pub remaining: u64,
}

/// Any failure leaves the continuation unconfirmed. Local and original
/// indices are zero-based. Admission retains its own local diagnostics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Admission(admission::Failure),
    Chain(chain::Failure),
    Plan,
    Roster,
    Program { local: usize, original: usize },
    Malformed,
}

// Narrow views of *already admitted* bytes. The admission module owns the
// strict schema, duplicate checks, bounds, context and support replay.
#[derive(Deserialize)]
struct Request {
    session: Session,
}
#[derive(Deserialize)]
struct Session {
    budget: u64,
    offers: Box<[Offer]>,
}
#[derive(Deserialize)]
struct Offer {
    id: Box<str>,
    cost: u64,
    available: bool,
}
#[derive(Deserialize)]
struct Registry {
    publication: Publication,
}
#[derive(Deserialize)]
struct Publication {
    session: Box<str>,
    pin: Box<str>,
    probe: Box<str>,
    cost: u64,
    predictions: Box<[Row]>,
}
#[derive(Deserialize)]
struct Row {
    world: Box<str>,
    observation: Box<str>,
    decision: Box<str>,
}
#[derive(Deserialize)]
struct Rules {
    programs: Box<[Rule]>,
}
#[derive(Deserialize)]
struct Rule {
    id: Box<str>,
    cue: Box<str>,
    rule_json: Box<str>,
}

/// Check selection and the complete live roster against the first record.
/// The second forecast is read from the same pinned registry that admission
/// used to validate the physical witnesses. No separate forecast is accepted.
pub fn freeze(
    prefix: Prefix<'_>,
    checkers: admission::Checkers<'_>,
    approved: admission::Pins,
    submitted: admission::Inputs<'_>,
) -> Result<Frozen, Failure> {
    // This runs paid_provenance::verify on the admitted support and rules,
    // including every reached source even when two copies have the same text.
    let admitted = admission::freeze(checkers, approved, submitted).map_err(Failure::Admission)?;
    let Request { session } =
        serde_json::from_slice(submitted.request).map_err(|_| Failure::Malformed)?;
    let plan = prefix.plan;
    if session.budget != plan.budget
        || !session
            .offers
            .iter()
            .map(|o| (o.id.as_ref(), o.cost, Some(o.available)))
            .eq(plan.probes.iter().map(|p| (p.id, p.cost, p.available)))
    {
        return Err(Failure::Plan);
    }
    let Registry { publication } =
        serde_json::from_slice(submitted.registry).map_err(|_| Failure::Malformed)?;
    let predictions = publication
        .predictions
        .iter()
        .map(|r| chain::Published {
            world: &r.world,
            observation: &r.observation,
            decision: &r.decision,
        })
        .collect::<Box<[_]>>();
    let second = chain::Forecast {
        session: &publication.session,
        pin: &publication.pin,
        probe: &publication.probe,
        cost: publication.cost,
        predictions: &predictions,
    };
    // The chain's no-second-record branch validates the second publication
    // and stops there. It supplies no evidence that an interruption occurred.
    let checked = chain::verify(
        plan,
        prefix.first,
        prefix.entry,
        second,
        chain::Entry::Interrupted,
    )
    .map_err(Failure::Chain)?;
    let Rules { programs } =
        serde_json::from_slice(submitted.rules).map_err(|_| Failure::Malformed)?;
    if programs.len() != checked.first_active.len()
        || !prefix
            .programs
            .iter()
            .map(|p| p.id)
            .eq(plan.worlds.iter().map(|w| w.id))
    {
        return Err(Failure::Roster);
    }
    for (local, &original) in checked.first_active.iter().enumerate() {
        let expected = &prefix.programs[original];
        let actual = &programs[local];
        if actual.id.as_ref() != expected.id
            || actual.cue.as_ref() != expected.cue
            || actual.rule_json.as_ref() != expected.rule_json
        {
            return Err(Failure::Program { local, original });
        }
    }
    Ok(Frozen {
        admission: admitted,
        original: checked.first_active,
        remaining: checked.remaining,
    })
}
