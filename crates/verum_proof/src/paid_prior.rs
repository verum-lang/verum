//! One fixed reader roster and its predictions, approved before observation.
//! A valid measurement may eliminate every prediction. NoCopy and FrameExcluded
//! are unmeasured and cannot be used as evidence against any reader.
use crate::{paid_readers, paid_suffix};

pub const PROFILE: &str = "verum-paid-prior/1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prediction<'a> {
    pub id: &'a str,
    pub signal: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Measured {
        /// Bits index physical candidate addresses, including repeated words.
        candidates: u128,
        /// Bits index the independently approved reader order.
        survivors: u128,
    },
    NoCopy,
    FrameExcluded,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Readers(paid_readers::Failure),
    /// The menu omits a candidate signal, even if nobody predicted it.
    IncompleteDomain(usize),
    /// The menu includes a signal outside the candidate domain.
    InvalidDomain(usize),
    PredictionCount,
    PredictionId(usize),
    InvalidPrediction(usize),
}

/// The caller binds both the goal and the ordered predictions independently
/// of the evidence. This checks their consistency, not the time of approval.
pub fn classify(
    goal: paid_readers::Goal<'_>,
    predictions: &[Prediction<'_>],
    evidence: paid_suffix::Evidence<'_>,
) -> Result<Outcome, Failure> {
    use paid_readers::{Failure as ReaderFailure, Finding, Goal};

    // This checks the source, frame, address roster and strictly ordered
    // menus. Both rosters are now bounded by the width of the output masks.
    let finding = paid_readers::classify(goal, evidence).map_err(Failure::Readers)?;
    let Goal::Closed(scope) = goal else {
        return Err(Failure::Readers(ReaderFailure::Open));
    };
    if predictions.len() != scope.readers.len() {
        return Err(Failure::PredictionCount);
    }

    // Deduplicate only the comparison domain, never the physical addresses.
    let mut domain = scope
        .candidates
        .iter()
        .map(|c| c.signal)
        .collect::<Box<[_]>>();
    domain.sort_unstable();
    let mut survivors = 0u128;
    for (i, (reader, prediction)) in scope.readers.iter().zip(predictions).enumerate() {
        let menu = reader
            .allowed
            .ok_or(Failure::Readers(ReaderFailure::MissingMenu(i)))?;
        let distinct = domain.chunk_by(|a, b| a == b).map(|run| run[0]);
        if !menu.iter().copied().eq(distinct) {
            return Err(if menu.iter().any(|s| domain.binary_search(s).is_err()) {
                Failure::InvalidDomain(i)
            } else {
                Failure::IncompleteDomain(i)
            });
        }
        if prediction.id != reader.id {
            return Err(Failure::PredictionId(i));
        }
        if menu.binary_search(&prediction.signal).is_err() {
            return Err(Failure::InvalidPrediction(i));
        }
        if Some(prediction.signal) == scope.suffix.signal {
            survivors |= 1u128 << i;
        }
    }

    let candidates = match finding {
        Finding::NoCopy => return Ok(Outcome::NoCopy),
        Finding::FrameExcluded => return Ok(Outcome::FrameExcluded),
        Finding::ReaderExcluded(i) => return Err(Failure::IncompleteDomain(i)),
        Finding::Ambiguous(mask) => mask,
        Finding::Unique(address) => {
            let index = scope
                .candidates
                .iter()
                .position(|c| c.address == address)
                .ok_or(Failure::Readers(ReaderFailure::InvalidInventory))?;
            1u128 << index
        }
    };
    Ok(Outcome::Measured {
        candidates,
        survivors,
    })
}
