//! All original survivors must have a checked control on the same two
//! scenes before the consumer requests any second observation.
use super::{Failure, Prefix, Record, Submission, chain, control, cross, model};
use crate::{
    paid_embedding_anchor as anchor, paid_embedding_equal as equal,
    paid_embedding_extension as ext, paid_embedding_facts as facts, paid_embedding_joint as joint,
    paid_lifecycle as life, paid_suffix as suffix,
};

pub const PROFILE: &str = "verum-ascii-cross-continuation-coverage/1";
const WIDTH: usize = 128;

/// External approval in publication order. RPIN is the existing single
/// control registration, including the local choice, joint pin and offer.
#[derive(Clone, Copy)]
pub struct Slot {
    pub original: usize,
    pub rpin: [u8; 32],
}

#[derive(Clone, Copy)]
pub struct Registry<'a> {
    pub closed: bool,
    pub slots: &'a [Slot],
}

#[derive(Clone, Copy)]
pub struct Scene<'a> {
    pub pair: model::Pair<'a>,
    pub seeds: equal::Evidence<'a>,
    pub extension: ext::Approval<'a>,
    pub item: Submission<'a>,
    pub sources: [facts::Source<'a>; 2],
}

/// The selected local index is implicit in publication order. The pivot
/// comes from the shared, checked lessons. It can differ between programs.
#[derive(Clone, Copy)]
pub struct Proof<'a> {
    pub joint: joint::Evidence<'a>,
    pub ledger: model::Evidence<'a>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Open,
    Limit,
    Order(usize),
    Approval,
    Prefix(Failure),
    Roster,
    Count,
    Pivots,
    Extension(ext::Error),
    Row { local: usize, cause: Failure },
}

impl Registry<'_> {
    /// A commitment only. Even a freshly approved shorter registry must
    /// still agree with the independently replayed publication.
    pub fn pin(self) -> Result<[u8; 32], Error> {
        if !self.closed || self.slots.is_empty() {
            return Err(Error::Open);
        }
        if self.slots.len() > WIDTH {
            return Err(Error::Limit);
        }
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        h.update(&(self.slots.len() as u64).to_le_bytes());
        for (i, slot) in self.slots.iter().enumerate() {
            if slot.original >= WIDTH || (i != 0 && self.slots[i - 1].original >= slot.original) {
                return Err(Error::Order(i));
            }
            h.update(&(slot.original as u64).to_le_bytes());
            h.update(&slot.rpin);
        }
        Ok(h.finalize().into())
    }
}

/// One long-side address per world, even for equal words or shared addresses.
/// No short-side target is released by coverage alone.
pub struct Covered<'a> {
    slot: Slot,
    copy: Record<'a>,
    token: control::Frozen<'a>,
}

impl<'a> Covered<'a> {
    pub fn slot(&self) -> Slot {
        self.slot
    }
    pub fn long_copy(&self) -> Record<'a> {
        self.copy
    }
    pub fn into_control(self) -> control::Frozen<'a> {
        self.token
    }
}

pub struct Frozen<'a> {
    approved: [u8; 32],
    remaining: u64,
    rows: Box<[Covered<'a>]>,
}

impl<'a> Frozen<'a> {
    /// Only the verified first entry has been debited.
    pub fn remaining(&self) -> u64 {
        self.remaining
    }
    pub fn into_rows(self) -> Box<[Covered<'a>]> {
        self.rows
    }
}

/// Verify the prefix once. Each existing control then checks its separate
/// complete physical ledger and the common lessons, extension and scenes.
/// No token is available until the last world and prediction have passed.
pub fn freeze_all<'a>(
    prefix: Prefix<'_>,
    publication: chain::Forecast<'a>,
    approved: [u8; 32],
    registry: Registry<'_>,
    scene: Scene<'a>,
    proofs: &[Proof<'a>],
) -> Result<Frozen<'a>, Error> {
    if registry.pin()? != approved {
        return Err(Error::Approval);
    }
    if proofs.len() != registry.slots.len() {
        return Err(Error::Count);
    }
    let checked = super::history(prefix, publication).map_err(Error::Prefix)?;
    if !registry
        .slots
        .iter()
        .map(|s| s.original)
        .eq(checked.first_active.iter().copied())
    {
        return Err(Error::Roster);
    }
    let live = scene.pair.programs;
    super::shape(prefix, &checked, live).map_err(Error::Prefix)?;
    if scene.seeds.pivots.len() != live.len() {
        return Err(Error::Pivots);
    }
    let extension_pin = scene.extension.pin().map_err(Error::Extension)?;
    let equal_pin = equal::pin(scene.seeds.lessons.pin);
    let rows = registry
        .slots
        .iter()
        .zip(proofs)
        .enumerate()
        .map(|(local, (&slot, &proof))| {
            let registration = control::Registration {
                choice: cross::choice(equal_pin, local),
                joint: proof.joint.pin,
                offer: publication.pin,
                probe: publication.probe,
            };
            let goal = cross::Goal {
                pair: scene.pair,
                program: local,
                prior: facts::Approval {
                    anchor_pin: proof.joint.facts.anchor.pin,
                    sources: scene.sources,
                },
                selection: anchor::Approval {
                    extension_pin,
                    slots: scene.pair.slots,
                    pivot: scene.seeds.pivots[local].rank,
                },
                extension: scene.extension,
            };
            let evidence = cross::Evidence {
                seeds: scene.seeds,
                joint: proof.joint,
                ledger: proof.ledger,
            };
            let row = |cause| Error::Row { local, cause };
            let token = control::freeze(slot.rpin, registration, goal, scene.item, evidence)
                .map_err(|e| row(Failure::Control(e)))?;
            let copy =
                super::prediction(publication, local, slot.original, proof.ledger).map_err(row)?;
            Ok(Covered { slot, copy, token })
        })
        .collect::<Result<Box<[_]>, Error>>()?;
    super::programs(prefix, &checked, live).map_err(Error::Prefix)?;
    Ok(Frozen {
        approved,
        remaining: checked.remaining,
        rows,
    })
}

/// Bind the independently witnessed journal to the entire pre-read approval.
/// Keep the individual RPIN and receipt formats unchanged.
pub fn observation_pin(registry: [u8; 32], trace: [u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key("verum-ascii-cross-continuation-observation/1");
    h.update(&registry);
    h.update(&trace);
    h.finalize().into()
}

#[derive(Debug, PartialEq, Eq)]
pub enum ObservationError {
    History,
    Control(control::Error),
    Survivors,
}

/// One row in original publication order. None means that the authenticated
/// projected word differs from this specific control. Incomplete histories,
/// missing measurements and losses never produce a comparison.
#[derive(Debug, PartialEq, Eq)]
pub struct Comparison<'a> {
    pub original: usize,
    pub target: Option<Record<'a>>,
}

impl<'a> Frozen<'a> {
    /// One trace, one observed source and one precommitted population.
    /// The supplied survivors are LOCAL indices in second-publication order.
    /// Only release targets after every control and the whole list agree.
    pub fn observe(
        self,
        approved: [u8; 32],
        approval: life::Approval<'_>,
        evidence: suffix::Evidence<'_>,
        trace: life::Trace<'_>,
        survivors: &[usize],
    ) -> Result<Box<[Comparison<'a>]>, ObservationError> {
        if observation_pin(self.approved, approval.trace_blake3) != approved {
            return Err(ObservationError::History);
        }
        let rows = IntoIterator::into_iter(self.rows)
            .map(|row| {
                // Both inputs to each local receipt are fixed by the single
                // external approval. Never accept per-world replacements.
                let receipt = control::receipt(row.slot.rpin, approval.trace_blake3);
                let target = match row.token.observe(receipt, approval, evidence, trace) {
                    Ok(target) => Some(target),
                    Err(control::Error::ControlMismatch) => None,
                    Err(e) => return Err(ObservationError::Control(e)),
                };
                Ok(Comparison {
                    original: row.slot.original,
                    target,
                })
            })
            .collect::<Result<Box<[_]>, _>>()?;
        let actual = rows
            .iter()
            .enumerate()
            .filter_map(|(i, row)| row.target.is_some().then_some(i));
        if !actual.eq(survivors.iter().copied()) {
            return Err(ObservationError::Survivors);
        }
        Ok(rows)
    }
}
