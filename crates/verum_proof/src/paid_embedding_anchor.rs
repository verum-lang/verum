//! Project a previously chosen pivot through a checked physical extension.
//! Slots are absolute short-question positions. Their choice, the program
//! that named the pivot and any fact-side applicability are external inputs.
use crate::{
    paid_embedding::{Image, Witness},
    paid_embedding_extension as ext,
    paid_embedding_relation::Prepared,
    paid_embedding_slots::Submission,
};

pub const PROFILE: &str = "verum-ascii-embedding-anchor/1";
const MAX_SLOTS: usize = 128;

/// Register before receiving paths. The extension pin commits to both full
/// masks, the proposed image of every short word and the two raw questions.
#[derive(Clone, Copy)]
pub struct Approval<'a> {
    pub extension_pin: [u8; 32],
    /// Nonempty, strictly increasing subsequence of the short mask.
    pub slots: &'a [usize],
    /// Zero-based rank in slots, not in either full mask.
    pub pivot: usize,
}

/// Axis 0 is short, axis 1 long. Coordinates are zero-based. Each span
/// is a half-open byte range within the original question on its own axis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binding {
    pub positions: [usize; 2],
    pub mask_ranks: [usize; 2],
    pub image: Image,
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub pin: [u8; 32],
    /// Exactly one binding per approved slot in order, including nonpivots.
    pub bindings: &'a [Binding],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Approval,
    Limit,
    Slots,
    Pivot,
    Extension(ext::Error),
    Missing(usize),
    Extra(usize),
    Unselected { slot: usize, side: usize },
    Position { slot: usize, side: usize },
    Rank { slot: usize, side: usize },
    Span { slot: usize, side: usize },
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub extension: ext::Checked,
    pub pivot: Binding,
}

impl Approval<'_> {
    /// Commitment only. Membership in the two actual masks requires replay.
    pub fn pin(self) -> Result<[u8; 32], Error> {
        if self.slots.len() > MAX_SLOTS {
            return Err(Error::Limit);
        }
        if self.slots.is_empty() || self.slots.windows(2).any(|p| p[0] >= p[1]) {
            return Err(Error::Slots);
        }
        if self.pivot >= self.slots.len() {
            return Err(Error::Pivot);
        }
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        h.update(&self.extension_pin);
        h.update(&(self.slots.len() as u64).to_le_bytes());
        for &i in self.slots {
            h.update(&(i as u64).to_le_bytes());
        }
        h.update(&(self.pivot as u64).to_le_bytes());
        Ok(h.finalize().into())
    }
}

/// One immutable approval and submission, including the raw files, both
/// witnesses and the per-replay budget. Only this module can seed the cache.
/// Each caller still checks its own selection, bindings and physical pivot.
pub(crate) struct Replay<'a> {
    extension: ext::Approval<'a>,
    item: Submission<'a>,
    prepared: Option<&'a Prepared<'a>>,
    shared: bool,
    checked: Option<ext::Checked>,
}

impl<'a> Replay<'a> {
    pub(crate) fn new(extension: ext::Approval<'a>, item: Submission<'a>, shared: bool) -> Self {
        Self {
            extension,
            item,
            prepared: None,
            shared,
            checked: None,
        }
    }

    pub(crate) fn admitted(
        extension: ext::Approval<'a>,
        item: Submission<'a>,
        prepared: Option<&'a Prepared<'a>>,
    ) -> Self {
        Self { prepared, ..Self::new(extension, item, false) }
    }

    pub(crate) fn inputs(&self) -> (ext::Approval<'a>, Submission<'a>) {
        (self.extension, self.item)
    }

    fn extension(&mut self, pin: [u8; 32]) -> Result<ext::Checked, ext::Error> {
        if !self.shared {
            return ext::verify_in(pin, self.extension, self.item, self.prepared);
        }
        let result = match &mut self.checked {
            Some(result) => result,
            empty @ None => empty.insert(ext::verify(pin, self.extension, self.item)?),
        };
        if result.pin != pin {
            return Err(ext::Error::Approval);
        }
        // An owned public result per row. Only the bounded insertion list
        // is copied. The original two scan charges remain in embedding.steps.
        Ok(ext::Checked {
            pin: result.pin,
            embedding: result.embedding,
            inserted: result.inserted.clone(),
        })
    }
}

/// Replay the original extension once. Its two full extrema agree at every
/// physical address, and both inventories and all multiplicities were checked.
/// No caller-supplied Checked value is accepted as authority.
pub fn verify(
    pin: [u8; 32],
    prior: Approval<'_>,
    extension: ext::Approval<'_>,
    item: Submission<'_>,
    evidence: Evidence<'_>,
) -> Result<Checked, Error> {
    verify_in(
        pin,
        prior,
        &mut Replay::new(extension, item, false),
        evidence,
    )
}

pub(crate) fn verify_in(
    pin: [u8; 32],
    prior: Approval<'_>,
    replay: &mut Replay<'_>,
    evidence: Evidence<'_>,
) -> Result<Checked, Error> {
    if prior.pin()? != pin || evidence.pin != pin {
        return Err(Error::Approval);
    }
    if evidence.bindings.len() > MAX_SLOTS {
        return Err(Error::Limit);
    }
    let checked = replay
        .extension(prior.extension_pin)
        .map_err(Error::Extension)?;
    let (extension, item) = replay.inputs();
    let Witness::Full(images) = item.evidence.earliest else {
        return Err(Error::Extension(ext::Error::Open));
    };
    let [left, right] = extension.slot.masks;
    for (slot, &i) in prior.slots.iter().enumerate() {
        let binding = evidence.bindings.get(slot).ok_or(Error::Missing(slot))?;
        let a = left
            .binary_search(&i)
            .map_err(|_| Error::Unselected { slot, side: 0 })?;
        // Extension replay established projected[a] == embedding[left[a]],
        // all mask bounds, and exact physical spans for the entire path.
        let j = extension.projected[a];
        let b = right
            .binary_search(&j)
            .map_err(|_| Error::Unselected { slot, side: 1 })?;
        for (side, position, rank, actual, expected) in [
            (0, i, a, binding.image.left, images[i].left),
            (1, j, b, binding.image.right, images[i].right),
        ] {
            if binding.positions[side] != position {
                return Err(Error::Position { slot, side });
            }
            if binding.mask_ranks[side] != rank {
                return Err(Error::Rank { slot, side });
            }
            if actual != expected {
                return Err(Error::Span { slot, side });
            }
        }
    }
    if evidence.bindings.len() > prior.slots.len() {
        return Err(Error::Extra(prior.slots.len()));
    }
    Ok(Checked {
        pin,
        extension: checked,
        pivot: evidence.bindings[prior.pivot],
    })
}
