//! Opt-in lesson support where a demonstrated variable may stay unchanged
//! across the two newly registered questions. The extension is still the
//! exact observed edit. A retained spelling never introduces a variable.
//! This checks a support list, not fact coverage, execution or an answer.
pub use crate::paid_embedding_support::{Error, Lessons};
use crate::{
    paid_embedding_anchor as anchor, paid_embedding_extension as ext,
    paid_embedding_slots::Submission, paid_embedding_support as support,
};

pub const PROFILE: &str = "verum-ascii-embedding-support/2";

/// Approve this ordered roster and the selected rule *before* the new axes.
#[derive(Clone, Copy)]
pub struct Registry<'a> {
    pub closed: bool,
    pub lesson_pins: &'a [[u8; 32]],
    pub pair: usize,
    pub program: usize,
}

impl Registry<'_> {
    pub(crate) fn validate(self) -> Result<(), Error> {
        if !self.closed || self.lesson_pins.is_empty() {
            return Err(Error::Open);
        }
        if self.lesson_pins.len() > 128 {
            return Err(Error::Limit);
        }
        Ok(())
    }

    pub fn pin(self) -> Result<[u8; 32], Error> {
        self.validate()?;
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        h.update(&[0]);
        h.update(&(self.lesson_pins.len() as u64).to_le_bytes());
        for pin in self.lesson_pins {
            h.update(pin);
        }
        h.update(&(self.pair as u64).to_le_bytes());
        h.update(&(self.program as u64).to_le_bytes());
        Ok(h.finalize().into())
    }
}

/// Second external approval, after receiving the axes but before paths.
/// The anchor commits to the full extension including both file pins.
pub fn pin(registry: [u8; 32], anchor: [u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(PROFILE);
    h.update(&[1]);
    h.update(&registry);
    h.update(&anchor);
    h.finalize().into()
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub pin: [u8; 32],
    pub anchor: anchor::Evidence<'a>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub anchor: anchor::Checked,
}

pub struct Frozen<'a> {
    approved: [u8; 32],
    inner: support::Frozen<'a>,
}

/// The two pins are trusted inputs, not fields chosen by the path witness.
/// A successful preflight only authorizes replay on this immutable goal.
pub fn freeze<'a>(
    registered: [u8; 32],
    approved: [u8; 32],
    registry: Registry<'_>,
    entries: &[Lessons<'_>],
    selection: anchor::Approval<'a>,
    extension: ext::Approval<'a>,
) -> Result<Frozen<'a>, Error> {
    let (inner, _) = support::stable_preflight(
        registered, approved, registry, entries, selection, extension,
    )?;
    Ok(Frozen { approved, inner })
}

impl Frozen<'_> {
    pub fn verify(self, item: Submission<'_>, proof: Evidence<'_>) -> Result<Checked, Error> {
        if proof.pin != self.approved {
            return Err(Error::Approval);
        }
        let anchor = self
            .inner
            .verify(item, proof.anchor)
            .map_err(Error::Anchor)?;
        // As in fact replay, prevent an exact edit from coalescing physical
        // classes under ASCII folding. Only inspect validated inventories.
        let groups = || item.scopes.iter().flat_map(|scope| scope.counts);
        if groups()
            .any(|x| groups().any(|y| x.word != y.word && x.word.eq_ignore_ascii_case(y.word)))
        {
            return Err(Error::UnsupportedChoice);
        }
        Ok(Checked {
            pin: self.approved,
            anchor,
        })
    }
}
