//! Resolve one support mask across a closed, independently registered lesson
//! inventory. Uniqueness here is about ordered absolute slots. Different pairs
//! and programs can support the same slots. No facts or replies are inferred.
use crate::{
    paid_embedding_anchor as anchor, paid_embedding_equal as equal,
    paid_embedding_extension as ext,
    paid_embedding_slots::Submission,
    paid_provenance::renaming::{Atom, Pair},
};

/// Trusted receiver input. Pin all equal::pin(pair.pin()?) values in order
/// and the intended pair/program before the new scene. Then approve the
/// anchor pin, which binds the extension, masks, selected slots and pivot.
#[derive(Clone, Copy)]
pub struct Approval<'a> {
    pub closed: bool,
    pub lesson_pins: &'a [[u8; 32]],
    pub pair: usize,
    pub program: usize,
    pub anchor_pin: [u8; 32],
}

#[derive(Clone, Copy)]
pub struct Lessons<'a> {
    pub pair: Pair<'a>,
    pub proof: equal::Evidence<'a>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Open,
    Limit,
    Count,
    Approval,
    Lessons(usize, equal::Error),
    Extension(ext::Error),
    Anchor(anchor::Error),
    UnsupportedChoice,
    Ambiguous { first: usize, second: usize },
    Slots,
    Pivot,
}

/// A preflight token only. The proposed image still needs both extrema.
pub struct Frozen<'a> {
    pin: [u8; 32],
    selection: anchor::Approval<'a>,
    extension: ext::Approval<'a>,
}

// Match the direct singleton-variable profile used by paid_embedding_cross.
// A program choice cannot filter out a competing support. This is a test of
// the two proposed masks, conditional on verification of the entire image.
fn fits(pair: Pair<'_>, x: ext::Approval<'_>) -> bool {
    let [small, large] = x.slot.masks;
    pair.pattern.len() == x.pattern.len()
        && pair
            .pattern
            .iter()
            .zip(x.pattern)
            .enumerate()
            .all(|(i, (&a, &b))| match (a, b) {
                (Atom::Literal(l), Atom::Literal(r)) => l.eq_ignore_ascii_case(r),
                (Atom::Variable(l), Atom::Variable(r)) => l == i && r == i,
                _ => false,
            })
        && pair
            .slots
            .iter()
            .all(|&i| small.contains(&i) && x.embedding.get(i).is_some_and(|j| large.contains(j)))
}

/// Only prior lesson proofs enter this phase. Check even unrelated and
/// trailing entries before reporting an ambiguity. Never select a mask by
/// the new path evidence, a preferred pivot, or the result of a prediction.
pub fn freeze<'a>(
    approved: Approval<'_>,
    entries: &[Lessons<'_>],
    selection: anchor::Approval<'a>,
    extension: ext::Approval<'a>,
) -> Result<Frozen<'a>, Error> {
    if !approved.closed || approved.lesson_pins.is_empty() {
        return Err(Error::Open);
    }
    if approved.lesson_pins.len() > 128 || entries.len() > 128 {
        return Err(Error::Limit);
    }
    if entries.len() != approved.lesson_pins.len() {
        return Err(Error::Count);
    }
    if selection.pin().map_err(Error::Anchor)? != approved.anchor_pin
        || extension.pin().map_err(Error::Extension)? != selection.extension_pin
    {
        return Err(Error::Approval);
    }
    let mut remaining = crate::admission::MAX_NODES;
    for (i, (&pin, entry)) in approved.lesson_pins.iter().zip(entries).enumerate() {
        remaining = remaining
            .checked_sub(entry.proof.lessons.records.len())
            .ok_or(Error::Limit)?;
        equal::verify(pin, entry.pair, entry.proof).map_err(|e| Error::Lessons(i, e))?;
    }
    let mut applicable = entries
        .iter()
        .enumerate()
        .filter(|(_, entry)| fits(entry.pair, extension));
    let (first, seed) = applicable.next().ok_or(Error::UnsupportedChoice)?;
    let mut chosen = (first == approved.pair).then_some(seed);
    for (second, entry) in applicable {
        if entry.pair.slots != seed.pair.slots {
            return Err(Error::Ambiguous { first, second });
        }
        if second == approved.pair {
            chosen = Some(entry);
        }
    }
    let chosen = chosen.ok_or(Error::UnsupportedChoice)?;
    if selection.slots != chosen.pair.slots {
        return Err(Error::Slots);
    }
    let pivot = chosen
        .proof
        .pivots
        .get(approved.program)
        .ok_or(Error::UnsupportedChoice)?;
    if selection.pivot != pivot.rank {
        return Err(Error::Pivot);
    }
    // Keep *all* contenders through the ambiguity check above. Equal-width
    // lessons can use separate variable indices for two equal words. The
    // extension uses the first occurrence for every member of a class, so
    // fits() can transfer only singleton variables. equal::verify checked
    // the complete spans and the same folded partition in both lessons.
    let question = chosen.pair.lessons[0].text;
    let word = |image: &crate::paid_embedding::Image| &question[image.left.start..image.left.end];
    for (i, image) in chosen.proof.words.iter().enumerate() {
        if matches!(chosen.pair.pattern[i], Atom::Variable(_))
            && chosen.proof.words[..i]
                .iter()
                .any(|prev| word(prev).eq_ignore_ascii_case(word(image)))
        {
            return Err(Error::UnsupportedChoice);
        }
    }
    Ok(Frozen {
        pin: approved.anchor_pin,
        selection,
        extension,
    })
}

impl Frozen<'_> {
    /// Reuse the full relation, extension and physical binding checks.
    /// Facts, joint coverage and program execution remain separate.
    pub fn verify(
        self,
        item: Submission<'_>,
        evidence: anchor::Evidence<'_>,
    ) -> Result<anchor::Checked, anchor::Error> {
        anchor::verify(self.pin, self.selection, self.extension, item, evidence)
    }
}
