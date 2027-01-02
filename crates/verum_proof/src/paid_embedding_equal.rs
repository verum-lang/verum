//! Equal-width lesson questions under an observed strict reduction.
//! The original renaming verifier checks the program, equality classes,
//! complete masks and full ledger. This extra obligation names every
//! question word, including noncontacts, and requires one physical anchor
//! for each (lesson, program). A common output address alone is insufficient.
use crate::{
    paid_domain as domain,
    paid_embedding::{Axis, Image, Sequence},
    paid_provenance::renaming::{self as model, Record},
    paid_suffix::Span,
};

pub const PROFILE: &str = "verum-ascii-equal-question-bindings/1";
const WIDTH: usize = 128;

/// Register the exact pair (including ordered direct programs) before proof.
/// The pair determines every accepted address under the stricter obligation.
pub fn pin(pair_pin: [u8; 32]) -> [u8; 32] {
    blake3::derive_key(PROFILE, &pair_pin)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pivot {
    /// Rank in the small mask, independent of the two full-mask ranks.
    pub rank: usize,
    /// Absolute question ordinal, identical on the two equal-width axes.
    pub position: usize,
    pub mask_ranks: [usize; 2],
    /// Physical facts in lesson order, in whole-lesson byte coordinates.
    pub anchors: [Span; 2],
    pub sources: [Span; 2],
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub closed: bool,
    pub lessons: model::Evidence<'a>,
    /// One absolute, half-open byte interval per word and lesson, in order.
    pub words: &'a [Image],
    /// One per program in the registered order, even with equal sources.
    pub pivots: &'a [Pivot],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Approval,
    Open,
    Limit,
    Lessons(model::Failure),
    Unsupported,
    WordCount,
    Word { side: usize, position: usize },
    ProgramCount,
    Ambiguous { side: usize, program: usize },
    Pivot(usize),
    MaskRank { side: usize, program: usize },
    Address { side: usize, program: usize },
}

// The accepted pair has exactly one question per lesson. Reuse the physical
// axis scanner of relation admission, without imposing its unequal-width
// matrix or its different, case-sensitive substitution rule.
fn question(lesson: model::Lesson<'_>) -> Result<(Sequence<'_>, usize), Error> {
    let mut range = None;
    domain::rows(lesson.text, |start, end, mark| {
        if mark == b'?' {
            range = Some((start, end));
        }
        Ok(())
    })
    .map_err(|_| Error::Unsupported)?;
    let (start, end) = range.ok_or(Error::Unsupported)?;
    Ok((
        Sequence {
            owner: lesson.owner,
            text: &lesson.text[start..=end],
        },
        start,
    ))
}

/// Return the original frozen pair for subsequent renaming::verify. No
/// future scene, observed answer or application-specific rule enters here.
pub fn verify<'a>(
    approved: [u8; 32],
    pair: model::Pair<'a>,
    proof: Evidence<'_>,
) -> Result<model::Frozen<'a>, Error> {
    if pin(proof.lessons.pin) != approved {
        return Err(Error::Approval);
    }
    if !proof.closed {
        return Err(Error::Open);
    }
    if proof.words.len() > WIDTH || proof.pivots.len() > WIDTH {
        return Err(Error::Limit);
    }
    let frozen = model::freeze(pair, proof.lessons.pin, proof.lessons).map_err(Error::Lessons)?;
    if proof.words.len() != pair.pattern.len() {
        return Err(Error::WordCount);
    }
    if proof.pivots.len() != pair.programs.len() {
        return Err(Error::ProgramCount);
    }
    let (a, left) = question(pair.lessons[0])?;
    let (b, right) = question(pair.lessons[1])?;
    let axes = Axis::for_relation([a, b]).map_err(|_| Error::Unsupported)?;
    for (side, axis) in axes.iter().enumerate() {
        if axis.words().len() != proof.words.len() {
            return Err(Error::WordCount);
        }
        let offset = [left, right][side];
        for (position, (word, image)) in axis.words().iter().zip(proof.words).enumerate() {
            let span = word.span();
            let expected = Span {
                start: offset + span.start,
                end: offset + span.end,
            };
            if [image.left, image.right][side] != expected {
                return Err(Error::Word { side, position });
            }
        }
    }
    // freeze accepted exactly one applicable row per lesson. It checked
    // every Copy in roster order, with adjacent occurrences per program.
    // Keep references into that validated stream and reject repeated hits
    // even when a fixed edge selected exactly the same source twice.
    let mut copies = [[None; WIDTH]; 2];
    let mut next = [0usize; 2];
    let mut side = 0;
    for record in proof.lessons.records {
        match *record {
            Record::Row {
                window: window @ 0..=1,
                ..
            } => side = window,
            Record::Row { .. } => return Err(Error::Unsupported),
            Record::Contact { .. } => {}
            Record::Copy { program, .. } => {
                let i = next[side];
                if i > 0 && pair.programs[i - 1].id == program {
                    return Err(Error::Ambiguous {
                        side,
                        program: i - 1,
                    });
                }
                if pair.programs.get(i).is_none_or(|p| p.id != program) {
                    return Err(Error::ProgramCount);
                }
                copies[side][i] = Some(record);
                next[side] += 1;
            }
        }
    }
    for (program, claim) in proof.pivots.iter().enumerate() {
        let i = claim.position;
        if pair.slots.get(claim.rank) != Some(&i) {
            return Err(Error::Pivot(program));
        }
        let image = proof.words.get(i).ok_or(Error::Pivot(program))?;
        for (side, copies) in copies.iter().enumerate() {
            let Some(&Record::Copy {
                slot,
                query,
                anchor,
                source,
                ..
            }) = copies[program]
            else {
                return Err(Error::ProgramCount);
            };
            if slot != i {
                return Err(Error::Pivot(program));
            }
            if pair.lessons[side].mask.get(claim.mask_ranks[side]) != Some(&i) {
                return Err(Error::MaskRank { side, program });
            }
            if query != [image.left, image.right][side]
                || anchor != claim.anchors[side]
                || source != claim.sources[side]
            {
                return Err(Error::Address { side, program });
            }
        }
    }
    Ok(frozen)
}
