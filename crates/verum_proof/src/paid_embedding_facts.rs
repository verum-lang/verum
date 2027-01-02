//! Origin of both physical masks of one externally approved anchor.
//! A mask records exactly which question positions have at least one
//! case-insensitive ASCII occurrence anywhere in that side's facts. This
//! establishes neither simultaneous support in a particular row nor any
//! program, forecast, answer, payment or authenticity of the recorder.
//!
//! One fact mention may witness two equal question positions. Contacts
//! may be in disjoint rows. These cases can satisfy this profile and still
//! fail the separate injective row check in paid_provenance::renaming.
use crate::{
    paid_domain as domain,
    paid_embedding::{Image, Witness},
    paid_embedding_anchor as anchor, paid_embedding_extension as ext,
    paid_embedding_slots::Submission,
    paid_provenance::renaming::Atom,
    paid_suffix::Span,
};

pub const PROFILE: &str = "verum-ascii-embedding-fact-masks/1";
const WIDTH: usize = 128;
const RECORDS: usize = 4096;

#[derive(Clone, Copy)]
pub struct Source<'a> {
    pub owner: &'a str,
    /// Complete fact rows only. Question marks are unsupported. The
    /// registrar must keep any response outside this field.
    pub facts: &'a str,
    pub closed: bool,
}

#[derive(Clone, Copy)]
pub struct Approval<'a> {
    pub anchor_pin: [u8; 32],
    /// Short side first. Owners must match the two original axes.
    pub sources: [Source<'a>; 2],
}

/// Every equal pair, ordered by side, question ordinal and fact occurrence.
/// Spans are half-open bytes in the corresponding raw question and facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Contact {
    pub side: usize,
    pub position: usize,
    pub query: Span,
    pub row: usize,
    pub mention: Span,
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub pin: [u8; 32],
    pub closed: bool,
    pub anchor: anchor::Evidence<'a>,
    pub contacts: &'a [Contact],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Approval,
    OpenSource(usize),
    OpenEvidence,
    Limit,
    Unsupported,
    Owner(usize),
    Anchor(anchor::Error),
    Mask { side: usize, position: usize },
    Missing(usize),
    Mismatch(usize),
    Extra(usize),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub anchor: anchor::Checked,
    pub contacts: [usize; 2],
    pub pivot_mentions: [usize; 2],
}

impl Approval<'_> {
    /// The nested APIN binds both questions, axes, masks, slots and pivot.
    /// No path, list of contacts or prediction contributes to this pin.
    pub fn pin(self) -> Result<[u8; 32], Error> {
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        h.update(&self.anchor_pin);
        for (side, source) in self.sources.into_iter().enumerate() {
            if !source.closed {
                return Err(Error::OpenSource(side));
            }
            if source.owner.len() > 1024 || source.facts.len() > 4096 {
                return Err(Error::Limit);
            }
            for field in [source.owner, source.facts] {
                if !field.is_ascii() {
                    return Err(Error::Unsupported);
                }
                h.update(&(field.len() as u64).to_le_bytes());
                h.update(field.as_bytes());
            }
        }
        Ok(h.finalize().into())
    }
}

// Fact offsets only. The shared full-row grammar validates the word count,
// punctuation and trailing bytes. No separate normalized dictionary is built.
fn mentions(text: &str, out: &mut [(usize, Span); WIDTH]) -> Result<usize, Error> {
    let mut row = 0;
    let mut n = 0;
    domain::rows(text, |start, end, mark| {
        if mark == b'?' {
            return Err(domain::Failure::Unsupported);
        }
        for word in text[start..end].split_ascii_whitespace() {
            let start = word.as_ptr().addr() - text.as_ptr().addr();
            *out.get_mut(n).ok_or(domain::Failure::Limit)? = (
                row,
                Span {
                    start,
                    end: start + word.len(),
                },
            );
            n += 1;
        }
        row += 1;
        Ok(())
    })
    .map_err(|e| match e {
        domain::Failure::Limit => Error::Limit,
        _ => Error::Unsupported,
    })?;
    Ok(n)
}

// Accepted images supply every retained span. Only inserted literals lack
// an image. Extension replay fixed their exact bytes and physical order.
fn query_span(
    side: usize,
    i: usize,
    text: &str,
    cursor: usize,
    prior: ext::Approval<'_>,
    images: &[Image],
) -> Result<Span, Error> {
    if side == 0 {
        return Ok(images[i].left);
    }
    if let Ok(k) = prior.embedding.binary_search(&i) {
        return Ok(images[k].right);
    }
    let Atom::Literal(word) = prior.expanded[i] else {
        return Err(Error::Unsupported);
    };
    let rest = text[cursor..].trim_ascii_start();
    let start = text.len() - rest.len();
    if !rest.starts_with(word) {
        return Err(Error::Unsupported);
    }
    Ok(Span {
        start,
        end: start + word.len(),
    })
}

pub fn verify(
    pin: [u8; 32],
    prior: Approval<'_>,
    selection: anchor::Approval<'_>,
    extension: ext::Approval<'_>,
    item: Submission<'_>,
    evidence: Evidence<'_>,
) -> Result<Checked, Error> {
    verify_in(
        pin,
        prior,
        selection,
        &mut anchor::Replay::new(extension, item, false),
        evidence,
    )
}

pub(crate) fn verify_in(
    pin: [u8; 32],
    prior: Approval<'_>,
    selection: anchor::Approval<'_>,
    replay: &mut anchor::Replay<'_>,
    evidence: Evidence<'_>,
) -> Result<Checked, Error> {
    if prior.pin()? != pin || evidence.pin != pin {
        return Err(Error::Approval);
    }
    if !evidence.closed {
        return Err(Error::OpenEvidence);
    }
    if evidence.contacts.len() > RECORDS {
        return Err(Error::Limit);
    }
    let anchor = anchor::verify_in(prior.anchor_pin, selection, replay, evidence.anchor)
        .map_err(Error::Anchor)?;
    let (extension, item) = replay.inputs();
    let Witness::Full(images) = item.evidence.earliest else {
        return Err(Error::Unsupported);
    };
    // The extension uses exact spellings. Do not collapse two separate
    // groups when matching question words to case-insensitive fact words.
    let groups = || item.scopes.iter().flat_map(|scope| scope.counts);
    if groups().any(|x| groups().any(|y| x.word != y.word && x.word.eq_ignore_ascii_case(y.word))) {
        return Err(Error::Unsupported);
    }
    let mut index = 0;
    let mut contacts = [0; 2];
    let mut pivot_mentions = [0; 2];
    for (side, axis) in [item.plan.left, item.plan.right].into_iter().enumerate() {
        let source = prior.sources[side];
        if axis.owner != source.owner {
            return Err(Error::Owner(side));
        }
        if !axis.text.trim_ascii_end().ends_with('?') {
            return Err(Error::Unsupported);
        }
        let mut sites = [(0, Span { start: 0, end: 0 }); WIDTH];
        let n = mentions(source.facts, &mut sites)?;
        let width = if side == 0 {
            images.len()
        } else {
            extension.expanded.len()
        };
        // Match the aggregate scene bound in renaming::Input::scene.
        // Each summand was already checked against WIDTH.
        if n + width > WIDTH {
            return Err(Error::Limit);
        }
        let mut cursor = 0;
        for position in 0..width {
            let query = query_span(side, position, axis.text, cursor, extension, images)?;
            cursor = query.end;
            let word = &axis.text[query.start..query.end];
            let selected = extension.slot.masks[side].binary_search(&position).is_ok();
            let mut seen = false;
            for &(row, mention) in &sites[..n] {
                if !word.eq_ignore_ascii_case(&source.facts[mention.start..mention.end]) {
                    continue;
                }
                if !selected {
                    return Err(Error::Mask { side, position });
                }
                seen = true;
                if index == RECORDS {
                    return Err(Error::Limit);
                }
                let expected = Contact {
                    side,
                    position,
                    query,
                    row,
                    mention,
                };
                let record = evidence.contacts.get(index).ok_or(Error::Missing(index))?;
                if *record != expected {
                    return Err(Error::Mismatch(index));
                }
                index += 1;
                contacts[side] += 1;
                pivot_mentions[side] += usize::from(position == anchor.pivot.positions[side]);
            }
            if selected && !seen {
                return Err(Error::Mask { side, position });
            }
        }
    }
    if index != evidence.contacts.len() {
        return Err(Error::Extra(index));
    }
    Ok(Checked {
        pin,
        anchor,
        contacts,
        pivot_mentions,
    })
}

impl Approval<'_> {
    /// Enumerate raw pivot occurrences before any evidence. This establishes
    /// only the physical request. Full row support and the projection of the
    /// two ordinals are separate obligations of the subsequent joint replay.
    pub fn physical_pivots(
        self,
        axes: [crate::paid_embedding::Sequence<'_>; 2],
        positions: [usize; 2],
    ) -> Result<[Box<[Contact]>; 2], Error> {
        use crate::paid_embedding::{Axis, Failure};
        self.pin()?;
        for (side, axis) in axes.iter().enumerate() {
            if axis.owner != self.sources[side].owner {
                return Err(Error::Owner(side));
            }
            if !axis.text.trim_ascii_end().ends_with('?') {
                return Err(Error::Unsupported);
            }
        }
        let axes = Axis::for_relation(axes).map_err(|e| match e {
            Failure::Limit => Error::Limit,
            _ => Error::Unsupported,
        })?;
        let collect = |side: usize| -> Result<Box<[Contact]>, Error> {
            let source = self.sources[side];
            let axis = &axes[side];
            let position = positions[side];
            let query = axis
                .words()
                .get(position)
                .ok_or(Error::Mask { side, position })?
                .span();
            let word = axis.spelling(position);
            let mut raw = [(0, Span { start: 0, end: 0 }); WIDTH];
            let n = mentions(source.facts, &mut raw)?;
            if n + axis.words().len() > WIDTH {
                return Err(Error::Limit);
            }
            let contacts = raw[..n]
                .iter()
                .filter_map(|&(row, mention)| {
                    word.eq_ignore_ascii_case(&source.facts[mention.start..mention.end])
                        .then_some(Contact {
                            side,
                            position,
                            query,
                            row,
                            mention,
                        })
                })
                .collect::<Box<[_]>>();
            if contacts.is_empty() {
                return Err(Error::Mask { side, position });
            }
            Ok(contacts)
        };
        Ok([collect(0)?, collect(1)?])
    }
}
