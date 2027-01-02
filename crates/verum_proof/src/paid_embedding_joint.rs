//! Complete row coverage of both full question masks. No program,
//! prediction, answer, action or choice between eligible rows is certified.
//! The canonical injection witnesses existence only, never uniqueness.
use crate::{
    paid_domain as domain, paid_embedding_anchor as anchor, paid_embedding_extension as ext,
    paid_embedding_facts as facts, paid_embedding_slots::Submission, paid_suffix::Span,
};

pub const PROFILE: &str = "verum-ascii-embedding-joint-rows/1";
const WIDTH: usize = 128;

/// Register the complete facts approval under this separate obligation.
pub fn pin(facts_pin: [u8; 32]) -> [u8; 32] {
    blake3::derive_key(PROFILE, &facts_pin)
}

/// One eligible row. The event runs from the first word through the last
/// word, excluding punctuation and outer whitespace. All offsets are bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row<'a> {
    pub side: usize,
    pub row: usize,
    pub event: Span,
    /// Zero-based indices into the complete facts contact stream, one per
    /// question position of the full mask, in mask order. For repeated
    /// words use the first unused physical occurrence of the same word.
    pub indices: &'a [usize],
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub pin: [u8; 32],
    pub closed: bool,
    pub facts: facts::Evidence<'a>,
    /// Every eligible row, in (side, row) order, with no duplicates.
    pub rows: &'a [Row<'a>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coverage {
    /// A complete replay proved that no row covers this full mask.
    Split,
    Covered(usize),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub facts: facts::Checked,
    pub coverage: [Coverage; 2],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Approval,
    Open,
    Limit,
    Facts(facts::Error),
    Order(usize),
    Missing { side: usize, row: usize },
    Extra(usize),
    Event(usize),
    Length(usize),
    Address { index: usize, rank: usize },
}

fn validate_shape(rows: &[Row<'_>]) -> Result<(), Error> {
    // Each side has at most WIDTH words. Injections in different rows are
    // disjoint. Bound even invalid inputs before following any indices.
    let mut remaining = 2 * WIDTH;
    if rows.len() > remaining {
        return Err(Error::Limit);
    }
    for (i, row) in rows.iter().enumerate() {
        if row.indices.len() > WIDTH {
            return Err(Error::Limit);
        }
        remaining = remaining
            .checked_sub(row.indices.len())
            .ok_or(Error::Limit)?;
        if i > 0 && (row.side, row.row) <= (rows[i - 1].side, rows[i - 1].row) {
            return Err(Error::Order(i));
        }
    }
    Ok(())
}

fn events(text: &str, spans: &mut [Span; WIDTH]) -> Result<usize, Error> {
    // Reuse the fact grammar for event boundaries, without a word table.
    let mut count = 0;
    domain::rows(text, |start, end, _| {
        *spans.get_mut(count).ok_or(domain::Failure::Limit)? = Span {
            start,
            end: text[..end].trim_ascii_end().len(),
        };
        count += 1;
        Ok(())
    })
    .map_err(|e| match e {
        domain::Failure::Limit => Error::Limit,
        _ => Error::Facts(facts::Error::Unsupported),
    })?;
    Ok(count)
}

// A facts contact stream is exhaustive in (side, position, mention) order.
// Within a row, two question positions have identical sets of matching
// mentions (equal spellings ignoring ASCII case), or disjoint sets. Thus
// taking the first unused mention cannot block a different class. A row
// completes iff every class meets its multiplicity. No assignment search.
fn side_coverage(
    side: usize,
    text: &str,
    mask: &[usize],
    evidence: Evidence<'_>,
    indices: std::ops::Range<usize>,
    next: &mut usize,
) -> Result<Coverage, Error> {
    let mut ranges = [Span { start: 0, end: 0 }; WIDTH];
    let n = events(text, &mut ranges)?;
    let mut used = [false; 4096];
    let mut matched = [0usize; WIDTH];
    let mut chosen = [0usize; WIDTH];
    let mut k = 0;
    let contacts = evidence
        .facts
        .contacts
        .get(indices.clone())
        .ok_or(Error::Limit)?;
    for (index, c) in indices.zip(contacts) {
        let rank = matched.get_mut(c.row).ok_or(Error::Limit)?;
        if mask.get(*rank) != Some(&c.position) {
            continue;
        }
        let occupied = used.get_mut(c.mention.start).ok_or(Error::Limit)?;
        if !*occupied {
            *occupied = true;
            *chosen.get_mut(k).ok_or(Error::Limit)? = index;
            k += 1;
            *rank += 1;
        }
    }
    // Chosen contacts arrive in question order, interleaved across rows.
    // Prepend in reverse to retain that order without rescanning all k
    // choices per eligible row. WIDTH is outside 0..k even at capacity.
    let mut first = [WIDTH; WIDTH];
    let mut link = [WIDTH; WIDTH];
    for i in (0..k).rev() {
        let row = evidence.facts.contacts[chosen[i]].row;
        link[i] = std::mem::replace(&mut first[row], i);
    }
    let mut covered = 0;
    for (row, &event) in ranges[..n].iter().enumerate() {
        if matched[row] != mask.len() {
            continue;
        }
        let index = *next;
        let actual = evidence
            .rows
            .get(index)
            .ok_or(Error::Missing { side, row })?;
        match (actual.side, actual.row).cmp(&(side, row)) {
            std::cmp::Ordering::Less => return Err(Error::Extra(index)),
            std::cmp::Ordering::Greater => return Err(Error::Missing { side, row }),
            std::cmp::Ordering::Equal => {}
        }
        if actual.event != event {
            return Err(Error::Event(index));
        }
        if actual.indices.len() != mask.len() {
            return Err(Error::Length(index));
        }
        let mut expected = first[row];
        for (rank, supplied) in actual.indices.iter().enumerate() {
            if chosen.get(expected) != Some(supplied) {
                return Err(Error::Address { index, rank });
            }
            expected = link[expected];
        }
        if expected != WIDTH {
            return Err(Error::Length(index));
        }
        *next += 1;
        covered += 1;
    }
    Ok(if covered == 0 {
        Coverage::Split
    } else {
        Coverage::Covered(covered)
    })
}

/// The caller approves pin(prior.pin()?) independently before replay.
/// A missing or invalid row never becomes a Split result.
pub fn verify(
    approved: [u8; 32],
    prior: facts::Approval<'_>,
    selection: anchor::Approval<'_>,
    extension: ext::Approval<'_>,
    item: Submission<'_>,
    evidence: Evidence<'_>,
) -> Result<Checked, Error> {
    verify_with(approved, prior, selection, extension, item, evidence, None)
}

/// Allow reuse of a derived matrix from this admission. A foreign matrix
/// cannot authorize a submission. All external file and path checks remain.
pub fn verify_with(
    approved: [u8; 32],
    prior: facts::Approval<'_>,
    selection: anchor::Approval<'_>,
    extension: ext::Approval<'_>,
    item: Submission<'_>,
    evidence: Evidence<'_>,
    prepared: Option<&crate::paid_embedding_relation::Prepared<'_>>,
) -> Result<Checked, Error> {
    verify_in(
        approved,
        prior,
        selection,
        &mut anchor::Replay::admitted(extension, item, prepared),
        evidence,
    )
}

pub(crate) fn verify_in(
    approved: [u8; 32],
    prior: facts::Approval<'_>,
    selection: anchor::Approval<'_>,
    replay: &mut anchor::Replay<'_>,
    evidence: Evidence<'_>,
) -> Result<Checked, Error> {
    if approved != evidence.pin || pin(evidence.facts.pin) != approved {
        return Err(Error::Approval);
    }
    if !evidence.closed {
        return Err(Error::Open);
    }
    validate_shape(evidence.rows)?;
    let facts = facts::verify_in(evidence.facts.pin, prior, selection, replay, evidence.facts)
        .map_err(Error::Facts)?;
    let (extension, _) = replay.inputs();
    let mut next = 0;
    let mut coverage = [Coverage::Split; 2];
    // Facts replay verified every contact in side order. Partition at the
    // full left count, including contacts in rows that did not cover. Keep
    // global indices for both the row chains and the supplied addresses.
    let mid = facts.contacts[0];
    let ranges = [0..mid, mid..evidence.facts.contacts.len()];
    for (side, indices) in ranges.into_iter().enumerate() {
        coverage[side] = side_coverage(
            side,
            prior.sources[side].facts,
            extension.slot.masks[side],
            evidence,
            indices,
            &mut next,
        )?;
    }
    if next != evidence.rows.len() {
        return Err(Error::Extra(next));
    }
    Ok(Checked {
        pin: approved,
        facts,
        coverage,
    })
}

/// One full injection for a specific physical pivot in one covering row.
/// The canonical witness is borrowed. At most two assignments change.
#[derive(Debug, PartialEq, Eq)]
pub struct Placement<'a> {
    row: Row<'a>,
    pivot: (usize, usize),
    displaced: Option<(usize, usize)>,
}

impl Placement<'_> {
    pub fn event(&self) -> Span {
        self.row.event
    }

    /// Global contact indices in full mask order. No mention occurs twice.
    pub fn indices(&self) -> impl ExactSizeIterator<Item = usize> + '_ {
        self.row.indices.iter().enumerate().map(|(rank, &normal)| {
            if rank == self.pivot.0 {
                self.pivot.1
            } else if let Some((other, replacement)) = self.displaced
                && other == rank
            {
                replacement
            } else {
                normal
            }
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct PivotSite<'a> {
    /// Global ordinal in Evidence::facts.contacts, including incomplete rows.
    pub index: usize,
    pub contact: facts::Contact,
    /// None iff no full injection in this row can use this occurrence.
    pub placement: Option<Placement<'a>>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Pivots<'a> {
    pub checked: Checked,
    /// Exhaustive in the original (side, occurrence) order.
    pub sites: Box<[PivotSite<'a>]>,
}

/// Report which occurrences of the approved pivot can occur in a full
/// mask injection. Every spelling class forms a complete bipartite graph
/// inside its row. Any pivot edge in a covering row therefore extends:
/// use its free mention, or exchange it with the current occupant.
/// These are alternatives, not a simultaneous assignment of several
/// independently chosen edges or evidence of a rule's actual execution.
pub fn verify_pivots<'a>(
    approved: [u8; 32],
    prior: facts::Approval<'_>,
    selection: anchor::Approval<'_>,
    extension: ext::Approval<'_>,
    item: Submission<'_>,
    evidence: Evidence<'a>,
) -> Result<Pivots<'a>, Error> {
    verify_pivots_with(approved, prior, selection, extension, item, evidence, None)
}

/// As in verify_with, the scoped matrix may only be reused when it owns
/// the exact admitted axes, scopes and relation.
pub fn verify_pivots_with<'a>(
    approved: [u8; 32],
    prior: facts::Approval<'_>,
    selection: anchor::Approval<'_>,
    extension: ext::Approval<'_>,
    item: Submission<'_>,
    evidence: Evidence<'a>,
    prepared: Option<&crate::paid_embedding_relation::Prepared<'_>>,
) -> Result<Pivots<'a>, Error> {
    let checked = verify_with(
        approved, prior, selection, extension, item, evidence, prepared,
    )?;
    let pivot = checked.facts.anchor.pivot;
    let contacts = evidence.facts.contacts;
    // Complete replay bounded fact fields (4096 bytes), rows (2 * WIDTH)
    // and ranks (WIDTH), checked all addresses, and excluded double use.
    let mut owner = prior
        .sources
        .map(|s| std::iter::repeat_n(u8::MAX, s.facts.len()).collect::<Box<[_]>>());
    let mut covered = [[u16::MAX; WIDTH]; 2];
    for (index, row) in evidence.rows.iter().enumerate() {
        covered[row.side][row.row] = index as u16;
        for (rank, &i) in row.indices.iter().enumerate() {
            owner[row.side][contacts[i].mention.start] = rank as u8;
        }
    }
    let sites = contacts
        .iter()
        .copied()
        .enumerate()
        .filter(|(_, c)| c.position == pivot.positions[c.side])
        .map(|(index, contact)| {
            let side = contact.side;
            let rank = pivot.mask_ranks[side];
            let row_index = usize::from(covered[side][contact.row]);
            let placement = if let Some(&row) = evidence.rows.get(row_index) {
                let used = owner[side][contact.mention.start];
                let displaced = if used == u8::MAX || usize::from(used) == rank {
                    None
                } else {
                    let other = usize::from(used);
                    // Swap mentions, never raw indices. The displaced rank
                    // keeps its own absolute query position and byte range.
                    let replacement = facts::Contact {
                        mention: contacts[row.indices[rank]].mention,
                        ..contacts[row.indices[other]]
                    };
                    let key = |c: &facts::Contact| (c.side, c.position, c.mention.start);
                    let k = contacts
                        .binary_search_by_key(&key(&replacement), key)
                        .ok()
                        .filter(|&i| contacts[i] == replacement)
                        .ok_or(Error::Address {
                            index: row_index,
                            rank: other,
                        })?;
                    Some((other, k))
                };
                Some(Placement {
                    row,
                    pivot: (rank, index),
                    displaced,
                })
            } else {
                None
            };
            Ok(PivotSite {
                index,
                contact,
                placement,
            })
        })
        .collect::<Result<Box<[_]>, Error>>()?;
    Ok(Pivots { checked, sites })
}
