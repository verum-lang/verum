//! Check one predeclared extension on two observed ASCII widths. No answers
//! enter the registration. No inference of masks or future-width applicability.
use crate::{
    paid_embedding as path, paid_embedding_relation as relation, paid_embedding_scope::WIDTH,
    paid_embedding_slots as slots, paid_provenance::renaming::Atom,
};

pub const PROFILE: &str = "verum-ascii-embedding-extension/1";

/// The two full patterns use absolute first-occurrence indices on their own
/// axes. The projected slots are strictly ordered and exclude insertions.
#[derive(Clone, Copy)]
pub struct Approval<'a> {
    pub slot: slots::Slot<'a>,
    pub closed: bool,
    pub embedding: &'a [usize],
    pub pattern: &'a [Atom<'a>],
    pub expanded: &'a [Atom<'a>],
    pub projected: &'a [usize],
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Open,
    Limit,
    Approval,
    Relation(relation::Error),
    Replay(slots::Failure),
    NoEmbedding,
    Ambiguous,
    Length,
    Address(usize),
    Insertion(usize),
    Alias { inserted: usize, retained: usize },
    Equality { first: usize, second: usize },
    Pattern(usize),
    Expanded(usize),
    Projection(usize),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub embedding: path::Checked,
    pub inserted: Box<[usize]>,
}

impl Approval<'_> {
    /// A commitment only. The registrar authenticates it before replay.
    pub fn pin(self) -> Result<[u8; 32], Error> {
        if !self.closed {
            return Err(Error::Open);
        }
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        let s = self.slot;
        h.update(&s.id.to_le_bytes());
        for id in [s.ppin, s.spin, s.root] {
            h.update(&id);
        }
        h.update(&(s.budget as u64).to_le_bytes());
        for xs in [s.masks[0], s.masks[1], self.embedding, self.projected] {
            if xs.len() > 128 {
                return Err(Error::Limit);
            }
            h.update(&(xs.len() as u64).to_le_bytes());
            for &x in xs {
                h.update(&(x as u64).to_le_bytes());
            }
        }
        for pattern in [self.pattern, self.expanded] {
            if pattern.len() > 128 {
                return Err(Error::Limit);
            }
            h.update(&(pattern.len() as u64).to_le_bytes());
            for &atom in pattern {
                match atom {
                    Atom::Literal(word) => {
                        if word.len() > 4096 {
                            return Err(Error::Limit);
                        }
                        h.update(&[0]);
                        h.update(&(word.len() as u64).to_le_bytes());
                        h.update(word.as_bytes());
                    }
                    Atom::Variable(i) => {
                        h.update(&[1]);
                        h.update(&(i as u64).to_le_bytes());
                    }
                }
            }
        }
        Ok(h.finalize().into())
    }
}

fn same(claim: Atom<'_>, actual: Atom<'_>) -> bool {
    match (claim, actual) {
        (Atom::Literal(a), Atom::Literal(b)) => a == b,
        (Atom::Variable(a), Atom::Variable(b)) => a == b,
        _ => false,
    }
}

/// Replay both extrema once. Neither a checked result from another request
/// nor equality of just the selected images can certify the full extension.
pub fn verify(
    pin: [u8; 32],
    prior: Approval<'_>,
    item: slots::Submission<'_>,
) -> Result<Checked, Error> {
    verify_in(pin, prior, item, None)
}

pub(crate) fn verify_in(
    pin: [u8; 32],
    prior: Approval<'_>,
    item: slots::Submission<'_>,
    prepared: Option<&relation::Prepared<'_>>,
) -> Result<Checked, Error> {
    if prior.pin()? != pin {
        return Err(Error::Approval);
    }
    // A single closed slot (pin() checked its mask limits). The derived
    // relation already checked both scopes on this exact immutable input.
    relation::with_checked(prior.slot, item.plan, item.scopes, prepared, |input, groups| {
        replay(pin, prior, item, input, groups)
    })
    .map_err(Error::Relation)?
}

fn replay(
    pin: [u8; 32],
    prior: Approval<'_>,
    item: slots::Submission<'_>,
    input: path::Input<'_>,
    groups: &relation::Matrix,
) -> Result<Checked, Error> {
    let mut bytes = crate::admission::MAX_BYTES;
    slots::check_files(0, &prior.slot, &item.registration(), &mut bytes).map_err(Error::Replay)?;
    let checked = path::replay(&input, prior.slot.root, item.evidence, prior.slot.budget)
        .map_err(|e| Error::Replay(slots::Failure::Replay(0, e)))?;
    match checked.outcome {
        path::Outcome::Unique => {}
        path::Outcome::Impossible { .. } => return Err(Error::NoEmbedding),
        path::Outcome::Ambiguous { .. } => return Err(Error::Ambiguous),
    }
    let path::Witness::Full(images) = item.evidence.earliest else {
        return Err(Error::Open);
    };
    let [left_axis, right_axis] = input.axes();
    let [left, right] = [left_axis.words(), right_axis.words()];
    let e = prior.embedding;
    let small = prior.slot.masks[0];
    if e.len() != left.len()
        || prior.pattern.len() != left.len()
        || prior.expanded.len() != right.len()
        || prior.projected.len() != small.len()
    {
        return Err(Error::Length);
    }
    // Identity is physical, even for two occurrences of the exact same word.
    // Both tables store LEFT positions. Only retained images enter the right
    // table, including those that follow an insertion of the same spelling.
    let mut first_left = [u8::MAX; WIDTH];
    let mut first_right = [u8::MAX; WIDTH];
    for (i, &j) in e.iter().enumerate() {
        let word = right.get(j).ok_or(Error::Address(i))?;
        if images[i].right != word.span() {
            return Err(Error::Address(i));
        }
        let (a, b) = (groups.left_group(i), groups.right_group(j));
        // i < left.len() <= WIDTH == 128, established by with_checked.
        first_left[a] = first_left[a].min(i as u8);
        first_right[b] = first_right[b].min(i as u8);
    }
    // Every address matched the checked strictly increasing path.
    let mut retained = e.iter().copied().peekable();
    let inserted: Box<[_]> = (0..right.len())
        .filter(|j| retained.next_if_eq(j).is_none())
        .collect();
    for &j in &inserted {
        if !groups.right_selected(j) {
            return Err(Error::Insertion(j));
        }
        let first = first_right[groups.right_group(j)];
        if first != u8::MAX {
            return Err(Error::Alias {
                inserted: j,
                retained: e[usize::from(first)],
            });
        }
        if !same(prior.expanded[j], Atom::Literal(right_axis.spelling(j))) {
            return Err(Error::Expanded(j));
        }
    }
    for (i, &j) in e.iter().enumerate() {
        // By induction the partitions of 0..i agree. Equal representatives
        // extend the same class. Otherwise the smaller is the first mismatch.
        let first = usize::from(first_left[groups.left_group(i)]);
        let other = usize::from(first_right[groups.right_group(j)]);
        if first != other {
            return Err(Error::Equality {
                first: first.min(other),
                second: i,
            });
        }
        let (x, y) = (left_axis.spelling(i), right_axis.spelling(j));
        let (a, b) = if x == y {
            (Atom::Literal(x), Atom::Literal(y))
        } else {
            (Atom::Variable(first), Atom::Variable(e[first]))
        };
        if !same(prior.pattern[i], a) {
            return Err(Error::Pattern(i));
        }
        if !same(prior.expanded[j], b) {
            return Err(Error::Expanded(j));
        }
    }
    for (rank, &i) in small.iter().enumerate() {
        if prior.projected[rank] != e[i] {
            return Err(Error::Projection(rank));
        }
    }
    Ok(Checked {
        pin,
        embedding: checked,
        inserted,
    })
}
