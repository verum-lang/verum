//! Universal exact image of the two externally registered position masks.
//! The complete relation is supplied, not inferred. No claim is made about
//! the historical selection of a path, or the policy that allowed a pair.
use crate::{
    paid_embedding as path, paid_embedding_relation as relation, paid_embedding_scope as scope,
    paid_embedding_slots as slots,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// A full embedding exists, both masks are nonempty, and every full
    /// embedding carries the ordered left mask exactly to the right one.
    Universal,
    NoEmbedding,
    EmptyMasks,
    DifferentSizes,
    /// An actual full extremum fails at this zero-based selected rank.
    /// Other embeddings may still satisfy the requested mask transfer.
    Counterexample {
        direction: path::Direction,
        rank: usize,
        image: path::Image,
        actual: usize,
        required: usize,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked<'a> {
    pub embedding: slots::Checked<'a>,
    pub transfer: Outcome,
}

/// Replay the closed roster once. Return no partial results on failure.
/// Do not accept caller-provided Checked values: only the exact immutable
/// paths just checked for this registration can be used as extrema.
pub fn verify<'a>(
    registry: slots::Registry<'a>,
    items: &[slots::Submission<'_>],
) -> Result<Box<[Checked<'a>]>, slots::Failure> {
    slots::replay_with(registry, items, finish)
}

fn finish<'s>(
    embedding: slots::Checked<'s>,
    input: &path::Input<'_>,
    evidence: path::Evidence<'_>,
) -> Result<Checked<'s>, path::Failure> {
    let transfer = classify(&embedding, input, evidence)?;
    Ok(Checked { embedding, transfer })
}

/// Who establishes the complete pair relation before the paths arrive.
#[derive(Clone, Copy)]
pub enum Policy {
    /// The registrar supplies a closed matrix. Its origin is external.
    External,
    /// Reconstruct every cell from the two physical inventories.
    Relation,
}

#[derive(Debug, PartialEq, Eq)]
pub enum AdmissionError {
    Binding(slots::Failure),
    Relation(usize, relation::Error),
}

impl From<slots::Failure> for AdmissionError {
    fn from(error: slots::Failure) -> Self {
        Self::Binding(error)
    }
}

/// Admitted axes and file bindings only. An embedding is still unproven.
/// Replay consumes this value and cannot change the roster or its policy.
pub struct Frozen<'s, 'p>(slots::Admitted<'s, 'p>);

pub fn freeze<'s, 'p>(
    registry: slots::Registry<'s>,
    items: &[slots::Registration<'p>],
    policy: Policy,
) -> Result<Frozen<'s, 'p>, AdmissionError> {
    slots::admit(registry, items.iter().copied(), |i, slot, x| {
        match policy {
            Policy::External => scope::checked_input(x.plan, slot.root, x.scopes)
                .map_err(relation::Error::Scope),
            Policy::Relation => {
                relation::with_checked(slot, x.plan, x.scopes, None, |input, _| input)
            }
        }
        .map_err(|e| AdmissionError::Relation(i, e))
    })
    .map(Frozen)
}

impl<'s> Frozen<'s, '_> {
    pub fn replay(
        self,
        evidence: &[(u64, path::Evidence<'_>)],
    ) -> Result<Box<[Checked<'s>]>, slots::Failure> {
        self.0.replay(evidence.iter().copied(), finish)
    }
}

fn classify(
    checked: &slots::Checked<'_>,
    input: &path::Input<'_>,
    evidence: path::Evidence<'_>,
) -> Result<Outcome, path::Failure> {
    if matches!(checked.result.outcome, path::Outcome::Impossible { .. }) {
        return Ok(Outcome::NoEmbedding);
    }
    let [left, right] = checked.slot.masks;
    if left.len() != right.len() {
        return Ok(Outcome::DifferentSizes);
    }
    if left.is_empty() {
        return Ok(Outcome::EmptyMasks);
    }

    // Every embedding lies pointwise between the two checked extrema.
    // Since the maps are strictly increasing, equality of the image sets
    // means equality at every selected rank. Either failing bound is itself
    // a counterexample, including when only the latest path fails.
    let [path::Witness::Full(lo), path::Witness::Full(hi)] =
        [evidence.earliest, evidence.latest]
    else {
        return Err(path::Failure::Incomplete);
    };
    // Both masks were checked against these exact axes before replay.
    // Compare the physical site directly. Only the first counterexample
    // needs the reverse lookup of an ordinal, even on a long raw axis.
    let words = input.axes()[1].words();
    for (direction, images) in [(path::Direction::Earliest, lo), (path::Direction::Latest, hi)] {
        for (rank, (&source, &required)) in left.iter().zip(right).enumerate() {
            let image = images[source];
            if words[required].span() != image.right {
                let actual = words
                    .binary_search_by_key(&image.right.start, |w| w.span().start)
                    .map_err(|_| path::Failure::Mismatch(direction))?;
                return Ok(Outcome::Counterexample {
                    direction,
                    rank,
                    image,
                    actual,
                    required,
                });
            }
        }
        if checked.result.outcome == path::Outcome::Unique {
            break;
        }
    }
    Ok(Outcome::Universal)
}
