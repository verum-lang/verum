//! Universal exact image of the two externally registered position masks.
//! The complete relation is supplied, not inferred. No claim is made about
//! the historical selection of a path, or the policy that allowed a pair.
use crate::{paid_embedding as path, paid_embedding_slots as slots};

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
    slots::verify(registry, items)?
        .into_iter()
        .zip(items)
        .enumerate()
        .map(|(i, (embedding, item))| {
            let transfer = classify(&embedding, item).map_err(|e| slots::Failure::Replay(i, e))?;
            Ok(Checked {
                embedding,
                transfer,
            })
        })
        .collect()
}

fn classify(
    checked: &slots::Checked<'_>,
    item: &slots::Submission<'_>,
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
        [item.evidence.earliest, item.evidence.latest]
    else {
        return Err(path::Failure::Incomplete);
    };
    for (direction, images) in [(path::Direction::Earliest, lo), (path::Direction::Latest, hi)] {
        let mut cursor = 0;
        let mut actual = 0;
        for (rank, (&source, &required)) in left.iter().zip(right).enumerate() {
            let image = images[source];
            if direction == path::Direction::Latest {
                // The lower bound passed every rank. Equal physical sites
                // already have the required ordinal. At the first difference
                // count only the gap from that known site to the upper bound.
                if image == lo[source] {
                    continue;
                }
                cursor = lo[source].right.start;
                actual = required;
            }
            let start = image.right.start;
            actual += item.plan.right.text[cursor..start]
                .split_ascii_whitespace()
                .count();
            cursor = start;
            if actual != required {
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
