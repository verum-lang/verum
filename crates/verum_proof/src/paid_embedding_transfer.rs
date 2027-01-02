//! Universal exact image of the two externally registered position masks.
//! The complete relation is supplied, not inferred. No claim is made about
//! the historical selection of a path, or the policy that allowed a pair.
use crate::paid_embedding_anchor::Binding;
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
pub struct Frozen<'s, 'p>(slots::Admitted<'s, 'p>, Policy);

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
    .map(|admitted| Frozen(admitted, policy))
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

/// One independently approved physical pair for each roster entry. Bind
/// the full slot, since an ID or a plan root alone does not fix the masks.
/// Approval of the roster and these pairs remains with the registrar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position<'a> {
    pub policy: Policy,
    pub slot: slots::Slot<'a>,
    pub binding: Binding,
}

#[derive(Debug, PartialEq, Eq)]
pub enum PositionError {
    Incomplete,
    Extra,
    Approval(usize),
    Mask { slot: usize, side: usize },
    Span { slot: usize, side: usize },
}

/// One claim about one selected word. Neither an extension certificate nor
/// evidence of fact-side applicability, rule selection or future widths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PositionOutcome {
    /// A full embedding exists and every full embedding agrees here.
    Universal,
    /// This full extremum disagrees at the approved source position.
    Counterexample {
        direction: path::Direction,
        image: path::Image,
    },
    NoEmbedding,
}

#[derive(Debug, PartialEq, Eq)]
pub struct CheckedPosition<'s> {
    pub checked: Checked<'s>,
    pub policy: Policy,
    pub binding: Binding,
    pub outcome: PositionOutcome,
}

/// A complete roster with its physical pairs checked before replay.
pub struct Bound<'s, 'p, 'a>(Frozen<'s, 'p>, &'a [Position<'a>]);

impl<'s, 'p> Frozen<'s, 'p> {
    /// Admit exactly one selected pair per entry, in registry order. Both
    /// ordinals are absolute. Insertions can change one or both mask ranks.
    pub fn bind<'a>(
        self,
        positions: &'a [Position<'a>],
    ) -> Result<Bound<'s, 'p, 'a>, PositionError> {
        let inputs = self.0.entries();
        match positions.len().cmp(&inputs.len()) {
            std::cmp::Ordering::Less => return Err(PositionError::Incomplete),
            std::cmp::Ordering::Greater => return Err(PositionError::Extra),
            std::cmp::Ordering::Equal => {}
        }
        for (i, ((slot, input), prior)) in inputs.zip(positions).enumerate() {
            if prior.policy != self.1 || prior.slot != slot {
                return Err(PositionError::Approval(i));
            }
            let Binding {
                positions,
                mask_ranks,
                image,
            } = prior.binding;
            for (side, span) in [image.left, image.right].into_iter().enumerate() {
                let index = positions[side];
                if slot.masks[side].get(mask_ranks[side]) != Some(&index) {
                    return Err(PositionError::Mask { slot: i, side });
                }
                // Admission already established every mask index in bounds.
                if input.axes()[side].words()[index].span() != span {
                    return Err(PositionError::Span { slot: i, side });
                }
            }
        }
        Ok(Bound(self, positions))
    }
}

impl<'s> Bound<'s, '_, '_> {
    /// The same two budgeted extrema decide both the full-mask and local
    /// questions. No caller-supplied Checked or partial results are used.
    pub fn replay(
        self,
        evidence: &[(u64, path::Evidence<'_>)],
    ) -> Result<Box<[CheckedPosition<'s>]>, slots::Failure> {
        let Self(Frozen(admitted, policy), positions) = self;
        let mut pairs = positions.iter();
        admitted.replay(evidence.iter().copied(), |entry, input, proof| {
            let binding = pairs.next().ok_or(path::Failure::Incomplete)?.binding;
            let checked = finish(entry, input, proof)?;
            let outcome = point(binding, checked.embedding.result.outcome, proof)?;
            Ok(CheckedPosition {
                checked,
                policy,
                binding,
                outcome,
            })
        })
    }
}

fn point(
    binding: Binding,
    outcome: path::Outcome,
    proof: path::Evidence<'_>,
) -> Result<PositionOutcome, path::Failure> {
    if matches!(outcome, path::Outcome::Impossible { .. }) {
        return Ok(PositionOutcome::NoEmbedding);
    }
    // lo[i] <= f[i] <= hi[i] for every increasing embedding f. Other
    // coordinates may differ. A failing bound is itself a full witness.
    for (direction, witness) in [
        (path::Direction::Earliest, proof.earliest),
        (path::Direction::Latest, proof.latest),
    ] {
        let path::Witness::Full(images) = witness else {
            return Err(path::Failure::Incomplete);
        };
        let image = images[binding.positions[0]];
        if image != binding.image {
            return Ok(PositionOutcome::Counterexample { direction, image });
        }
    }
    Ok(PositionOutcome::Universal)
}
