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
            address(i, slot.masks, input, prior.binding)?;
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

fn address(
    slot: usize,
    masks: [&[usize]; 2],
    input: &path::Input<'_>,
    binding: Binding,
) -> Result<(), PositionError> {
    let Binding {
        positions,
        mask_ranks,
        image,
    } = binding;
    for (side, span) in [image.left, image.right].into_iter().enumerate() {
        let index = positions[side];
        if masks[side].get(mask_ranks[side]) != Some(&index) {
            return Err(PositionError::Mask { slot, side });
        }
        // Admission established every mask index in bounds.
        if input.axes()[side].words()[index].span() != span {
            return Err(PositionError::Span { slot, side });
        }
    }
    Ok(())
}

/// One nonempty ordered subset per entry. The registrar approves all
/// pairs and their order before seeing either path. The full masks remain
/// unchanged, including every occurrence outside this subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Subset<'a> {
    pub policy: Policy,
    pub slot: slots::Slot<'a>,
    pub closed: bool,
    pub bindings: &'a [Binding],
}

#[derive(Debug, PartialEq, Eq)]
pub enum SubsetError {
    Incomplete,
    Extra,
    Approval(usize),
    Open(usize),
    Empty(usize),
    Limit(usize),
    Order {
        slot: usize,
        pair: usize,
        side: usize,
    },
    Address {
        pair: usize,
        error: PositionError,
    },
}

/// This classifies universal agreement only. In particular, a refutation
/// does not decide whether *some* full path realizes the whole subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubsetOutcome {
    /// One or more full paths exist. Every one carries all pairs together.
    Universal,
    /// This full extremum disagrees at the given zero-based subset rank.
    Counterexample {
        pair: usize,
        direction: path::Direction,
        image: path::Image,
    },
    /// Both checks blocked before any subset restrictions were imposed.
    NoEmbedding,
}

#[derive(Debug, PartialEq, Eq)]
pub struct CheckedSubset<'s, 'a> {
    pub checked: Checked<'s>,
    pub subset: Subset<'a>,
    pub outcome: SubsetOutcome,
}

pub struct BoundSubsets<'s, 'p, 'a>(Frozen<'s, 'p>, &'a [Subset<'a>]);

impl<'s, 'p> Frozen<'s, 'p> {
    pub fn bind_subsets<'a>(
        self,
        subsets: &'a [Subset<'a>],
    ) -> Result<BoundSubsets<'s, 'p, 'a>, SubsetError> {
        let inputs = self.0.entries();
        match subsets.len().cmp(&inputs.len()) {
            std::cmp::Ordering::Less => return Err(SubsetError::Incomplete),
            std::cmp::Ordering::Greater => return Err(SubsetError::Extra),
            std::cmp::Ordering::Equal => {}
        }
        for (slot, ((approved, input), prior)) in inputs.zip(subsets).enumerate() {
            if prior.policy != self.1 || prior.slot != approved {
                return Err(SubsetError::Approval(slot));
            }
            if !prior.closed {
                return Err(SubsetError::Open(slot));
            }
            if prior.bindings.is_empty() {
                return Err(SubsetError::Empty(slot));
            }
            if prior.bindings.len() > scope::WIDTH {
                return Err(SubsetError::Limit(slot));
            }
            for (pair, &binding) in prior.bindings.iter().enumerate() {
                address(slot, approved.masks, input, binding)
                    .map_err(|error| SubsetError::Address { pair, error })?;
                if pair > 0 {
                    for side in 0..2 {
                        if prior.bindings[pair - 1].positions[side] >= binding.positions[side] {
                            return Err(SubsetError::Order { slot, pair, side });
                        }
                    }
                }
            }
        }
        Ok(BoundSubsets(self, subsets))
    }
}

impl<'s, 'a> BoundSubsets<'s, '_, 'a> {
    /// The same immutable extrema bound every coordinate simultaneously.
    /// Never join possibilities from different paths or roster entries.
    pub fn replay(
        self,
        evidence: &[(u64, path::Evidence<'_>)],
    ) -> Result<Box<[CheckedSubset<'s, 'a>]>, slots::Failure> {
        self.replay_with(evidence, |row, _, _| Ok(row))
    }

    fn replay_with<T>(
        self,
        evidence: &[(u64, path::Evidence<'_>)],
        decide: impl Fn(
            CheckedSubset<'s, 'a>,
            &path::Input<'_>,
            path::Evidence<'_>,
        ) -> Result<T, path::Failure>,
    ) -> Result<Box<[T]>, slots::Failure> {
        let Self(Frozen(admitted, _), subsets) = self;
        let mut goals = subsets.iter();
        admitted.replay(evidence.iter().copied(), |entry, input, proof| {
            let subset = *goals.next().ok_or(path::Failure::Incomplete)?;
            let checked = finish(entry, input, proof)?;
            let mut outcome = SubsetOutcome::Universal;
            for (pair, &binding) in subset.bindings.iter().enumerate() {
                outcome = match point(binding, checked.embedding.result.outcome, proof)? {
                    PositionOutcome::Universal => continue,
                    PositionOutcome::NoEmbedding => SubsetOutcome::NoEmbedding,
                    PositionOutcome::Counterexample { direction, image } => {
                        SubsetOutcome::Counterexample {
                            pair,
                            direction,
                            image,
                        }
                    }
                };
                break;
            }
            decide(
                CheckedSubset {
                    checked,
                    subset,
                    outcome,
                },
                input,
                proof,
            )
        })
    }
}

/// Two unrestricted scans and at most one restricted scan per entry.
pub const MAX_JOINT_STEPS: usize = path::MAX_STEPS + scope::WIDTH;

#[derive(Debug, PartialEq, Eq)]
pub enum JointOutcome {
    /// There is a full embedding and every one satisfies the entire subset.
    All,
    /// A full satisfying map. The ordinary subset check also supplies a
    /// counterexample, so the same subset fails on a different full map.
    SomeOnly { witness: Box<[path::Image]> },
    /// Full maps exist, but none contain all the requested pairs together.
    /// This is the maximal greedy prefix under the simultaneous restrictions.
    Incompatible {
        prefix: Box<[path::Image]>,
        at: crate::paid_suffix::Span,
    },
    /// Even the unrestricted problem is impossible.
    NoEmbedding,
}

#[derive(Debug, PartialEq, Eq)]
pub struct CheckedJoint<'s, 'a> {
    pub selected: CheckedSubset<'s, 'a>,
    pub outcome: JointOutcome,
    /// Total including the original two scans, under the same approved cap.
    pub steps: usize,
}

impl<'s, 'a> BoundSubsets<'s, '_, 'a> {
    /// Decide simultaneous existence as well as universal transfer. The
    /// budget never resets between passes. Exhaustion returns
    /// slots::Failure::Replay(slot, path::Failure::Budget) without results.
    pub fn replay_joint(
        self,
        evidence: &[(u64, path::Evidence<'_>)],
    ) -> Result<Box<[CheckedJoint<'s, 'a>]>, slots::Failure> {
        self.replay_with(evidence, |selected, input, proof| {
            let budget = selected.subset.slot.budget;
            let spent = selected.checked.embedding.result.steps;
            let mut remaining = budget.checked_sub(spent).ok_or(path::Failure::Budget)?;
            let outcome = match selected.outcome {
                SubsetOutcome::NoEmbedding => JointOutcome::NoEmbedding,
                SubsetOutcome::Universal => JointOutcome::All,
                SubsetOutcome::Counterexample { direction, .. } => {
                    // One bound has already failed. If the other bound works
                    // in its entirety there is no need for a third scan.
                    let other = match direction {
                        path::Direction::Earliest => proof.latest,
                        path::Direction::Latest => proof.earliest,
                    };
                    let path::Witness::Full(images) = other else {
                        return Err(path::Failure::Incomplete);
                    };
                    let pairs = selected.subset.bindings;
                    if pairs.iter().all(|b| images[b.positions[0]] == b.image) {
                        JointOutcome::SomeOnly {
                            witness: Box::from(images),
                        }
                    } else {
                        let (path, blocked) = input.constrained_earliest(
                            pairs.iter().map(|b| b.positions),
                            &mut remaining,
                        )?;
                        match blocked {
                            None => JointOutcome::SomeOnly { witness: path },
                            Some(at) => JointOutcome::Incompatible { prefix: path, at },
                        }
                    }
                }
            };
            Ok(CheckedJoint {
                selected,
                outcome,
                steps: budget - remaining,
            })
        })
    }
}
