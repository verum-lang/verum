//! An addressed terminal counterexample over a complete receiver-side
//! inventory. Never promote a refuted leaf to a replay of a whole stream.
//! In particular, its siblings may have neither been submitted nor checked.
//!
//! First pin the WholeFile plan and prepare all clients in source order.
//! Choose a stream, its local component ordinal and arm. Independently
//! approve the exact violation-replay goal and its SHA-256. Only a Bound
//! receiver accepts a witness packet. Every other leaf stays Unchecked.
use super::{Arm, Job, List, Review, Selector, Serialize, Target};
use crate::guard_intent::plan::difference::affine::conditional::violation::{Refusal, wire};
use verum_proof::admission::MAX_NODES;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    MissingStream,
    WrongClient,
    AddressMismatch,
    Limit,
    Projection(Refusal),
    Wire(wire::Failure),
}
type Result<T> = std::result::Result<T, Failure>;

pub struct Pending<'a, 'p> {
    review: &'a Review<'p>,
    stream: usize,
    local: usize,
    statement: wire::Statement<'p>,
}
pub struct Bound<'a, 'p> {
    review: &'a Review<'p>,
    stream: usize,
    local: usize,
    witness: wire::Bound<'p>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Serialize)]
pub enum State {
    Unchecked,
    Counterexample,
}

#[derive(Debug, Serialize)]
pub struct Component<'a> {
    /// Zero-based within the full source in declaration and conjunct order.
    pub file_ordinal: usize,
    /// Index into the immutable ordered list of reviewed streams.
    pub stream: usize,
    pub local_ordinal: usize,
    pub selector: Selector<'a>,
    pub state: State,
}

/// Output only. One terminal VC, never an overall file verdict.
#[derive(Serialize)]
pub struct Terminal<'a, 'p> {
    file_plan_sha256: &'a str,
    targets: List<&'a Target<'p>>,
    components: List<Component<'p>>,
    counterexample: wire::Receipt<'p>,
}
impl<'a, 'p> Terminal<'a, 'p> {
    pub fn components(&self) -> &[Component<'p>] {
        self.components.as_slice()
    }
    pub fn counterexample(&self) -> &wire::Receipt<'p> {
        &self.counterexample
    }
}

impl<'p> Review<'p> {
    pub fn violation<'a>(
        &'a self,
        stream: usize,
        local_ordinal: usize,
        arm: Arm,
    ) -> Result<Pending<'a, 'p>> {
        let (target, job) = self.jobs.get(stream).ok_or(Failure::MissingStream)?;
        let Job::Conditional(split) = job else {
            return Err(Failure::WrongClient);
        };
        let selected = split
            .violation(local_ordinal, arm)
            .map_err(Failure::Projection)?;
        let goal = selected.goal();
        if target.selectors.get(local_ordinal) != Some(&goal.selector)
            || target.domain_id != goal.domain_id
            || target.declaration != goal.source.declaration.as_str()
            || goal.ordinal != local_ordinal
        {
            return Err(Failure::AddressMismatch);
        }
        let statement = selected
            .statement(target.plan_sha256.as_str())
            .map_err(Failure::Wire)?;
        Ok(Pending {
            review: self,
            stream,
            local: local_ordinal,
            statement,
        })
    }
}

impl<'a, 'p> Pending<'a, 'p> {
    /// Same bytes as violation-replay --goal for the receiver's declaration.
    pub fn goal(&self) -> &[u8] {
        self.statement.bytes()
    }
    pub fn bind(self, approved: &[u8], expected_sha256: &str) -> Result<Bound<'a, 'p>> {
        let witness = self
            .statement
            .bind(approved, expected_sha256)
            .map_err(Failure::Wire)?;
        Ok(Bound {
            review: self.review,
            stream: self.stream,
            local: self.local,
            witness,
        })
    }
}

impl<'a, 'p> Bound<'a, 'p> {
    pub fn replay(&self, packet: &[u8]) -> Result<Terminal<'a, 'p>> {
        let checked = self.witness.replay(packet).map_err(Failure::Wire)?;
        let mut components = List::new();
        for (stream, target) in self.review.targets().enumerate() {
            for (local_ordinal, &selector) in target.selectors.iter().enumerate() {
                if components.len() >= MAX_NODES {
                    return Err(Failure::Limit);
                }
                let state = if (stream, local_ordinal) == (self.stream, self.local) {
                    State::Counterexample
                } else {
                    State::Unchecked
                };
                components.push(Component {
                    file_ordinal: components.len(),
                    stream,
                    local_ordinal,
                    selector,
                    state,
                });
            }
        }
        Ok(Terminal {
            file_plan_sha256: self.review.pin,
            targets: self.review.targets().collect(),
            components,
            counterexample: checked,
        })
    }
}
