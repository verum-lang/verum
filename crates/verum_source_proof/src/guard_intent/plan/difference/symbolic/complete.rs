//! Receiver-side coverage for one Int function or Bool guard. Every leaf
//! uses its original component-bound Domain and violation packets. No
//! function-level verdict is read from evidence, and no argument is sampled.
//! This is neither whole-file coverage nor a claim about source execution.
use super::{
    Arm, Common, Error, List, MAX_BYTES, Outcome, Plan, Query, ReplayError, Request, Result,
    Serialize, Target, check_plan,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Selector<'a> {
    pub slot: usize,
    pub component: usize,
    pub id: &'a str,
}

/// A nonempty domain needs one packet per arm in verifier order. For
/// an empty domain every selector still needs its own domain certificate.
#[derive(Clone, Copy, Debug)]
pub struct Submission<'a> {
    pub selector: Selector<'a>,
    pub domain: &'a [u8],
    pub violations: &'a [&'a [u8]],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum CompleteOutcome {
    EmptyDomain,
    Counterexample {
        slot: usize,
        component: usize,
        arm: Arm,
    },
    NoViolationInDomain,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompleteError {
    Count { expected: usize, received: usize },
    Selector { ordinal: usize },
    Component { ordinal: usize, error: ReplayError },
    InconsistentDomain { ordinal: usize },
}

pub struct Complete<'a> {
    common: Common<'a>,
    targets: List<Target<'a>>,
}

impl<'a> Complete<'a> {
    /// Rebuild and compare the whole inventory once. Refuse the entire
    /// selection if even the last conjunct lies outside the fragment.
    pub fn prepare(source: &str, approved: &'a Plan, reported: &Plan) -> Result<Self> {
        let index = check_plan(source, approved, reported)?;
        Self::checked(approved, index)
    }

    /// Build the receiver's own goals without consuming an external report.
    /// Preserve all arithmetic and coverage checks.
    pub fn from_selection(selection: crate::guard_intent::plan::file::Selection<'a>) -> Result<Self> {
        let plan = selection.plan();
        Self::checked(plan, super::super::integer_domain(plan)?)
    }

    /// Interpret a Bool guard and its postconditions over mathematical Int
    /// and 0/1 bits. The selection must come from the receiver's FilePlan.
    /// Then is the body, Else its complement. A successful replay needs a
    /// nonempty domain and checked denials for both arms of every component.
    /// This separate projection does not attest the abstract native proof,
    /// source operator resolution or execution on a fixed-width machine.
    pub fn guard_from_selection(
        selection: crate::guard_intent::plan::file::Selection<'a>,
    ) -> Result<Self> {
        let plan = selection.plan();
        if plan.schema != "verum-guard-plan/2"
            || plan.context.result_type != super::Primitive::Bool
            || plan.context.arithmetic != "source_int_unresolved"
        {
            return Err(Error::Unsupported);
        }
        let index = u16::try_from(plan.context.parameters.len()).map_err(|_| Error::Limit)?;
        Self::checked(plan, index)
    }

    fn checked(approved: &'a Plan, index: u16) -> Result<Self> {
        let common = Common::prepare(approved, index)?;
        // Each component was already charged against the planner node limit.
        let mut targets = List::new();
        for (slot, clause) in approved.ensures.iter().enumerate() {
            if clause.conjuncts.is_empty() {
                return Err(Error::Missing);
            }
            for component in 0..clause.conjuncts.len() {
                targets.push(Target::prepare(approved, index, slot, component)?);
            }
        }
        if targets.is_empty() {
            return Err(Error::Missing);
        }
        Ok(Self { common, targets })
    }

    pub fn selectors(&self) -> impl ExactSizeIterator<Item = Selector<'a>> + '_ {
        self.targets.iter().map(|t| t.selector)
    }

    pub fn arms(&self) -> &'static [Arm] {
        self.common.arms()
    }

    /// Export the original component request, never a new proof profile.
    pub fn with_request<T>(
        &self,
        selector: Selector<'_>,
        query: Query,
        receive: impl FnOnce(Request<'_>) -> T,
    ) -> Result<T> {
        let key = (selector.slot, selector.component);
        let index = self
            .targets
            .as_slice()
            .binary_search_by_key(&key, |t| (t.selector.slot, t.selector.component))
            .map_err(|_| Error::Missing)?;
        let target = &self.targets[index];
        if target.selector != selector {
            return Err(Error::ChangedRoot);
        }
        self.common.with_request(target, query, receive)
    }

    /// Require the exact ordered inventory first. Replay all independently
    /// bound packets under one byte budget. A later refusal invalidates even
    /// an earlier counterexample as an answer for this complete submission.
    pub fn replay(
        &self,
        submitted: &[Submission<'_>],
    ) -> std::result::Result<CompleteOutcome, CompleteError> {
        if submitted.len() != self.targets.len() {
            return Err(CompleteError::Count {
                expected: self.targets.len(),
                received: submitted.len(),
            });
        }
        for (ordinal, (expected, packet)) in self.selectors().zip(submitted).enumerate() {
            if packet.selector != expected {
                return Err(CompleteError::Selector { ordinal });
            }
        }
        let mut remaining = MAX_BYTES;
        let mut outcome = CompleteOutcome::NoViolationInDomain;
        for (ordinal, (target, packet)) in self.targets.iter().zip(submitted).enumerate() {
            let checked = self
                .common
                .replay(target, packet.domain, packet.violations, &mut remaining)
                .map_err(|error| CompleteError::Component { ordinal, error })?;
            if ordinal != 0
                && (checked == Outcome::EmptyDomain) != (outcome == CompleteOutcome::EmptyDomain)
            {
                return Err(CompleteError::InconsistentDomain { ordinal });
            }
            match checked {
                Outcome::EmptyDomain => outcome = CompleteOutcome::EmptyDomain,
                Outcome::Counterexample(arm) if outcome == CompleteOutcome::NoViolationInDomain => {
                    let Selector {
                        slot, component, ..
                    } = target.selector;
                    outcome = CompleteOutcome::Counterexample {
                        slot,
                        component,
                        arm,
                    };
                }
                _ => {}
            }
        }
        Ok(outcome)
    }
}
