//! One component or the entire ordered inventory over mathematical Int.
//!
//! No argument values or bounds on source integers are imposed. The receiver
//! approves the complete typed inventory first. Every Bool input has an
//! explicit, bijective 0/1 representation bound by that inventory. The
//! opt-in Bool guard projection gives its result the same encoding. Domain
//! contains these sort constraints and requires. A violation adds one body
//! equation, the applicable guard and the denial of one component. Sibling
//! postconditions are never premises. Guard and complement partition all
//! integers, independently of submitted models. This is not execution of
//! Verum Int or an assertion that a given arm is reachable.
//!
//! The projection manifest is separate from the point profile, even for an
//! empty argument list. The underlying signed difference wire is unchanged.
//! Proofs use its representability and resource limits. A failure at any
//! layer, including an unencodable witness, is never a logical conclusion.
use super::{
    Atom, Conclusion, Error, List, Manifest, Op, Plan, Primitive, ReplayError, Request, Result,
    Role, Row, Serialize, Sort, Term, Text, check_plan, complement, variables, wire,
};
use verum_proof::admission::MAX_BYTES;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Arm {
    Direct,
    Then,
    Else,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Query {
    Domain,
    Violation(Arm),
}

/// A result about only the selected component. EmptyDomain gives no credit.
/// The first satisfiable arm identifies a checked violation, not a first point.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Outcome {
    EmptyDomain,
    Counterexample(Arm),
    NoViolationInDomain,
}

pub(super) mod clauses;
mod complete;
pub use complete::{Complete, CompleteError, CompleteOutcome, Selector, Submission};

/// Validated once for one complete declaration. The digest of the full plan,
/// the input premises and the selected body's syntax are shared by all leaves.
struct Common<'a> {
    variables: List<(&'a str, Sort)>,
    premises: clauses::Rows,
    result: Term,
    body: clauses::Body,
    prefix: Manifest,
}

struct Target<'a> {
    selector: Selector<'a>,
    denied: clauses::Rows,
}

impl<'a> Target<'a> {
    fn prepare(plan: &'a Plan, index: u16, slot: usize, component: usize) -> Result<Self> {
        let target = plan
            .ensures
            .get(slot)
            .and_then(|s| s.conjuncts.get(component))
            .ok_or(Error::Missing)?;
        let id = target.id.as_str();
        Ok(Self {
            selector: Selector {
                slot,
                component,
                id,
            },
            denied: clauses::denial(
                target.formula.postfix.as_slice(),
                index,
                id,
                plan.context.result_type,
            )?,
        })
    }
}

pub struct Symbolic<'a> {
    common: Common<'a>,
    target: Target<'a>,
}

impl<'a> Symbolic<'a> {
    /// Bool and Int parameters, Int result. Admit flat groups of Boolean
    /// flags or comparisons, one optional outer postcondition implication
    /// and at most one selection. Additions require a literal shift.
    pub fn prepare(
        source: &str,
        approved: &'a Plan,
        reported: &Plan,
        slot: usize,
        component: usize,
    ) -> Result<Self> {
        let index = check_plan(source, approved, reported)?;
        let target = Target::prepare(approved, index, slot, component)?;
        let common = Common::prepare(approved, index)?;
        Ok(Self { common, target })
    }

    pub fn arms(&self) -> &'static [Arm] {
        self.common.arms()
    }

    /// Domain leaves the last (result) coordinate free. This permits even
    /// constant comparisons without synthesizing a new constrained variable.
    pub fn with_request<T>(
        &self,
        query: Query,
        receive: impl FnOnce(Request<'_>) -> T,
    ) -> Result<T> {
        self.common.with_request(&self.target, query, receive)
    }

    /// A nonempty domain requires every arm, even after a counterexample.
    pub fn replay(
        &self,
        domain: &[u8],
        violations: &[&[u8]],
    ) -> std::result::Result<Outcome, ReplayError> {
        let mut remaining = MAX_BYTES;
        self.common
            .replay(&self.target, domain, violations, &mut remaining)
    }
}

impl<'a> Common<'a> {
    fn prepare(approved: &'a Plan, index: u16) -> Result<Self> {
        let premises = clauses::premises(approved, index)?;
        let formula = approved.context.result_equals.postfix.as_slice();
        let (body, tag) = match approved.context.result_type {
            Primitive::Int => (
                clauses::body(formula, index)?,
                "verum-int-symbolic-component/1",
            ),
            Primitive::Bool => (
                clauses::guard(formula, index)?,
                "verum-bool-symbolic-component/1",
            ),
        };
        Ok(Self {
            variables: variables(approved),
            premises,
            result: Term::Var(index),
            body,
            prefix: Manifest::start(approved, tag)?,
        })
    }
    /// The verifier selects the arm inventory and its ordering.
    fn arms(&self) -> &'static [Arm] {
        if self.body.split.is_some() {
            &[Arm::Then, Arm::Else]
        } else {
            &[Arm::Direct]
        }
    }

    /// Domain checks only sorts and input premises. An Int result is free.
    /// A Bool result is a bit with no equation until a violation is checked.
    fn with_request<T>(
        &self,
        target: &Target<'_>,
        query: Query,
        receive: impl FnOnce(Request<'_>) -> T,
    ) -> Result<T> {
        let equation;
        let mut rows: List<_> = self.premises.iter().collect();
        if let Query::Violation(arm) = query {
            let (rhs, conditions) = match (self.body.split.as_deref(), arm) {
                (None, Arm::Direct) => (self.body.yes, None),
                (Some((_, positive, _)), Arm::Then) => (self.body.yes, Some(positive)),
                (Some((no, _, negative)), Arm::Else) => (*no, Some(negative)),
                _ => return Err(Error::Missing),
            };
            equation = [Atom::Eq(self.result, rhs)];
            rows.push(Row {
                label: "body",
                role: Role::Fixed,
                any: &equation,
            });
            if let Some(conjunction) = conditions {
                rows.extend(conjunction.iter());
            }
            rows.extend(target.denied.iter());
        }
        let mut prefix = self.prefix.clone();
        prefix.element((target.selector.slot, target.selector.component))?;
        Ok(receive(Request {
            source_manifest_sha256: prefix.finish(query)?,
            variables: self.variables.as_slice(),
            rows: rows.as_slice(),
        }))
    }

    /// Require a separately checked nonempty domain before accepting all
    /// arm packets in source order. Do not stop at an early counterexample:
    /// even a satisfiable first arm cannot conceal a missing second packet.
    fn replay(
        &self,
        target: &Target<'_>,
        domain: &[u8],
        violations: &[&[u8]],
        remaining: &mut usize,
    ) -> std::result::Result<Outcome, ReplayError> {
        let mut check = |query, bytes: &[u8]| {
            *remaining = remaining
                .checked_sub(bytes.len())
                .ok_or(ReplayError::Packet(wire::Error::ResourceExhausted))?;
            self.with_request(target, query, |request| wire::replay(request, bytes))
                .map_err(ReplayError::Projection)?
                .map_err(ReplayError::Packet)
        };
        if check(Query::Domain, domain)? == Conclusion::Unsat {
            return if violations.is_empty() {
                Ok(Outcome::EmptyDomain)
            } else {
                Err(ReplayError::TrailingPacket)
            };
        }
        let arms = self.arms();
        if violations.len() < arms.len() {
            return Err(ReplayError::Projection(Error::Missing));
        }
        if violations.len() > arms.len() {
            return Err(ReplayError::TrailingPacket);
        }
        let mut outcome = Outcome::NoViolationInDomain;
        for (&arm, &packet) in arms.iter().zip(violations) {
            let result = check(Query::Violation(arm), packet)?;
            if result == Conclusion::Sat && outcome == Outcome::NoViolationInDomain {
                outcome = Outcome::Counterexample(arm);
            }
        }
        Ok(outcome)
    }
}
