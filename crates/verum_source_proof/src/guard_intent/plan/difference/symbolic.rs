//! One symbolic postcondition component over unbounded mathematical Int.
//!
//! No argument assignments or hidden variable bounds are added. The receiver
//! first approves the complete source inventory and selects the component.
//! Domain contains only requires. A violation adds one body equation, its
//! exact guard when applicable, and denial of that one component. Sibling
//! postconditions are never premises. Guard and complement partition all
//! integers, independently of submitted models. This is not execution of
//! Verum Int or an assertion that a given arm is reachable.
//!
//! The projection manifest is separate from the point profile, even for an
//! empty argument list. The underlying signed difference wire is unchanged.
//! Proofs use its representability and resource limits. A failure at any
//! layer, including an unencodable witness, is never a logical conclusion.
use super::{
    Atom, Conclusion, Error, List, Manifest, Op, Plan, ReplayError, Request, Result, Role, Row,
    Selection, Serialize, Sort, Term, Text, append_requires, check_plan, comparisons, complement,
    fixed_rows, selection, variables, wire,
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

pub struct Symbolic<'a> {
    variables: List<(&'a str, Sort)>,
    premises: List<(Text, Atom)>,
    denied: List<(Text, Atom)>,
    result: Term,
    body: Selection,
    prefix: Manifest,
}

impl<'a> Symbolic<'a> {
    /// Pure Int parameters only. Requires are conjunctions of comparisons;
    /// the selected component is a comparison or a flat disjunction. Each
    /// operand and each arm is a parameter or literal (also result in a
    /// postcondition). At most one comparison-controlled body selection.
    pub fn prepare(
        source: &str,
        approved: &'a Plan,
        reported: &Plan,
        slot: usize,
        component: usize,
    ) -> Result<Self> {
        let index = check_plan(source, approved, reported)?;
        let target = approved
            .ensures
            .get(slot)
            .and_then(|s| s.conjuncts.get(component))
            .ok_or(Error::Missing)?;
        let mut premises = List::new();
        append_requires(approved, index, &mut premises)?;
        let body = selection(&approved.context.result_equals, index)?;
        let atoms = comparisons(&target.formula, index, Op::Or)?;
        let denied = super::deny(target.id.as_str(), atoms.as_slice());
        let mut prefix = Manifest::start(approved, "verum-int-symbolic-component/1")?;
        prefix.element((slot, component))?;
        Ok(Self {
            variables: variables(approved),
            premises,
            denied,
            result: Term::Var(index),
            body,
            prefix,
        })
    }

    /// The verifier selects the arm inventory and its ordering.
    pub fn arms(&self) -> &'static [Arm] {
        match self.body {
            Selection::Direct(_) => &[Arm::Direct],
            Selection::Select { .. } => &[Arm::Then, Arm::Else],
        }
    }

    /// Domain leaves the last (result) coordinate free. This permits even
    /// constant comparisons without synthesizing a new constrained variable.
    pub fn with_request<T>(
        &self,
        query: Query,
        receive: impl FnOnce(Request<'_>) -> T,
    ) -> Result<T> {
        let equation;
        let condition;
        let mut rows: List<_> = fixed_rows(self.premises.as_slice()).collect();
        if let Query::Violation(arm) = query {
            let (rhs, guard) = match (self.body, arm) {
                (Selection::Direct(value), Arm::Direct) => (value, None),
                (Selection::Select { guard, yes, .. }, Arm::Then) => (yes, Some(guard)),
                (Selection::Select { guard, no, .. }, Arm::Else) => (no, Some(complement(guard))),
                _ => return Err(Error::Missing),
            };
            equation = [Atom::Eq(self.result, rhs)];
            rows.push(Row {
                label: "body",
                role: Role::Fixed,
                any: &equation,
            });
            if let Some(atom) = guard {
                condition = [atom];
                rows.push(Row {
                    label: "body:condition",
                    role: Role::Fixed,
                    any: &condition,
                });
            }
            rows.extend(fixed_rows(self.denied.as_slice()));
        }
        Ok(receive(Request {
            source_manifest_sha256: self.prefix.finish(query)?,
            variables: self.variables.as_slice(),
            rows: rows.as_slice(),
        }))
    }

    /// Require a separately checked nonempty domain before accepting all
    /// arm packets in source order. Do not stop at an early counterexample:
    /// even a satisfiable first arm cannot conceal a missing second packet.
    pub fn replay(
        &self,
        domain: &[u8],
        violations: &[&[u8]],
    ) -> std::result::Result<Outcome, ReplayError> {
        let mut remaining = MAX_BYTES;
        let mut check = |query, bytes: &[u8]| {
            remaining = remaining
                .checked_sub(bytes.len())
                .ok_or(ReplayError::Packet(wire::Error::ResourceExhausted))?;
            self.with_request(query, |request| wire::replay(request, bytes))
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
