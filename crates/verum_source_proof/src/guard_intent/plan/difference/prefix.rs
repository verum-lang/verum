//! Stop at the first counterexample in approved source order. The receiver
//! derives the outcome from proofs. A report is never itself evidence.
use super::{
    ARITHMETIC, Arithmetic, BoundPlan, Conclusion, List, Plan, Query, ReplayError, Serialize, Text,
    branch, wire,
};
use crate::sha256;
use verum_common::Maybe;
use verum_proof::admission::MAX_BYTES;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Outcome {
    OutsideDomain,
    Incomplete,
    Counterexample,
    NoViolationAtPoint,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ComponentState {
    Unsubmitted,
    Replayed {
        packet_sha256: Text,
        /// Satisfiability of the *violation* query, including the body.
        violation: Conclusion,
    },
}

/// Signed mathematical Int projection only. The ordered argument values
/// correspond to the plan's typed telescope. A counterexample adds exactly
/// one value for the final result coordinate. Retain the original packets.
#[derive(Debug, Serialize)]
pub struct PrefixReport<'a> {
    pub schema: &'static str,
    pub profile: &'static str,
    pub projection_arithmetic: Arithmetic,
    pub checker: Text,
    pub reader: Text,
    pub plan: &'a Plan,
    pub arguments: &'a [i64],
    pub domain_packet_sha256: Text,
    pub domain: Conclusion,
    /// One entry per conjunct, in plan order, including the unsubmitted tail.
    pub components: List<(&'a str, ComponentState)>,
    pub outcome: Outcome,
    pub counterexample_result: Maybe<i64>,
}

impl BoundPlan<'_> {
    /// Check the domain separately. An excluded point cannot give a vacuous
    /// success. A truncated prefix before any violation remains incomplete.
    /// Invalid, unsupported and over-budget evidence returns an error, never
    /// partial credit. No conclusion about other inputs or CLI runs follows.
    pub fn replay_prefix(
        &self,
        domain_packet: &[u8],
        packets: &[&[u8]],
    ) -> Result<PrefixReport<'_>, ReplayError> {
        let mut remaining = MAX_BYTES;
        let mut charge = |bytes: &[u8]| {
            remaining = remaining
                .checked_sub(bytes.len())
                .ok_or(ReplayError::Packet(wire::Error::ResourceExhausted))?;
            Ok::<_, ReplayError>(())
        };
        charge(domain_packet)?;
        let domain = self.replay(Query::Domain, domain_packet)?;
        let mut outcome = match domain {
            Conclusion::Unsat => Outcome::OutsideDomain,
            Conclusion::Sat => Outcome::NoViolationAtPoint,
        };
        let mut counterexample_result = None;
        let mut pending = packets.iter().copied();
        let mut components = List::new();
        for (slot, parts) in self.slots.iter().enumerate() {
            for (component, part) in parts.iter().enumerate() {
                let Some(packet) = pending.next() else {
                    if outcome == Outcome::NoViolationAtPoint {
                        outcome = Outcome::Incomplete;
                    }
                    components.push((part.id, ComponentState::Unsubmitted));
                    continue;
                };
                if outcome != Outcome::NoViolationAtPoint {
                    return Err(ReplayError::TrailingPacket);
                }
                charge(packet)?;
                let violation = self.replay(Query::Violation { slot, component }, packet)?;
                if violation == Conclusion::Sat {
                    // Each accepted model satisfies the fixed arguments and
                    // the result equation. This fragment fixes a unique result
                    // in every branch, including when the domain model used a
                    // different (unconstrained) result. Never trust a sidecar.
                    let body = self
                        .body
                        .as_ref()
                        .map_err(|e| ReplayError::Projection(*e))?;
                    counterexample_result = Some(body.value);
                    outcome = Outcome::Counterexample;
                }
                components.push((
                    part.id,
                    ComponentState::Replayed {
                        packet_sha256: sha256(packet).into(),
                        violation,
                    },
                ));
            }
        }
        if pending.next().is_some() {
            return Err(ReplayError::TrailingPacket);
        }
        Ok(PrefixReport {
            schema: "verum-int-violation-prefix/1",
            profile: branch::PROFILE,
            projection_arithmetic: ARITHMETIC,
            checker: branch::checker_identity().to_hex().as_str().into(),
            reader: wire::reader_identity().to_hex().as_str().into(),
            plan: self.plan,
            arguments: &self.arguments,
            domain_packet_sha256: sha256(domain_packet).into(),
            domain,
            components,
            outcome,
            counterexample_result,
        })
    }
}
