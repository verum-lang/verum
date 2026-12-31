//! Canonical statement and one signed integer witness, shared by the
//! single-counterexample client and the whole-file receiver. The checking
//! path never deserializes a producer's receipt or trusts a verdict flag.
use super::{Goal, Obligation, Refusal, Witness};
use crate::{
    decode_bounded_json,
    guard_intent::plan::{
        Plan,
        difference::{ARITHMETIC, Arithmetic, affine::conditional::Query},
    },
    sha256,
};
use serde::{Deserialize, Serialize};
use std::io::{self, Write};
use verum_common::{List, Text};
use verum_proof::admission::{MAX_BYTES, MAX_NODES};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    Limit,
    Encoding,
    PlanMismatch,
    GoalSha256,
    GoalMismatch,
    Truncated,
    ResourceExhausted,
    Malformed,
    TargetMismatch,
    Noncanonical,
    InvalidResult,
    Check(Refusal),
}
type Result<T> = std::result::Result<T, Failure>;

#[derive(Default)]
struct Output(List<u8>);
impl Write for Output {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() >= MAX_BYTES - self.0.len() {
            return Err(io::ErrorKind::WriteZero.into());
        }
        self.0.extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Compact UTF-8 JSON with exactly one LF, bounded during serialization.
pub fn line(x: &impl Serialize) -> Result<List<u8>> {
    let mut out = Output::default();
    serde_json::to_writer(&mut out, x).map_err(|e| {
        if e.is_io() {
            Failure::Limit
        } else {
            Failure::Encoding
        }
    })?;
    out.0.push(b'\n');
    Ok(out.0)
}

#[derive(Serialize)]
struct Review<'a> {
    stage: &'static str,
    int_plan_sha256: &'a str,
    arithmetic: Arithmetic,
    plan: &'a Plan,
    query: Query,
    goal: Goal<'a>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Packet {
    pub goal_sha256: Text,
    pub inputs: List<i64>,
    pub result: Text,
}

pub struct Statement<'a> {
    obligation: Obligation<'a>,
    plan_pin: Text,
    canonical: List<u8>,
}
pub struct Bound<'a> {
    obligation: Obligation<'a>,
    plan_pin: Text,
    goal_pin: Text,
}

#[derive(Debug, Serialize)]
pub struct Receipt<'a> {
    outcome: &'static str,
    int_plan_sha256: Text,
    goal_sha256: Text,
    witness_sha256: Text,
    checked: Verified<'a>,
}
#[derive(Debug, Serialize)]
struct Verified<'a> {
    goal: Goal<'a>,
    inputs: List<i64>,
    #[serde(serialize_with = "super::decimal")]
    result: i128,
}
impl Receipt<'_> {
    pub fn witness(&self) -> Witness<'_> {
        Witness {
            goal: self.checked.goal,
            inputs: self.checked.inputs.as_slice(),
            result: self.checked.result,
        }
    }
    pub fn witness_sha256(&self) -> &str {
        self.witness_sha256.as_str()
    }
}

impl<'a> Obligation<'a> {
    pub fn statement(self, plan_pin: &str) -> Result<Statement<'a>> {
        if sha256(line(self.plan)?.as_slice()) != plan_pin {
            return Err(Failure::PlanMismatch);
        }
        let canonical = line(&Review {
            stage: "goal",
            int_plan_sha256: plan_pin,
            arithmetic: ARITHMETIC,
            plan: self.plan,
            query: Query::Inactive(self.goal.arm),
            goal: self.goal,
        })?;
        Ok(Statement {
            obligation: self,
            plan_pin: plan_pin.into(),
            canonical,
        })
    }
}

impl<'a> Statement<'a> {
    pub fn bytes(&self) -> &[u8] {
        self.canonical.as_slice()
    }
    pub fn into_bytes(self) -> List<u8> {
        self.canonical
    }
    /// The pin comes from a separate approval and never from Packet.
    pub fn bind(self, approved: &[u8], expected_sha256: &str) -> Result<Bound<'a>> {
        if approved.len() > MAX_BYTES {
            return Err(Failure::Limit);
        }
        if sha256(approved) != expected_sha256 {
            return Err(Failure::GoalSha256);
        }
        if self.bytes() != approved {
            return Err(Failure::GoalMismatch);
        }
        Ok(Bound {
            obligation: self.obligation,
            plan_pin: self.plan_pin,
            goal_pin: expected_sha256.into(),
        })
    }
}

impl<'a> Bound<'a> {
    pub fn replay(&self, bytes: &[u8]) -> Result<Receipt<'a>> {
        if bytes.len() > MAX_BYTES {
            return Err(Failure::Limit);
        }
        if !bytes.ends_with(b"\n") {
            return Err(Failure::Truncated);
        }
        // Two object separators and at most MAX_NODES-1 array separators.
        if bytes.iter().filter(|&&b| b == b',').count() > MAX_NODES + 1 {
            return Err(Failure::ResourceExhausted);
        }
        let p: Packet = decode_bounded_json(bytes, MAX_BYTES, 2).map_err(|_| Failure::Malformed)?;
        if p.goal_sha256 != self.goal_pin {
            return Err(Failure::TargetMismatch);
        }
        if line(&p)?.as_slice() != bytes {
            return Err(Failure::Noncanonical);
        }
        let result = p
            .result
            .as_str()
            .parse::<i128>()
            .map_err(|_| Failure::InvalidResult)?;
        if result.to_string() != p.result.as_str() {
            return Err(Failure::InvalidResult);
        }
        let goal = self.obligation.goal();
        let checked = self
            .obligation
            .replay(Witness {
                goal,
                inputs: p.inputs.as_slice(),
                result,
            })
            .map_err(Failure::Check)?;
        let result = checked.witness().result;
        Ok(Receipt {
            outcome: "Counterexample",
            int_plan_sha256: self.plan_pin.clone(),
            goal_sha256: self.goal_pin.clone(),
            witness_sha256: sha256(bytes).into(),
            checked: Verified {
                goal,
                inputs: p.inputs,
                result,
            },
        })
    }
}
