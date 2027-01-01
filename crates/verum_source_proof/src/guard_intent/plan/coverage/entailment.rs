//! Whole-file affine entailment over mathematical Int. The receiver pins
//! int_plan --whole-file and every ordered --statement-all, --statement-if or
//! --statement-paths output (including its final LF) before accepting any evidence.
//! Only a complete replay returns a receipt. A rejected tail invalidates
//! the aggregate even if an earlier function has a real counterexample.
use super::{
    Approved, Failure, List, MAX_BYTES, MAX_NODES, Submission, TOTAL, Text, charge, digest,
};
use crate::guard_intent::plan::{
    difference::{
        ARITHMETIC,
        affine::entailment::{self as direct, Refusal, ReplayError, branches},
    },
    file::Selection,
};
use serde::{
    Deserialize, Deserializer, Serialize,
    de::{MapAccess, Visitor, value::MapAccessDeserializer},
};
use serde_json::Value;
use std::{fmt, marker::PhantomData};
use verum_common::Maybe;

pub const PROFILE: &str = "verum-int-affine-entailment-file/1";

/// Supplied independently of the proof packets, in declaration order.
pub struct Required<'a> {
    pub declaration: &'a str,
    pub profile: &'a str,
    pub statement_sha256: &'a str,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rejection {
    Coverage(Failure),
    Projection(usize, Refusal),
    Missing(usize),
    Malformed(usize),
    BranchCount(usize),
    Selector {
        function: usize,
        ordinal: usize,
    },
    /// The selector matched. The supplied proof or model failed on this row.
    Record {
        function: usize,
        ordinal: usize,
        cause: Refusal,
    },
    /// No single verified selector owns this error, e.g. the domain witness.
    Replay(usize, Refusal),
    Receipt(usize),
}

impl From<Failure> for Rejection {
    fn from(value: Failure) -> Self {
        Self::Coverage(value)
    }
}

/// An absent row in the approved statement. All fields come from the
/// receiver's plan. Indices refer to the full inventory before any omissions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct MissingRecord<'a> {
    pub function: usize,
    pub ordinal: usize,
    pub slot: usize,
    pub component: usize,
    pub id: &'a str,
    pub arm: Maybe<&'a str>,
    pub span: &'a crate::SourceSpan,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReplayDiagnostic<'a> {
    pub rejection: Rejection,
    /// Present only for BranchCount on a strict ordered subsequence.
    pub first_missing: Maybe<MissingRecord<'a>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Outcome {
    Proved,
    Refuted,
}

#[derive(Debug, Serialize)]
pub struct Function<'a> {
    pub declaration: &'a str,
    /// SHA-256 of int_plan NAME including LF, for this same source.
    pub plan_sha256: Text,
    pub domain_id: &'a str,
    /// Exact result of the existing single-declaration replay.
    pub receipt: Value,
}

#[derive(Debug, Serialize)]
pub struct Receipt<'a> {
    pub profile: &'static str,
    pub arithmetic: &'static str,
    pub machine_arithmetic: &'static str,
    pub source_sha256: &'a str,
    pub file_plan_sha256: &'a str,
    pub functions: List<Function<'a>>,
    pub outcome: Outcome,
}

// Project only selectors on the first pass. The original bytes (including
// any duplicate keys) must reach the profile's typed decoder unchanged.
#[derive(Deserialize, PartialEq, Eq)]
struct Address {
    id: Box<str>,
    #[serde(default, deserialize_with = "present_arm")]
    arm: Maybe<Box<str>>,
}

// Absence denotes the direct profile. An explicit null is never an arm.
fn present_arm<'de, D: serde::Deserializer<'de>>(de: D) -> Result<Maybe<Box<str>>, D::Error> {
    Box::<str>::deserialize(de).map(Some)
}

#[derive(Deserialize)]
struct Goal {
    slot: usize,
    component: usize,
    #[serde(flatten)]
    address: Address,
}

#[derive(Deserialize)]
struct Statement {
    profile: Text,
    plan_sha256: Text,
    goals: Box<[Goal]>,
}

// A derived struct also accepts positional sequences. Require actual
// objects at both untrusted boundaries, forwarding the original map so
// the derive still sees duplicate keys, even with different JSON escapes.
struct Object<T>(T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Object<T> {
    fn deserialize<D: Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct Fields<T>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for Fields<T> {
            type Value = Object<T>;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("an object with named fields")
            }

            fn visit_map<M: MapAccess<'de>>(self, fields: M) -> Result<Self::Value, M::Error> {
                T::deserialize(MapAccessDeserializer::new(fields)).map(Object)
            }
        }
        de.deserialize_map(Fields(PhantomData))
    }
}

#[derive(Deserialize)]
struct Header {
    statement_sha256: Box<str>,
    records: Box<[Object<Address>]>,
}

type Replay = fn(Selection<'_>, &[u8]) -> direct::Checked;

struct Job<'a> {
    selection: Selection<'a>,
    pin: Text,
    statement: Statement,
    replay: Replay,
}

impl Job<'_> {
    // A short stream can also contain reordered, duplicated or foreign
    // selectors. Verify the entire subsequence before naming the first gap.
    fn first_missing(
        &self,
        function: usize,
        records: &[Object<Address>],
    ) -> Maybe<MissingRecord<'_>> {
        let goals = &self.statement.goals;
        if records.len() >= goals.len() {
            return None;
        }
        let mut remaining = records;
        let mut gap = None;
        for (ordinal, goal) in goals.iter().enumerate() {
            if remaining.first().is_some_and(|r| r.0 == goal.address) {
                remaining = &remaining[1..];
                continue;
            }
            // Skipping this goal must leave room for every remaining row.
            if goals.len() - ordinal <= remaining.len() {
                return None;
            }
            gap.get_or_insert((ordinal, goal));
            if remaining.is_empty() {
                break;
            }
        }
        let (ordinal, goal) = gap?;
        let slot = self.selection.plan().ensures.get(goal.slot)?;
        let leaf = slot.conjuncts.get(goal.component)?;
        Some(MissingRecord {
            function,
            ordinal,
            slot: goal.slot,
            component: goal.component,
            id: &goal.address.id,
            arm: goal.address.arm.as_deref(),
            span: &leaf.formula.span,
        })
    }

    // The only caller supplies a freshly computed client receipt. Do not
    // publish a summary if its ordered records fail to cover the statement.
    fn checked_outcome(&self, receipt: &Value, evidence: &[u8]) -> Maybe<Outcome> {
        let rows = receipt.get("records")?.as_array()?;
        if rows.is_empty()
            || rows.len() != self.statement.goals.len()
            || receipt["profile"] != self.statement.profile.as_str()
            || receipt["arithmetic"] != ARITHMETIC.domain
            || receipt["machine_arithmetic"] != "not_checked"
            || receipt["statement_sha256"] != self.pin.as_str()
            || receipt["evidence_sha256"] != crate::sha256(evidence).as_str()
        {
            return None;
        }
        let mut refuted = false;
        for (row, goal) in rows.iter().zip(self.statement.goals.iter()) {
            let arm = match row.get("arm") {
                Some(value) => Some(value.as_str()?),
                None => None,
            };
            if row["id"].as_str()? != goal.address.id.as_ref()
                || arm != goal.address.arm.as_deref()
                || row["slot"].as_u64()? != goal.slot as u64
                || row["component"].as_u64()? != goal.component as u64
            {
                return None;
            }
            match row["outcome"].as_str()? {
                "proved" => {}
                "unreachable" if arm.is_some() => {}
                "refuted" => refuted = true,
                _ => return None,
            }
        }
        match (refuted, receipt["outcome"].as_str()?) {
            (false, "proved") => Some(Outcome::Proved),
            (true, "refuted") => Some(Outcome::Refuted),
            _ => None,
        }
    }
}

pub struct Review<'a> {
    file_pin: &'a str,
    jobs: List<Job<'a>>,
}

impl Approved {
    /// Start from the receiver's whole-file plan. No selection, including
    /// an --only request naming all functions, can create this approval.
    pub fn prepare_entailment(&self, expected: &[Required<'_>]) -> Result<Review<'_>, Rejection> {
        if expected.is_empty() || expected.len() != self.file.plans().len() {
            return Err(Failure::Count.into());
        }
        let mut left = TOTAL;
        let mut nodes = MAX_NODES;
        let mut jobs = List::new();
        for (i, (selection, required)) in self.file.selections().zip(expected).enumerate() {
            if selection.plan().context.owner.declaration != required.declaration {
                return Err(Failure::DeclarationOrder.into());
            }
            let (statement, replay) = match required.profile {
                direct::PROFILE => (
                    direct::statement(selection),
                    direct::replay_indexed as Replay,
                ),
                branches::PROFILE => (
                    branches::statement(selection),
                    branches::replay_indexed as Replay,
                ),
                branches::PATH_PROFILE => (
                    branches::path_statement(selection),
                    branches::replay_paths_indexed as Replay,
                ),
                _ => return Err(Failure::Projection.into()),
            };
            let statement = statement.map_err(|e| Rejection::Projection(i, e))?;
            let pin = digest(&statement, &mut left, true)?;
            if pin.as_str() != required.statement_sha256 {
                return Err(Failure::Target(i).into());
            }
            let statement: Statement =
                serde_json::from_value(statement).map_err(|_| Failure::Encoding)?;
            if statement.goals.is_empty() {
                return Err(Rejection::BranchCount(i));
            }
            if statement.profile.as_str() != required.profile {
                return Err(Failure::Projection.into());
            }
            charge(&mut nodes, statement.goals.len())?;
            jobs.push(Job {
                selection,
                pin,
                statement,
                replay,
            });
        }
        Ok(Review {
            file_pin: self.pin.as_str(),
            jobs,
        })
    }
}

impl<'a> Review<'a> {
    /// Submission.target_sha256 is the independently bound statement digest.
    /// Check every function and every (component ID, arm) before the first
    /// arithmetic witness. No producer receipt or verdict is accepted as input.
    pub fn replay(&self, submitted: &[Submission<'_>]) -> Result<Receipt<'a>, Rejection> {
        self.replay_inner(submitted, None)
    }

    /// The same replay with an optional source address for missing evidence
    /// rows. The gap describes selectors in the failing packet only. It says
    /// nothing about the remaining functions, domain witnesses or proofs.
    pub fn replay_detailed(
        &self,
        submitted: &[Submission<'_>],
    ) -> Result<Receipt<'a>, ReplayDiagnostic<'_>> {
        let mut first_missing = None;
        self.replay_inner(submitted, Some(&mut first_missing))
            .map_err(|rejection| ReplayDiagnostic {
                rejection,
                first_missing,
            })
    }

    fn replay_inner<'r>(
        &'r self,
        submitted: &[Submission<'_>],
        first_missing: Maybe<&mut Maybe<MissingRecord<'r>>>,
    ) -> Result<Receipt<'a>, Rejection> {
        if submitted.is_empty() || submitted.len() != self.jobs.len() {
            return Err(Failure::Count.into());
        }
        let mut left = TOTAL;
        let mut streams = List::new();
        for (i, (job, item)) in self.jobs.iter().zip(submitted).enumerate() {
            if item.target_sha256 != job.pin.as_str() {
                return Err(Failure::Target(i).into());
            }
            let bytes = item.evidence.ok_or(Rejection::Missing(i))?;
            charge(&mut left, bytes.len())?;
            if bytes.len() > MAX_BYTES {
                return Err(Failure::Limit.into());
            }
            streams.push(bytes);
        }
        for (i, (job, &bytes)) in self.jobs.iter().zip(streams.iter()).enumerate() {
            let Object(header): Object<Header> = crate::decode_bounded_json(bytes, MAX_BYTES, 16)
                .map_err(|_| Rejection::Malformed(i))?;
            if header.statement_sha256.as_ref() != job.pin.as_str() {
                return Err(Failure::Target(i).into());
            }
            if header.records.is_empty() || header.records.len() != job.statement.goals.len() {
                if let Some(detail) = first_missing {
                    *detail = job.first_missing(i, &header.records);
                }
                return Err(Rejection::BranchCount(i));
            }
            for (ordinal, (Object(got), want)) in header
                .records
                .iter()
                .zip(job.statement.goals.iter())
                .enumerate()
            {
                if got != &want.address {
                    return Err(Rejection::Selector {
                        function: i,
                        ordinal,
                    });
                }
            }
        }
        let mut functions = List::new();
        let mut outcome = Outcome::Proved;
        let mut output = TOTAL;
        for (i, (job, bytes)) in self.jobs.iter().zip(streams).enumerate() {
            let receipt = (job.replay)(job.selection, bytes).map_err(|e| match e {
                ReplayError::Packet(cause) => Rejection::Replay(i, cause),
                ReplayError::Record(ordinal, cause) => Rejection::Record {
                    function: i,
                    ordinal,
                    cause,
                },
            })?;
            if job
                .checked_outcome(&receipt, bytes)
                .ok_or(Rejection::Receipt(i))?
                == Outcome::Refuted
            {
                outcome = Outcome::Refuted;
            }
            let plan = job.selection.plan();
            let function = Function {
                declaration: &plan.context.owner.declaration,
                plan_sha256: job.statement.plan_sha256.clone(),
                domain_id: plan.input_domain.id.as_str(),
                receipt,
            };
            // Charge the complete function wrapper and the comma before it.
            if i != 0 {
                charge(&mut output, 1)?;
            }
            digest(&function, &mut output, false)?;
            functions.push(function);
        }
        let first = self.jobs.first().ok_or(Failure::Count)?;
        let mut result = Receipt {
            profile: PROFILE,
            arithmetic: ARITHMETIC.domain,
            machine_arithmetic: "not_checked",
            source_sha256: &first.selection.plan().context.owner.sha256,
            file_plan_sha256: self.file_pin,
            functions: List::new(),
            outcome,
        };
        // Includes array delimiters and final LF, with the elements already charged.
        digest(&result, &mut output, true)?;
        result.functions = functions;
        Ok(result)
    }
}
