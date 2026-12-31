//! Replay one finite witness against an externally approved All target.
//!
//! violation-replay --goal NAME PLAN_SHA256 ORDINAL Then|Else < source > goal.json
//! violation-replay --replay goal.json GOAL_SHA256 witness.json < source
//!
//! PLAN_SHA256 covers int_plan NAME including its LF. ORDINAL is zero-based
//! across (ensures slot, component), in source order. Only Inactive queries
//! of affine-split "all" qualify. Review the full goal and pin its bytes
//! separately before accepting a witness. Pin this client independently.
//!
//! Witness format (compact JSON and one LF):
//! {"goal_sha256":"...","inputs":[1,12,34],"result":"46"}
//! Inputs follow the typed parameter order, Bool as 0/1 and Int as signed
//! i64. Result uses a canonical decimal string for checked i128. Use a
//! lossless JSON implementation. Limit the host process for untrusted data.
//!
//! Exit zero emits either the requested goal or a verified counterexample.
//! Exit two gives an unknown or unsupported diagnostic on stderr. No proof
//! of validity, source execution or completeness of other goals is possible.
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_common::{List, Text};
use verum_proof::{
    admission::MAX_BYTES, difference_branch as branch, difference_branch_load as wire,
};
use verum_source_proof::{
    decode_bounded_json,
    guard_intent::plan::{
        Plan,
        difference::{
            ReplayError,
            affine::{
                Failure,
                conditional::{
                    Scope, Split,
                    violation::{Goal, PROFILE, Refusal, wire as evidence},
                },
            },
            symbolic::{Arm, Selector},
        },
        file::{FilePlan, Scope::Only},
    },
    sha256,
};

#[cfg(test)]
use evidence::{Packet, line};
#[path = "symbolic_int/diagnostics.rs"]
#[allow(dead_code)]
mod diagnostics;
use diagnostics::{invalid, projection, unsupported};
type Result<T> = std::result::Result<T, Value>;

fn fail(code: &'static str) -> Value {
    invalid(code).response()
}
fn planning(e: Failure) -> Value {
    match e {
        Failure::Source(e) => projection(e),
        Failure::Unsupported => unsupported("unsupported_projection"),
        Failure::NotDifference => unsupported("not_difference"),
        Failure::ArithmeticRange => invalid("arithmetic_range"),
        Failure::ResourceExhausted => invalid("resource_exhausted"),
        Failure::TraceMismatch => invalid("binding_mismatch"),
        Failure::Missing => invalid("missing_input"),
        Failure::Trailing => invalid("trailing_packet"),
        Failure::Packet(e) => diagnostics::replay(ReplayError::Packet(e)),
    }
    .response()
}
fn refusal(e: Refusal) -> Value {
    use Refusal::*;
    let mut d = match e {
        PointScope => invalid("point_scope"),
        WrongQuery => invalid("wrong_query"),
        TargetMismatch => invalid("target_mismatch"),
        Arity => invalid("arity"),
        InvalidBool(_) => invalid("invalid_bool"),
        OutsideDomain(_) => invalid("outside_domain"),
        WrongArm(_) => invalid("wrong_arm"),
        WrongResult => invalid("wrong_result"),
        NotViolated => invalid("not_violated"),
        Unsupported => unsupported("unsupported_projection"),
        ArithmeticRange => invalid("arithmetic_range"),
        ResourceExhausted => invalid("resource_exhausted"),
    }
    .response();
    match e {
        InvalidBool(i) => d["address"]["parameter"] = json!(i),
        OutsideDomain(i) => d["address"]["requires"] = json!(i),
        WrongArm(actual) => d["actual_arm"] = json!(actual),
        _ => {}
    }
    d
}

// Once bound, all error addresses come from the original immutable target.
fn at(mut d: Value, goal: Goal<'_>) -> Value {
    let a = &mut d["address"];
    a["ordinal"] = json!(goal.ordinal);
    a["slot"] = json!(goal.selector.slot);
    a["component"] = json!(goal.selector.component);
    a["arm"] = json!(goal.arm);
    a["id"] = json!(goal.selector.id);
    a["domain_id"] = json!(goal.domain_id);
    a["source_sha256"] = json!(goal.source.sha256);
    d
}

fn bounded(r: impl Read) -> Result<List<u8>> {
    let mut b = List::new();
    io::copy(&mut r.take(MAX_BYTES as u64 + 1), &mut b).map_err(|_| fail("io"))?;
    if b.len() > MAX_BYTES {
        return Err(fail("byte_limit"));
    }
    Ok(b)
}
fn packet_error(error: evidence::Failure) -> Value {
    use evidence::Failure::*;
    fail(match error {
        Limit => "byte_limit",
        Encoding => "encoding",
        PlanMismatch => "plan_mismatch",
        GoalSha256 => "goal_sha256",
        GoalMismatch => "goal_mismatch",
        Truncated => "truncated_packet",
        ResourceExhausted => "resource_exhausted",
        Malformed => "malformed_witness",
        TargetMismatch => "target_mismatch",
        Noncanonical => "noncanonical_witness",
        InvalidResult => "invalid_result",
        Check(e) => return refusal(e),
    })
}

// Only these constructor arguments are needed from an independently
// pinned approval. Compare the entire canonical record after rebuilding.
#[derive(Deserialize)]
struct Hints {
    int_plan_sha256: Text,
    goal: Address,
}
#[derive(Deserialize)]
struct Address {
    source: Owner,
    ordinal: usize,
    arm: Text,
}
#[derive(Deserialize)]
struct Owner {
    declaration: Text,
}

fn arm(s: &str) -> Result<Arm> {
    match s {
        "Then" => Ok(Arm::Then),
        "Else" => Ok(Arm::Else),
        _ => Err(fail("invalid_arm")),
    }
}

fn run(
    args: &[&str],
    src: &str,
    mut load: impl FnMut(&str) -> Result<List<u8>>,
) -> Result<List<u8>> {
    let hints: Hints;
    let (name, pin, ordinal, arm, replay) = match args {
        ["--goal", name, pin, index, branch] => {
            let n = index
                .parse::<usize>()
                .map_err(|_| fail("invalid_ordinal"))?;
            if n.to_string() != *index {
                return Err(fail("invalid_ordinal"));
            }
            (*name, *pin, n, arm(branch)?, None)
        }
        ["--replay", goal, hash, packet] => {
            let raw = load(goal)?;
            if raw.len() > MAX_BYTES {
                return Err(fail("byte_limit"));
            }
            if sha256(raw.as_slice()) != *hash {
                return Err(fail("goal_sha256"));
            }
            hints = decode_bounded_json(raw.as_slice(), MAX_BYTES, 16)
                .map_err(|_| fail("malformed_goal"))?;
            (
                hints.goal.source.declaration.as_str(),
                hints.int_plan_sha256.as_str(),
                hints.goal.ordinal,
                arm(hints.goal.arm.as_str())?,
                Some((raw, *hash, *packet)),
            )
        }
        _ => return Err(fail("invalid_arguments")),
    };
    let file = FilePlan::prepare(src, Only(&[name])).map_err(|e| projection(e).response())?;
    let s = file
        .selections()
        .next()
        .ok_or_else(|| fail("missing_declaration"))?;
    let all = Split::from_selection(s, Scope::All).map_err(planning)?;
    let selected = all.violation(ordinal, arm).map_err(|cause| {
        let mut e = refusal(cause);
        if let Some((key, _)) = all.obligations().nth(ordinal) {
            e["address"]["ordinal"] = json!(ordinal);
            e["address"]["slot"] = json!(key.slot);
            e["address"]["component"] = json!(key.component);
            e["address"]["arm"] = json!(arm);
        }
        e
    })?;
    let goal = selected.goal();
    let approved = selected.statement(pin).map_err(packet_error)?;
    let Some((raw, hash, packet)) = replay else {
        return Ok(approved.into_bytes());
    };
    let positioned = |error| at(packet_error(error), goal);
    let bound = approved.bind(raw.as_slice(), hash).map_err(positioned)?;
    let bytes = load(packet).map_err(|e| at(e, goal))?;
    let checked = bound.replay(bytes.as_slice()).map_err(positioned)?;
    evidence::line(&checked).map_err(positioned)
}

fn command() -> Result<()> {
    let mut args = List::<Text>::new();
    let mut left = MAX_BYTES;
    for arg in env::args_os().skip(1) {
        if args.len() >= 5 {
            return Err(fail("invalid_arguments"));
        }
        let s = arg.to_str().ok_or_else(|| fail("non_utf8_argument"))?;
        left = left
            .checked_sub(s.len())
            .ok_or_else(|| fail("byte_limit"))?;
        args.push(s.into());
    }
    let args: List<_> = args.iter().map(Text::as_str).collect();
    let bytes = bounded(io::stdin().lock())?;
    let src = std::str::from_utf8(bytes.as_slice()).map_err(|_| fail("non_utf8_source"))?;
    let result = run(args.as_slice(), src, |p| {
        bounded(File::open(p).map_err(|_| fail("io"))?)
    })?;
    let mut out = io::stdout().lock();
    out.write_all(result.as_slice())
        .and_then(|_| out.flush())
        .map_err(|_| fail("io"))
}
fn main() -> ExitCode {
    match command() {
        Ok(()) => ExitCode::SUCCESS,
        Err(mut detail) => {
            detail["profile"] = json!(PROFILE);
            eprintln!("{detail}");
            ExitCode::from(2)
        }
    }
}
#[cfg(test)]
#[path = "../tests/violation_replay/cases.rs"]
mod tests;
