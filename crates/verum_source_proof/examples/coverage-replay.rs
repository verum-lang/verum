//! Receiver of whole-file symbolic Int and individually bound symbolic guard proofs.
//!
//! coverage-replay --targets WHOLE_SHA256 NAME=CLIENT ... < source > approved.json
//! coverage-replay --replay approved.json APPROVED_SHA256 [--worker VERUM_PROOF WORKER_SHA256] STREAM ... < source
//!
//! coverage-replay --replay-exact approved.json APPROVED_SHA256 --worker VERUM_PROOF WORKER_SHA256 STREAM ... < source
//!
//! coverage-replay --counterexample TARGETS T WHOLE_SHA256 STREAM ORDINAL ARM GOAL G WITNESS < source
//!
//! T is the separately approved digest of the --targets inventory. G pins
//! the reviewed violation-replay --goal record. The receiver supplies the
//! zero-based stream and local ordinal plus Then or Else. Exit 1 confirms
//! that counterexample alone. All other components remain Unchecked. A
//! missing witness (- or empty) gives missing_witness with exit 2.
//!
//! Prefix a replay or counterexample command with --check-receipt RECORD
//! to check saved stdout against a fresh run on independently supplied inputs.
//! Comparison covers every byte including the final LF, all worker limits
//! and Unchecked entries. Equality returns the fresh stdout and exit code,
//! including 1 for a confirmed violation and 2 for a gap. Any difference
//! returns receipt_mismatch (exit 2). A target inventory is never a receipt.
//!
//! WHOLE_SHA256 pins int_plan --whole-file. CLIENT is symbolic-int, affine-int,
//! affine-split (whole domain), or guard-replay. Review and pin approved.json
//! before receiving any proofs. Supply original JSONL evidence in target order,
//! one stream per Int declaration or per Bool component. A single - marks a
//! missing stream. Only the receiver chooses the immutable worker and its pin.
//!
//! Exit zero for target generation, or for a full positive review *within the
//! stated projections*. Exit one for fully replayed Int counterexamples or
//! empty domains. Exit two for gaps, rejected evidence or invalid approvals.
//! Ordinary replay accepts the supervisor's checked effective ceilings.
//! --replay-exact additionally requires exact OS limits for each accepted
//! guard. This does not govern in-process Int checks, the supervisor, or
//! wall time (a supervisor deadline). Neither mode certifies the source.
//! Apply external process limits to untrusted source or evidence.
use serde::{Deserialize, Serialize};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    path::Path,
    process::ExitCode,
};
use verum_common::{List, Text};
use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES, ReplayOutcome},
    limits::{ReplayLimits, WorkerReceipt},
};
use verum_source_proof::guard_intent::plan::{
    coverage::violation,
    difference::{
        affine::conditional::violation::{Refusal, wire as packet},
        symbolic::Arm,
    },
};
use verum_source_proof::{
    decode_bounded_json,
    guard_intent::plan::coverage::{
        Approved, Audit, Client, Failure, Review, Status, Submission, Target, Worker,
    },
    sha256,
};

const SCHEMA: &str = "verum-projection-review/1";
type Result<T> = std::result::Result<T, &'static str>;

fn refusal(error: Failure) -> &'static str {
    match error {
        Failure::FilePin => "file_plan_mismatch",
        Failure::DeclarationOrder => "declaration_order",
        Failure::Source => "source",
        Failure::Unsupported => "unsupported_projection",
        Failure::Projection => "projection",
        Failure::Encoding => "encoding",
        Failure::Count => "count",
        Failure::Target(_) => "target_mismatch",
        Failure::Limit => "byte_limit",
        Failure::Packet => "packet",
        Failure::WorkerPin => "worker_pin",
        Failure::WorkerReceipt => "worker_receipt",
        Failure::ArithmeticRange => "arithmetic_range",
    }
}

fn read(r: impl Read) -> Result<List<u8>> {
    let mut data = List::new();
    io::copy(&mut r.take(MAX_BYTES as u64 + 1), &mut data).map_err(|_| "io")?;
    if data.len() > MAX_BYTES {
        return Err("byte_limit");
    }
    Ok(data)
}
fn disk(name: &str) -> Result<List<u8>> {
    let file = File::open(name).map_err(|_| "io")?;
    if !file.metadata().map_err(|_| "io")?.is_file() {
        return Err("not_file");
    }
    read(file)
}

#[derive(Default)]
struct Output(List<u8>);
impl Write for Output {
    fn write(&mut self, b: &[u8]) -> io::Result<usize> {
        if b.len() >= MAX_BYTES - self.0.len() {
            return Err(io::ErrorKind::WriteZero.into());
        }
        self.0.extend_from_slice(b);
        Ok(b.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
fn line(value: &impl Serialize) -> Result<List<u8>> {
    let mut out = Output::default();
    serde_json::to_writer(&mut out, value)
        .map_err(|e| if e.is_io() { "byte_limit" } else { "encoding" })?;
    out.0.push(b'\n');
    Ok(out.0)
}

// Only extract constructor arguments after checking the external digest.
// All fields, including every target, are independently regenerated below.
#[derive(Deserialize)]
struct Hints {
    file_plan_sha256: Text,
    functions: List<Text>,
}
#[derive(Serialize)]
struct Inventory<'a> {
    schema: &'static str,
    stage: &'static str,
    source_sha256: Text,
    file_plan_sha256: &'a str,
    functions: &'a [&'a str],
    targets: List<&'a Target<'a>>,
}
fn prepare<'a>(owner: &'a Approved, functions: &[&str]) -> Result<Review<'a>> {
    if functions.is_empty() || functions.len() > MAX_NODES {
        return Err("count");
    }
    let mut spec = List::new();
    for f in functions {
        let (name, client) = f.split_once('=').ok_or("invalid_selection")?;
        let client = match client {
            "symbolic-int" => Client::Symbolic,
            "affine-int" => Client::Affine,
            "affine-split" => Client::ConditionalAll,
            "guard-replay" => Client::Guard,
            _ => return Err("invalid_client"),
        };
        spec.push((name, client));
    }
    owner.prepare(spec.as_slice()).map_err(refusal)
}
fn targets(source: &str, pin: &str, functions: &[&str], review: &Review<'_>) -> Result<List<u8>> {
    line(&Inventory {
        schema: SCHEMA,
        stage: "targets_only",
        source_sha256: sha256(source.as_bytes()).into(),
        file_plan_sha256: pin,
        functions,
        targets: review.targets().collect(),
    })
}

#[derive(Serialize)]
struct ResultPacket<'a> {
    schema: &'static str,
    targets_sha256: &'a str,
    outcome: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    required_worker_policy: Option<&'static str>,
    audit: &'a Audit<'a>,
}

const EXACT_UNAVAILABLE: &str = "exact_os_limits_unavailable";

fn exact_preflight(worker: Option<Worker<'_>>) -> Result<()> {
    // No receipt is inferred here. The normal path still pins the worker
    // before and after each replay and validates the process response.
    let worker = worker.ok_or("worker_required")?;
    if !worker.path.is_file() {
        return Err("worker_unavailable");
    }
    let requested = ReplayLimits::default();
    let actual =
        verum_proof::process::effective_limits(requested.process).map_err(|_| EXACT_UNAVAILABLE)?;
    let predicted = WorkerReceipt {
        requested,
        installed: Some(actual),
    };
    if !predicted.has_exact_os_limits(requested) {
        return Err(EXACT_UNAVAILABLE);
    }
    Ok(())
}

fn report(pin: &str, audit: &Audit<'_>, exact: bool) -> Result<(u8, List<u8>)> {
    // Never infer a receipt from preflight. Failed workers retain the
    // original diagnostic. Check every accepted guard, including the last.
    let mut gap = false;
    for record in &audit.records {
        match &record.status {
            Status::NoViolationInDomain | Status::Counterexample { .. } | Status::EmptyDomain => {}
            Status::Native { report, .. } => {
                if report.outcome != ReplayOutcome::Accepted {
                    gap = true;
                } else if exact
                    && !report
                        .worker
                        .is_some_and(|w| w.has_exact_os_limits(ReplayLimits::default()))
                {
                    return Err(EXACT_UNAVAILABLE);
                }
            }
            Status::Missing | Status::NoWorker | Status::Refused(_) => gap = true,
        }
    }
    let (rc, outcome) = if gap {
        (2, "unknown")
    } else if audit.int_refuted_streams != 0 || audit.int_excluded != 0 {
        (1, "not_clear")
    } else if audit.expected_components != 0
        && audit.int_clear + audit.guard_accepted == audit.expected_components
    {
        (0, "projections_checked")
    } else {
        (2, "unknown")
    };
    Ok((
        rc,
        line(&ResultPacket {
            schema: SCHEMA,
            targets_sha256: pin,
            outcome,
            required_worker_policy: exact.then_some("exact_os_limits"),
            audit,
        })?,
    ))
}

fn violation_error(error: violation::Failure) -> &'static str {
    use violation::Failure::*;
    match error {
        MissingStream => "missing_stream",
        WrongClient => "wrong_client",
        AddressMismatch => "address_mismatch",
        Limit => "resource_exhausted",
        Projection(e) | Wire(packet::Failure::Check(e)) => match e {
            Refusal::WrongQuery => "wrong_query",
            Refusal::PointScope => "point_scope",
            Refusal::TargetMismatch => "target_mismatch",
            Refusal::Arity => "arity",
            Refusal::InvalidBool(_) => "invalid_bool",
            Refusal::WrongArm(_) => "wrong_arm",
            Refusal::WrongResult => "wrong_result",
            Refusal::OutsideDomain(_) => "outside_domain",
            Refusal::NotViolated => "not_violated",
            Refusal::Unsupported => "unsupported_projection",
            Refusal::ArithmeticRange => "arithmetic_range",
            Refusal::ResourceExhausted => "resource_exhausted",
        },
        Wire(packet::Failure::PlanMismatch) => "plan_mismatch",
        Wire(packet::Failure::GoalSha256) => "goal_sha256",
        Wire(packet::Failure::GoalMismatch) => "goal_mismatch",
        Wire(packet::Failure::TargetMismatch) => "target_mismatch",
        Wire(packet::Failure::Limit) => "byte_limit",
        Wire(packet::Failure::ResourceExhausted) => "resource_exhausted",
        Wire(packet::Failure::Malformed) => "malformed_witness",
        Wire(packet::Failure::Noncanonical) => "noncanonical_witness",
        Wire(packet::Failure::InvalidResult) => "invalid_result",
        Wire(packet::Failure::Truncated) => "truncated_packet",
        Wire(packet::Failure::Encoding) => "encoding",
    }
}

#[derive(Serialize)]
struct Refutation<'a, 'p> {
    schema: &'static str,
    targets_sha256: &'a str,
    outcome: &'static str,
    terminal: violation::Terminal<'a, 'p>,
}

fn counterexample(
    review: &Review<'_>,
    pin: &str,
    whole: &str,
    args: &[&str],
    mut load: impl FnMut(&str) -> Result<List<u8>>,
) -> Result<(u8, List<u8>)> {
    let [file_pin, stream, ordinal, arm, goal, goal_pin, witness] = args else {
        return Err("arguments");
    };
    if *file_pin != whole {
        return Err("file_plan_mismatch");
    }
    let index = |s: &str| {
        s.parse::<usize>()
            .ok()
            .filter(|n| n.to_string() == s)
            .ok_or("invalid_index")
    };
    let arm = match *arm {
        "Then" => Arm::Then,
        "Else" => Arm::Else,
        _ => return Err("invalid_arm"),
    };
    // Never read an ordinal from a candidate. Rebuild the whole registry
    // and the selected goal before opening even a missing-response marker.
    let pending = review
        .violation(index(stream)?, index(ordinal)?, arm)
        .map_err(violation_error)?;
    let approved = load(goal)?;
    let bound = pending
        .bind(approved.as_slice(), goal_pin)
        .map_err(violation_error)?;
    if *witness == "-" {
        return Err("missing_witness");
    }
    let raw = load(witness)?;
    if raw.is_empty() {
        return Err("missing_witness");
    }
    let terminal = bound.replay(raw.as_slice()).map_err(violation_error)?;
    Ok((
        1,
        line(&Refutation {
            schema: SCHEMA,
            targets_sha256: pin,
            outcome: "confirmed_counterexample",
            terminal,
        })?,
    ))
}

fn run(
    source: &str,
    args: &[&str],
    mut load: impl FnMut(&str) -> Result<List<u8>>,
) -> Result<(u8, List<u8>)> {
    match args {
        ["--check-receipt", _, "--targets", ..] => Err("arguments"),
        ["--check-receipt", path, operation @ ..] => {
            // Only the caller selects approvals, evidence, worker and policy.
            // Read the saved record last. No field can select a shorter run.
            let (rc, bytes) = execute(source, operation, &mut load)?;
            if load(path)? != bytes {
                return Err("receipt_mismatch");
            }
            Ok((rc, bytes))
        }
        _ => execute(source, args, &mut load),
    }
}

fn execute(
    source: &str,
    args: &[&str],
    mut load: impl FnMut(&str) -> Result<List<u8>>,
) -> Result<(u8, List<u8>)> {
    let (file, pin, tail) = match args {
        ["--targets", whole, functions @ ..] => {
            let owner = Approved::whole(source, whole).map_err(refusal)?;
            let review = prepare(&owner, functions)?;
            return Ok((0, targets(source, whole, functions, &review)?));
        }
        [
            "--replay" | "--replay-exact" | "--counterexample",
            file,
            pin,
            tail @ ..,
        ] => (*file, *pin, tail),
        _ => return Err("arguments"),
    };
    let approved = load(file)?;
    if sha256(approved.as_slice()) != pin {
        return Err("approval_sha256");
    }
    let hints: Hints =
        decode_bounded_json(approved.as_slice(), MAX_BYTES, 16).map_err(|_| "approval_json")?;
    let names: List<_> = hints.functions.iter().map(Text::as_str).collect();
    let whole = hints.file_plan_sha256.as_str();
    let owner = Approved::whole(source, whole).map_err(refusal)?;
    let review = prepare(&owner, names.as_slice())?;
    if targets(source, whole, names.as_slice(), &review)? != approved {
        return Err("approval_mismatch");
    }
    if args[0] == "--counterexample" {
        return counterexample(&review, pin, whole, tail, load);
    }
    let (worker, paths) = match tail {
        ["--worker", exe, pin, rest @ ..] => (
            Some(Worker {
                path: Path::new(*exe),
                sha256: pin,
            }),
            rest,
        ),
        _ => (None, tail),
    };
    if paths.len() != review.targets().len() {
        return Err("stream_count");
    }
    let exact = args[0] == "--replay-exact";
    if exact
        && review
            .targets()
            .zip(paths)
            .any(|(target, &path)| target.client == Client::Guard && path != "-")
    {
        exact_preflight(worker)?;
    }
    let mut inputs = List::new();
    let mut left = 16 * MAX_BYTES;
    for &path in paths {
        let input = if path == "-" {
            None
        } else {
            let packet = load(path)?;
            left = left.checked_sub(packet.len()).ok_or("byte_limit")?;
            Some(packet)
        };
        inputs.push(input);
    }
    // Position determines the independently approved root. The library
    // checks every packet against that root, including its embedded binding.
    let submitted: List<_> = review
        .targets()
        .zip(inputs.iter())
        .map(|(t, raw)| Submission {
            target_sha256: t.target_sha256.as_str(),
            evidence: raw.as_ref().map(List::as_slice),
        })
        .collect();
    let checked = review
        .replay(submitted.as_slice(), worker)
        .map_err(refusal)?;
    report(pin, &checked, exact)
}

fn command() -> Result<u8> {
    let mut args = List::<Text>::new();
    let mut left = MAX_BYTES;
    for arg in env::args_os().skip(1) {
        let s = arg.to_str().ok_or("arguments")?;
        if args.len() >= MAX_NODES + 8 {
            return Err("count");
        }
        left = left.checked_sub(s.len()).ok_or("byte_limit")?;
        args.push(s.into());
    }
    let args: List<_> = args.iter().map(Text::as_str).collect();
    let bytes = read(io::stdin().lock())?;
    let src = std::str::from_utf8(bytes.as_slice()).map_err(|_| "source_encoding")?;
    let (rc, data) = run(src, args.as_slice(), disk)?;
    let mut out = io::stdout().lock();
    out.write_all(data.as_slice())
        .and_then(|_| out.flush())
        .map_err(|_| "io")?;
    Ok(rc)
}
fn main() -> ExitCode {
    match command() {
        Ok(rc) => ExitCode::from(rc),
        Err(code) => {
            let outcome = match code {
                "unsupported_projection" => "unsupported",
                "missing_witness" => "missing_witness",
                _ => "unknown",
            };
            eprintln!(
                "{}",
                serde_json::json!({"schema":SCHEMA,"outcome":outcome,"code":code})
            );
            ExitCode::from(2)
        }
    }
}
#[cfg(test)]
#[path = "../tests/coverage_replay/cases.rs"]
mod tests;
