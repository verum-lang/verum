//! Read the exact module on stdin. Only the receiver supplies WHOLE, A and
//! the ordered NAME PROFILE S triples. PROFILE is the exact statement profile.
//!
//! affine-module --approve WHOLE NAME PROFILE S [NAME PROFILE S ...]
//! affine-module --replay WHOLE A NAME PROFILE S FILE [NAME PROFILE S FILE ...]
//! affine-module --replay-detailed WHOLE A NAME PROFILE S FILE [NAME PROFILE S FILE ...]
//!
//! WHOLE pins int_plan --whole-file. S pins the exact statement line,
//! obtained via --statement-all, --statement-if or --statement-paths.
//! A pins the --approve output. Hash each entire compact JSON line with LF.
//! Exit 0 for targets only or proved, 1 for complete refutations, 2 for gaps.
//! Function and record are zero-based. The record is the ordered statement
//! position for a selector mismatch or a failed row check. Packet errors
//! (including domain_inputs) and cross-row checks leave it null.
//! --replay-detailed adds first_missing only on unknown/coverage when the
//! packet's selectors form a strict ordered subsequence of the approved goals.
//! Its address refers to the expected row. The packet digest covers the exact
//! bytes read. This preflight diagnostic attests no arithmetic or later rows.
//! Run under external process limits. This does not attest machine arithmetic.
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    env,
    fs::{self, File},
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_common::{List, Maybe, Text};
use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES},
    difference_branch as branch, difference_branch_load as wire,
};
use verum_source_proof::{
    guard_intent::plan::{
        Plan,
        coverage::{
            Approved, Failure, Submission,
            entailment::{Outcome, PROFILE, Receipt, Rejection, Required},
        },
        difference::{
            affine::entailment::{self as direct, Refusal, branches},
            symbolic::Selector,
        },
    },
    sha256,
};

#[path = "symbolic_int/diagnostics.rs"]
#[allow(dead_code)]
mod diagnostics;

const TOTAL: usize = 16 * MAX_BYTES;
type Result<T> = std::result::Result<T, Value>;

fn at(code: &'static str, function: Maybe<usize>) -> Value {
    let diagnostic = if code == "unsupported" || code.starts_with("unsupported_") {
        diagnostics::unsupported(code)
    } else {
        diagnostics::invalid(code)
    };
    let mut error = diagnostic.response();
    error["address"]["function"] = json!(function);
    error["address"]["record"] = Value::Null;
    error
}

fn at_record(code: &'static str, function: usize, ordinal: usize) -> Value {
    let mut error = at(code, Some(function));
    error["address"]["record"] = json!(ordinal);
    error
}

fn reject(error: Rejection) -> Value {
    match error {
        Rejection::Coverage(cause) => at(
            match cause {
                Failure::FilePin => "file_plan_mismatch",
                Failure::DeclarationOrder => "declaration_order",
                Failure::Source => "source",
                Failure::Unsupported => "unsupported_projection",
                Failure::Count => "count",
                Failure::Limit => "resource_exhausted",
                Failure::Encoding => "encoding",
                Failure::ArithmeticRange => "arithmetic_range",
                Failure::Projection => "projection",
                Failure::WorkerPin => "worker_pin",
                Failure::WorkerReceipt => "worker_receipt",
                Failure::Packet => "packet",
                Failure::Target(i) => return at("statement_mismatch", Some(i)),
            },
            None,
        ),
        Rejection::Projection(i, Refusal(code)) | Rejection::Replay(i, Refusal(code)) => {
            at(code, Some(i))
        }
        Rejection::Missing(i) => at("missing_evidence", Some(i)),
        Rejection::Malformed(i) => at("malformed", Some(i)),
        Rejection::BranchCount(i) => at("coverage", Some(i)),
        Rejection::Receipt(i) => at("receipt_mismatch", Some(i)),
        Rejection::Selector { function, ordinal } => {
            at_record("selector_mismatch", function, ordinal)
        }
        Rejection::Record {
            function,
            ordinal,
            cause: Refusal(code),
        } => at_record(code, function, ordinal),
    }
}

fn bounded(reader: impl Read, cap: usize, index: Maybe<usize>) -> Result<List<u8>> {
    let mut bytes = List::new();
    io::copy(&mut reader.take(cap as u64 + 1), &mut bytes).map_err(|_| at("io", index))?;
    if bytes.len() > cap {
        return Err(at("byte_limit", index));
    }
    Ok(bytes)
}

fn line(value: &impl Serialize, cap: usize) -> Result<List<u8>> {
    let mut out = List::new();
    serde_json::to_writer(&mut out, value).map_err(|_| at("encoding", None))?;
    if out.len() >= cap {
        return Err(at("report_limit", None));
    }
    out.push(b'\n');
    Ok(out)
}

#[derive(Serialize)]
struct Target<'a> {
    declaration: &'a str,
    profile: &'a str,
    statement_sha256: &'a str,
}

#[derive(Serialize)]
struct Approval<'a> {
    profile: &'static str,
    stage: &'static str,
    source_sha256: Text,
    file_plan_sha256: &'a str,
    targets: List<Target<'a>>,
}

#[derive(Serialize)]
struct Report<'a, 'p> {
    approval_sha256: &'a str,
    #[serde(flatten)]
    receipt: Receipt<'p>,
}

fn run<R: Read>(
    args: &[&str],
    source: &str,
    mut size: impl FnMut(&str) -> io::Result<u64>,
    mut open: impl FnMut(&str) -> io::Result<R>,
) -> Result<(u8, List<u8>)> {
    let (whole, pin, width, tail) = match args {
        ["--approve", w, tail @ ..] => (*w, None, 3, tail),
        ["--replay" | "--replay-detailed", w, a, tail @ ..] => (*w, Some(*a), 4, tail),
        _ => return Err(at("invalid_arguments", None)),
    };
    if tail.is_empty() || tail.len() % width != 0 || tail.len() / width > MAX_NODES {
        return Err(at("invalid_arguments", None));
    }
    let owner = Approved::whole(source, whole).map_err(|e| reject(e.into()))?;
    let mut required = List::new();
    let mut targets = List::new();
    for (i, group) in tail.chunks_exact(width).enumerate() {
        let (declaration, profile, statement_sha256) = (group[0], group[1], group[2]);
        if !matches!(
            profile,
            direct::PROFILE | branches::PROFILE | branches::PATH_PROFILE
        ) {
            return Err(at("unsupported_profile", Some(i)));
        }
        targets.push(Target {
            declaration,
            profile,
            statement_sha256,
        });
        required.push(Required {
            declaration,
            profile,
            statement_sha256,
        });
    }
    let review = owner
        .prepare_entailment(required.as_slice())
        .map_err(reject)?;
    let approval = Approval {
        profile: PROFILE,
        stage: "targets_only",
        source_sha256: sha256(source.as_bytes()).into(),
        file_plan_sha256: whole,
        targets,
    };
    let proposal = line(&approval, MAX_BYTES)?;
    let Some(pin) = pin else {
        return Ok((0, proposal));
    };
    if pin != sha256(proposal.as_slice()) {
        return Err(at("approval_mismatch", None));
    }

    // Reject an oversized tail before reading the first byte of a packet.
    // A length report is only an early bound. Cap each subsequent read too.
    let mut left = TOTAL;
    let mut files = List::new();
    for (i, group) in tail.chunks_exact(width).enumerate() {
        let path = group[3];
        if path.is_empty() || path == "-" {
            return Err(at("missing_evidence", Some(i)));
        }
        let n = size(path).map_err(|_| at("io", Some(i)))?;
        if n == 0 {
            return Err(at("empty_evidence", Some(i)));
        }
        if n > left.min(MAX_BYTES) as u64 {
            return Err(at("byte_limit", Some(i)));
        }
        left -= n as usize;
        files.push((path, n as usize));
    }
    let mut packets = List::new();
    for (i, (path, n)) in files.into_iter().enumerate() {
        let file = open(path).map_err(|_| at("io", Some(i)))?;
        let bytes = bounded(file, n, Some(i))?;
        if bytes.len() != n {
            return Err(at("truncated", Some(i)));
        }
        packets.push(bytes);
    }
    let submitted: List<_> = required
        .iter()
        .zip(packets.iter())
        .map(|(target, bytes)| Submission {
            target_sha256: target.statement_sha256,
            evidence: Some(bytes.as_slice()),
        })
        .collect();
    let receipt = if args[0] == "--replay-detailed" {
        review
            .replay_detailed(submitted.as_slice())
            .map_err(|err| {
                let mut error = reject(err.rejection);
                if let Some(gap) = err.first_missing {
                    // Only the kernel selects the missing row and its owning packet.
                    // Never derive coordinates from the submitted records.
                    error["first_missing"] = json!({
                        "profile": "verum-int-affine-missing-record/1",
                        "source_sha256": approval.source_sha256,
                        "file_plan_sha256": approval.file_plan_sha256,
                        "approval_sha256": pin,
                        "target": approval.targets[gap.function],
                        "evidence_sha256": sha256(packets[gap.function].as_slice()),
                        "address": gap,
                    });
                }
                error
            })?
    } else {
        review.replay(submitted.as_slice()).map_err(reject)?
    };
    let code = match receipt.outcome {
        Outcome::Proved => 0,
        Outcome::Refuted => 1,
    };
    Ok((
        code,
        line(
            &Report {
                approval_sha256: pin,
                receipt,
            },
            TOTAL,
        )?,
    ))
}

fn command() -> Result<ExitCode> {
    let mut args = List::<Text>::new();
    let mut left = MAX_BYTES;
    for arg in env::args_os().skip(1) {
        let arg = arg.to_str().ok_or_else(|| at("non_utf8_argument", None))?;
        left = left
            .checked_sub(arg.len() + 1)
            .ok_or_else(|| at("byte_limit", None))?;
        if args.len() >= 4 * MAX_NODES + 3 {
            return Err(at("invalid_arguments", None));
        }
        args.push(arg.into());
    }
    let args: List<_> = args.iter().map(Text::as_str).collect();
    let source = bounded(io::stdin().lock(), MAX_BYTES, None)?;
    let source = std::str::from_utf8(source.as_slice()).map_err(|_| at("non_utf8_source", None))?;
    let (code, bytes) = run(
        args.as_slice(),
        source,
        |path| {
            let meta = fs::metadata(path)?;
            if !meta.is_file() {
                return Err(io::ErrorKind::InvalidInput.into());
            }
            Ok(meta.len())
        },
        |path| {
            let file = File::open(path)?;
            if !file.metadata()?.is_file() {
                return Err(io::ErrorKind::InvalidInput.into());
            }
            Ok(file)
        },
    )?;
    let mut out = io::stdout().lock();
    out.write_all(bytes.as_slice())
        .and_then(|_| out.flush())
        .map_err(|_| at("io", None))?;
    Ok(ExitCode::from(code))
}

fn main() -> ExitCode {
    command().unwrap_or_else(|error| {
        eprintln!("{error}");
        ExitCode::from(2)
    })
}

#[cfg(test)]
#[path = "../tests/affine_module/cases.rs"]
mod tests;
