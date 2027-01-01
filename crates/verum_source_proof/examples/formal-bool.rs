//! Standalone receiver for one Boolean contract. This is a Cargo example,
//! not an extension of verum-source-replay's source profiles.
//!
//! prepare NAME S goal.json T                  < request.json > binding.json
//! emit NAME S goal.json T                     < request.json > proof.jsonl
//! replay NAME S goal.json T WORKER W proof.jsonl < request.json
//! prepare-false NAME S goal.json T ARGS         < request.json > point.json
//! emit-false NAME S goal.json T ARGS            < request.json > point.jsonl
//! replay-false NAME S goal.json T ARGS WORKER W point.jsonl < request.json
//!
//! The receiver fixes NAME, the UTF-8 source digest S, the independently
//! constructed Term and its file digest T, and an immutable worker with
//! digest W. ARGS is a JSON array of Bool inputs in parameter order.
//! Only replay modes start a native child. See formal_bool/README.ru.md.
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    path::Path,
    process::ExitCode,
};
use verum_common::{List, Text};
use verum_proof::{
    admission::{self, MAX_BYTES, ReplayOutcome},
    limits::{ReplayLimits, WorkerReceipt},
    proof_checker::Term,
};
use verum_source_proof::{
    SourceBinding, SourceRequest, decode_bounded_json, elaborator_identity,
    finite::formal_bool::{self, Approved, BindingError},
    scoped::Error,
    sha256,
};

type Result<T> = std::result::Result<T, &'static str>;

fn failure(error: BindingError) -> &'static str {
    match error {
        BindingError::Source => "source_mismatch",
        BindingError::Declaration => "declaration_mismatch",
        BindingError::Statement => "statement_mismatch",
        BindingError::Assignment => "assignment_arity",
        BindingError::Elaboration(Error::Unsupported(_)) => "unsupported",
        BindingError::Elaboration(Error::Scope(_)) => "scope",
        BindingError::Elaboration(Error::Rejected(_)) => "invalid_source",
        BindingError::Elaboration(Error::Inconclusive { code, .. }) => code,
    }
}

fn read(input: impl Read, limit: usize) -> Result<List<u8>> {
    let mut data = List::new();
    io::copy(&mut input.take(limit as u64 + 1), &mut data).map_err(|_| "io")?;
    if data.len() > limit {
        return Err("byte_limit");
    }
    Ok(data)
}

fn line(value: &impl Serialize) -> Result<List<u8>> {
    let mut bytes = List::new();
    serde_json::to_writer(&mut bytes, value).map_err(|_| "encoding")?;
    bytes.push(b'\n');
    if bytes.len() > MAX_BYTES {
        return Err("byte_limit");
    }
    Ok(bytes)
}

fn verify_worker(path: &Path, expected: &str) -> Result<()> {
    let mut input = File::open(path).map_err(|_| "worker_unavailable")?;
    if !input
        .metadata()
        .map_err(|_| "worker_unavailable")?
        .is_file()
    {
        return Err("worker_unavailable");
    }
    let mut digest = Sha256::new();
    let mut buffer = [0u8; 8192];
    loop {
        let count = input.read(&mut buffer).map_err(|_| "worker_unavailable")?;
        if count == 0 {
            break;
        }
        digest.update(&buffer[..count]);
    }
    if hex::encode(digest.finalize()) != expected {
        return Err("worker_mismatch");
    }
    Ok(())
}

#[derive(Serialize)]
struct PointBinding<'a> {
    arguments: &'a [bool],
    statement_sha256: Text,
}

#[derive(Serialize)]
struct Binding<'a> {
    profile: &'static str,
    source: &'a SourceBinding,
    statement_sha256: &'a str,
    elaborator: &'static str,
    native_profile: &'static str,
    checker: &'a str,
    limits: ReplayLimits,
    // Keep the universal packet schema unchanged.
    #[serde(skip_serializing_if = "Option::is_none")]
    false_at: Option<PointBinding<'a>>,
}

// This argument belongs to the verifier. No value defaults to false and the
// empty tuple must be explicit even when the function has no parameters.
fn assignment(mode: &str, tail: &[&str]) -> Result<Option<List<bool>>> {
    let rest = match mode {
        "prepare-false" | "emit-false" => 0,
        "replay-false" | "replay-false-exact" => 3,
        _ => return Ok(None),
    };
    if tail.len() <= rest {
        return Err("missing_assignment");
    }
    if tail.len() != rest + 1 {
        return Err("usage");
    }
    decode_bounded_json(tail[0].as_bytes(), 512, 1)
        .map(Some)
        .map_err(|_| "invalid_assignment")
}

// Derived struct decoders also accept positional JSON arrays. Require the
// named top-level envelopes without normalizing bytes or losing duplicate keys.
fn object(bytes: &[u8]) -> bool {
    bytes.trim_ascii_start().first() == Some(&b'{')
}

fn parse_request(bytes: &[u8]) -> Result<SourceRequest> {
    if !object(bytes) {
        return Err("invalid_request");
    }
    decode_bounded_json(bytes, MAX_BYTES, 1).map_err(|_| "invalid_request")
}

fn judgment_line<'a>(packet: &'a [u8], header: &[u8]) -> Result<&'a [u8]> {
    let raw = packet.strip_prefix(header).ok_or("binding_mismatch")?;
    let body = raw.strip_suffix(b"\n").ok_or("truncated")?;
    if !object(body) || body.contains(&b'\n') || body.contains(&b'\r') {
        return Err("expected_one_judgment");
    }
    // Keep the complete line for admission, the worker and the receipt.
    Ok(raw)
}

fn run(args: &[&str]) -> Result<(u8, List<u8>)> {
    let [mode, name, source_pin, goal, goal_pin, rest @ ..] = args else {
        return Err("usage");
    };
    let input = read(io::stdin().lock(), MAX_BYTES)?;
    let request = parse_request(input.as_slice())?;
    let goal_bytes = read(File::open(goal).map_err(|_| "goal_io")?, MAX_BYTES)?;
    if sha256(goal_bytes.as_slice()) != *goal_pin {
        return Err("goal_mismatch");
    }
    let expected: Term =
        decode_bounded_json(goal_bytes.as_slice(), MAX_BYTES, 128).map_err(|_| "invalid_goal")?;
    // Establish the receiver's exact root before reading any evidence.
    let approved = Approved::prepare(&request, source_pin, name, &expected).map_err(failure)?;
    let arguments = assignment(mode, rest)?;
    let point = arguments
        .as_ref()
        .map(|bits| approved.false_at(bits.as_slice()).map_err(failure))
        .transpose()?;
    let rest = if point.is_some() { &rest[1..] } else { rest };
    let false_at = if let Some(target) = &point {
        Some(PointBinding {
            arguments: target.arguments(),
            statement_sha256: sha256(line(target.statement())?.as_slice()).into(),
        })
    } else {
        None
    };
    let policy = ReplayLimits::default();
    let checker = admission::checker_identity();
    let binding = Binding {
        profile: formal_bool::PROFILE,
        source: approved.source(),
        statement_sha256: goal_pin,
        elaborator: elaborator_identity(),
        native_profile: admission::PROFILE,
        checker: &checker,
        limits: policy,
        false_at,
    };
    let mut header = line(&binding)?;
    match (*mode, rest) {
        ("prepare" | "prepare-false", []) => return Ok((0, header)),
        ("emit" | "emit-false", []) => {
            let (candidate, root) = match &point {
                Some(target) => (target.candidate(), target.statement()),
                None => (
                    formal_bool::check(&request)
                        .map_err(|e| failure(BindingError::Elaboration(e)))?
                        .candidate,
                    approved.statement(),
                ),
            };
            if &candidate.statement != root
                || candidate.statement != candidate.certificate.claimed_type
            {
                return Err("candidate_mismatch");
            }
            // No producer-side verdict crosses this boundary.
            header.extend_from_slice(line(&candidate)?.as_slice());
            return Ok((0, header));
        }
        ("replay" | "replay-exact" | "replay-false" | "replay-false-exact", [_, _, _]) => {}
        _ => return Err("usage"),
    }
    let [worker, worker_pin, proof] = rest else {
        return Err("usage");
    };
    let path = Path::new(worker)
        .canonicalize()
        .map_err(|_| "worker_unavailable")?;
    verify_worker(&path, worker_pin)?;
    let exact = matches!(*mode, "replay-exact" | "replay-false-exact");
    if exact {
        let installed = verum_proof::process::effective_limits(policy.process)
            .map_err(|_| "exact_os_limits_unavailable")?;
        let predicted = WorkerReceipt {
            requested: policy,
            installed: Some(installed),
        };
        if !predicted.has_exact_os_limits(policy) {
            return Err("exact_os_limits_unavailable");
        }
    }
    let packet = read(
        File::open(proof).map_err(|_| "proof_io")?,
        header.len() + MAX_BYTES,
    )?;
    let raw = judgment_line(packet.as_slice(), header.as_slice())?;
    let report = match &point {
        Some(target) => target.replay_supervised(&path, raw, policy),
        None => approved.replay_supervised(&path, raw, policy),
    };
    verify_worker(&path, worker_pin)?;
    if report.profile != admission::PROFILE
        || report.checker != checker
        || !report.is_consistent()
        || report.limits != policy.admission
        || report.worker.is_some_and(|w| w.requested != policy)
        || (report.accepted && !report.worker.is_some_and(|w| w.installed.is_some()))
    {
        return Err("worker_receipt");
    }
    let exact_installed = report.worker.is_some_and(|w| w.has_exact_os_limits(policy));
    if exact && report.accepted && !exact_installed {
        return Err("exact_os_limits_unavailable");
    }
    let code = match report.outcome {
        ReplayOutcome::Accepted => 0,
        ReplayOutcome::Rejected => 1,
        ReplayOutcome::Unsupported
        | ReplayOutcome::Inconclusive
        | ReplayOutcome::ResourceExhausted => 2,
    };
    let receipt = serde_json::json!({
        "mode": mode, "binding": binding, "worker_sha256": worker_pin,
        "binding_sha256": sha256(header.as_slice()), "packet_sha256": sha256(packet.as_slice()),
        "judgment_sha256": sha256(raw),
        "exact_os_limits": exact_installed, "native": report
    });
    Ok((code, line(&receipt)?))
}

fn command() -> Result<ExitCode> {
    let mut args = List::<Text>::new();
    for item in env::args_os().skip(1) {
        if args.len() >= 9 {
            return Err("usage");
        }
        args.push(item.to_str().ok_or("usage")?.into());
    }
    let args: List<_> = args.iter().map(Text::as_str).collect();
    let (code, output) = run(args.as_slice())?;
    let mut stdout = io::stdout().lock();
    stdout
        .write_all(output.as_slice())
        .and_then(|_| stdout.flush())
        .map_err(|_| "io")?;
    Ok(ExitCode::from(code))
}

fn main() -> ExitCode {
    command().unwrap_or_else(|code| {
        let outcome = if code == "unsupported" {
            "unsupported"
        } else {
            "unknown"
        };
        eprintln!("{}", serde_json::json!({"outcome":outcome,"code":code}));
        ExitCode::from(2)
    })
}

#[cfg(test)]
#[path = "../tests/formal_bool/receiver.rs"]
mod tests;
