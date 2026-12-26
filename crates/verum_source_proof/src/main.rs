mod supervised;

use std::io::{Read, Write};
use verum_proof::{admission::MAX_BYTES, process::install_worker_limits_with_policy};
use verum_source_proof::{SourceReport, WORKER_LIMITS, replay, replay_with_requires};

fn input() -> std::io::Result<verum_common::List<u8>> {
    let mut bytes = verum_common::List::new();
    std::io::copy(&mut std::io::stdin().take(MAX_BYTES as u64 + 1), &mut bytes)?;
    Ok(bytes)
}

fn main() -> std::io::Result<()> {
    let mut args = std::env::args().skip(1);
    let mode = match (args.next().as_deref(), args.next().as_deref(), args.next()) {
        (Some("--worker"), None, None) => replay,
        (Some("--check-requires"), None, None) => replay_with_requires,
        (Some("--supervised"), None, None) => return supervised::run(false),
        (Some("--supervised"), Some("--check-requires"), None) => return supervised::run(true),
        (Some(supervised::WORKER), None, None) => return supervised::worker(false),
        (Some(supervised::REQUIRES_WORKER), None, None) => return supervised::worker(true),
        _ => {
            eprintln!(
                "usage: verum-source-replay (--worker | --check-requires | --supervised [--check-requires]) < source-request.json"
            );
            std::process::exit(2);
        }
    };
    let mut report = if install_worker_limits_with_policy(WORKER_LIMITS.process).is_err() {
        SourceReport::failure(
            "unavailable",
            "process",
            "sandbox_unavailable",
            "The source worker could not install required process limits.",
        )
    } else {
        mode(input()?.as_slice())
    };
    let mut encoded = serde_json::to_vec(&report).map_err(std::io::Error::other)?;
    // Keep the primary rejection when an optional proof exceeds the envelope.
    if encoded.len() as u64 > WORKER_LIMITS.process.output_bytes
        && report.counterexample.take().is_some()
    {
        encoded = serde_json::to_vec(&report).map_err(std::io::Error::other)?;
    }
    if encoded.len() as u64 > WORKER_LIMITS.process.output_bytes
        && let Some(evidence) = report
            .implementation
            .as_mut()
            .and_then(|i| i.requires_evidence.as_mut())
    {
        *evidence = verum_source_proof::finite::reachability::Outcome::output_limit();
        encoded = serde_json::to_vec(&report).map_err(std::io::Error::other)?;
    }
    if encoded.len() as u64 > WORKER_LIMITS.process.output_bytes {
        let mut failure = SourceReport::failure(
            "inconclusive",
            "process",
            "output_limit",
            "The source report exceeds its output budget.",
        );
        failure.profile = report.profile;
        failure.source = report.source;
        encoded = serde_json::to_vec(&failure).map_err(std::io::Error::other)?;
    }
    std::io::stdout().lock().write_all(&encoded)
}
