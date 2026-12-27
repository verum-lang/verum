mod module_cli;

use std::{
    io::{Read, Write},
    path::Path,
    process::ExitCode,
};
use verum_proof::{admission::MAX_BYTES, process::install_worker_limits_with_policy};
use verum_source_proof::{SourceReport, WORKER_LIMITS, replay, replay_with_requires, supervised};

fn bounded(reader: impl Read) -> std::io::Result<verum_common::List<u8>> {
    let mut bytes = verum_common::List::new();
    std::io::copy(&mut reader.take(MAX_BYTES as u64 + 1), &mut bytes)?;
    Ok(bytes)
}

fn input() -> std::io::Result<verum_common::List<u8>> {
    bounded(std::io::stdin())
}

fn main() -> std::io::Result<ExitCode> {
    let args: verum_common::List<_> = std::env::args_os().skip(1).take(4).collect();
    match args.as_slice() {
        [mode] if mode == "--modules-review" => module_cli::run(None),
        [mode, pin] if mode == "--modules-replay" => module_cli::run(Some(Path::new(pin))),
        _ => source(args.iter().map(|s| s.to_str().unwrap_or(""))).map(|()| ExitCode::SUCCESS),
    }
}

fn source<'a>(mut args: impl Iterator<Item = &'a str>) -> std::io::Result<()> {
    let mode = match (args.next(), args.next(), args.next()) {
        (Some("--worker"), None, None) => replay,
        (Some("--check-requires"), None, None) => replay_with_requires,
        (Some("--supervised"), None, None) => return supervised::run(&input()?, false),
        (Some("--supervised"), Some("--check-requires"), None) => {
            return supervised::run(&input()?, true);
        }
        (Some(verum_source_proof::modules::WORKER), None, None) => {
            return verum_source_proof::modules::worker(input);
        }
        (Some(supervised::WORKER), None, None) => return supervised::worker(false, false, input),
        (Some(supervised::REQUIRES_WORKER), None, None) => {
            return supervised::worker(true, false, input);
        }
        (Some(supervised::CLOSED_WORKER), None, None) => {
            return supervised::worker(false, true, input);
        }
        (
            Some(verum_proof::process::WORKER_ARG),
            Some(verum_proof::process::POLICY_ARG),
            Some(policy),
        ) if args.next().is_none()
            && serde_json::from_str::<verum_proof::limits::ReplayLimits>(policy).ok()
                == Some(Default::default()) =>
        {
            return verum_proof::process::worker();
        }
        _ => {
            eprintln!(
                "usage: verum-source-replay (--worker | --check-requires | --supervised [--check-requires]) < source-request.json\n       verum-source-replay (--modules-review | --modules-replay PIN.json) < module-request.json"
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
