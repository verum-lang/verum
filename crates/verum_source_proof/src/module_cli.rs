//! The request supplies sources only. A proposal has no admission status.
//! Replay requires a separate, host-approved goal and a trusted installation.
use serde::Serialize;
use std::{
    env,
    fs::{self, File},
    io::{self, Write},
    path::Path,
    process::ExitCode,
};
use verum_common::{List, Maybe, Text};
use verum_proof::{
    admission::{Diagnostic, MAX_BYTES, ReplayOutcome},
    process::effective_limits,
};
use verum_source_proof::{
    WORKER_LIMITS,
    modules::{self, ModuleFailure, ModuleGoal, ModuleReview},
    sha256,
};

#[derive(Serialize)]
struct Proposal {
    schema: &'static str,
    request_sha256: Maybe<Text>,
    status: &'static str,
    review: Maybe<ModuleReview>,
    failure: Maybe<ModuleFailure>,
}

#[derive(Serialize)]
struct CliError {
    schema: &'static str,
    outcome: ReplayOutcome,
    diagnostic: Diagnostic,
}

impl CliError {
    fn new(code: &str, message: &str) -> Self {
        Self {
            schema: "verum-module-cli-error/1",
            outcome: ReplayOutcome::Inconclusive,
            diagnostic: Diagnostic {
                stage: "process".into(),
                code: code.into(),
                message: message.into(),
            },
        }
    }
}

fn approved(path: &Path) -> Result<ModuleGoal, CliError> {
    let unavailable = || CliError::new("pin_unavailable", "Cannot read the approved goal file.");
    // Require a regular approval file. Reject pipes and devices before opening.
    if !fs::metadata(path).is_ok_and(|m| m.is_file()) {
        return Err(unavailable());
    }
    let file = File::open(path).map_err(|_| unavailable())?;
    if !file.metadata().is_ok_and(|m| m.is_file()) {
        return Err(unavailable());
    }
    let bytes = super::bounded(file).map_err(|_| unavailable())?;
    modules::decode_goal(&bytes).map_err(|failure| CliError {
        schema: "verum-module-cli-error/1",
        outcome: failure.outcome,
        diagnostic: failure.diagnostic,
    })
}

// Bound the whole public envelope, including the extra pins/native reports.
// Never stream a partial proposal or a partial acceptance to stdout.
struct Envelope {
    bytes: List<u8>,
    limit: usize,
}

impl Write for Envelope {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.len() > self.limit - self.bytes.len() {
            return Err(io::Error::other("output_limit"));
        }
        self.bytes.write(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn encode(value: &impl Serialize, ok: bool) -> Result<(List<u8>, ExitCode), CliError> {
    let policy = WORKER_LIMITS.process;
    let limit = effective_limits(policy).map_or(policy.output_bytes, |v| v.output_bytes);
    let mut output = Envelope {
        bytes: List::new(),
        limit: limit as usize,
    };
    serde_json::to_writer(&mut output, value).map_err(|e| {
        if e.is_io() {
            CliError {
                outcome: ReplayOutcome::ResourceExhausted,
                ..CliError::new(
                    "output_limit",
                    "The module report exceeds its output budget.",
                )
            }
        } else {
            CliError::new("invalid_report", "Cannot encode the module report.")
        }
    })?;
    Ok((
        output.bytes,
        if ok {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        },
    ))
}

fn execute(pin: Maybe<&Path>) -> Result<(List<u8>, ExitCode), CliError> {
    let source = env::current_exe()
        .map_err(|_| CliError::new("worker_unavailable", "Cannot locate the source worker."))?;
    let bytes = super::input()
        .map_err(|_| CliError::new("input_unavailable", "Cannot read the module request."))?;
    if let Some(path) = pin {
        let goal = approved(path)?;
        let native = source.with_file_name(format!("verum-proof{}", env::consts::EXE_SUFFIX));
        let receipt = modules::replay(&source, &native, &bytes, &goal);
        return encode(&receipt, receipt.accepted_for(&bytes, &goal));
    }
    let (status, review, failure) = match modules::review(&source, &bytes) {
        Ok(proposal) => ("candidate", Some(proposal), None),
        Err(error) => ("failed", None, Some(error)),
    };
    let proposal = Proposal {
        schema: "verum-module-review/1",
        request_sha256: (bytes.len() <= MAX_BYTES).then(|| sha256(&bytes).into()),
        status,
        review,
        failure,
    };
    encode(&proposal, proposal.review.is_some())
}

pub(super) fn run(pin: Maybe<&Path>) -> io::Result<ExitCode> {
    // Apply the inherited ceiling to errors as well. If even a diagnostic
    // will not fit, leave stdout empty and fail without a partial record.
    let Ok((bytes, status)) = execute(pin).or_else(|error| encode(&error, false)) else {
        return Ok(ExitCode::FAILURE);
    };
    let mut stdout = io::stdout().lock();
    stdout.write_all(&bytes)?;
    stdout.flush()?;
    Ok(status)
}
