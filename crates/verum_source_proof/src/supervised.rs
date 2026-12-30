//! Source replay with a trusted parent. A child can report installed ceilings,
//! but only the parent that watched it exit can issue a supervised receipt.
use crate::{
    SourceOutcome, SourceProfile, SourceReport, SourceRequest, WORKER_LIMITS, elaborator_identity,
    finite::reachability::Outcome, sha256,
};
use serde::{Deserialize, Serialize};
use std::io::{self, Write};
use verum_common::{List, Maybe, Text};
use verum_proof::{
    admission::{self, Diagnostic, ReplayOutcome},
    limits::{InstalledLimits, WorkerReceipt},
    process::{effective_limits, install_worker_limits_with_policy, run_worker_with_limits},
};

mod closed;
pub use closed::{ClosedGoal, ClosedReceipt, StatementGoal, replay_closed, replay_statement};

#[doc(hidden)]
pub const WORKER: &str = "--source-report-worker";
#[doc(hidden)]
pub const REQUIRES_WORKER: &str = "--source-requires-report-worker";
#[doc(hidden)]
pub const CLOSED_WORKER: &str = "--internal-closed-source-proof-worker";

// One bounded metadata line, then exactly one direct report. Keep the existing
// typed, depth-bounded decoder for the report, including deep finite terms.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Header {
    check_requires: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    closed: bool,
    request_sha256: Text,
    installed: InstalledLimits,
}

#[doc(hidden)]
pub fn worker(
    check_requires: bool,
    closed: bool,
    input: fn() -> io::Result<List<u8>>,
) -> io::Result<()> {
    let mut output = io::stdout().lock();
    let Ok(installed) = install_worker_limits_with_policy(WORKER_LIMITS.process) else {
        return output.write_all(b"sandbox_unavailable");
    };
    let bytes = input()?;
    let header = Header {
        check_requires,
        closed,
        request_sha256: sha256(&bytes).into(),
        installed,
    };
    let report = crate::replay_mode(&bytes, check_requires, closed);
    let mut frame = serde_json::to_vec(&header)?;
    frame.push(b'\n');
    let start = frame.len();
    serde_json::to_writer(&mut frame, &report)?;
    if frame.len() as u64 > installed.output_bytes {
        // Retain the installed ceilings if even the reduced frame fits.
        frame.truncate(start);
        frame.extend_from_slice(b"output_limit");
        if frame.len() as u64 > installed.output_bytes {
            return output.write_all(b"output_limit");
        }
    }
    output.write_all(&frame)
}

#[derive(Serialize)]
struct Receipt {
    #[serde(skip)]
    closed: bool,
    schema: &'static str,
    request_sha256: Maybe<Text>,
    check_requires: bool,
    elaborator: &'static str,
    checker: Text,
    worker: WorkerReceipt,
    outcome: ReplayOutcome,
    diagnostic: Maybe<Diagnostic>,
    report: Maybe<SourceReport>,
}

pub(crate) fn diagnostic(stage: &str, code: &str, message: &str) -> Diagnostic {
    Diagnostic {
        stage: stage.into(),
        code: code.into(),
        message: message.into(),
    }
}

pub(crate) fn protocol() -> Diagnostic {
    diagnostic(
        "process",
        "worker_protocol",
        "Missing or inconsistent source worker response.",
    )
}

pub(crate) fn output_limit() -> Diagnostic {
    diagnostic(
        "process",
        "output_limit",
        "The supervised source result exceeds its output budget.",
    )
}

// The generic process transport retains the diagnostic but not the native
// enum. Unknown interruptions, including unclassified signals, stay uncertain.
pub(crate) fn interrupted(d: &Diagnostic) -> ReplayOutcome {
    match (d.stage.as_str(), d.code.as_str()) {
        (
            "process",
            "byte_limit" | "input_file_limit" | "wall_limit" | "cpu_limit" | "output_limit"
            | "memory_limit",
        )
        | ("decode", "byte_limit")
        | ("parse", "parser_limit")
        | (
            "elaboration" | "precondition",
            "derivation_limit"
            | "normalization_limit"
            | "structural_limit"
            | "finite_case_limit"
            | "source_node_limit"
            | "output_limit",
        ) => ReplayOutcome::ResourceExhausted,
        _ => ReplayOutcome::Inconclusive,
    }
}

fn classify(
    report: &SourceReport,
    status: SourceOutcome,
) -> Result<(ReplayOutcome, Maybe<Diagnostic>), Diagnostic> {
    let evidence = report
        .implementation
        .as_ref()
        .and_then(|i| i.requires_evidence.as_ref());
    // All native judgments in this source profile are embedded checks.
    if report.native.as_ref().is_some_and(|n| n.worker.is_some())
        || report
            .counterexample
            .as_ref()
            .is_some_and(|c| c.native.worker.is_some())
        || matches!(evidence, Some(Outcome::Inhabited {native, ..} | Outcome::Empty {native, ..}) if native.worker.is_some())
    {
        return Err(protocol());
    }
    let outcome = match status {
        SourceOutcome::Verified => {
            // The implication can be verified even if its input check ran out of resources.
            if let Some(Outcome::Inconclusive { diagnostic }) = evidence {
                return Ok((interrupted(diagnostic), Some(diagnostic.clone())));
            }
            ReplayOutcome::Accepted
        }
        SourceOutcome::Rejected => ReplayOutcome::Rejected,
        SourceOutcome::Unsupported => ReplayOutcome::Unsupported,
        SourceOutcome::Inconclusive => match &report.native {
            Some(native) => native.outcome,
            None => interrupted(report.diagnostic.as_ref().ok_or_else(protocol)?),
        },
        SourceOutcome::Unavailable => ReplayOutcome::Inconclusive,
    };
    Ok((outcome, report.diagnostic.clone()))
}

impl Receipt {
    fn new(bytes: &[u8], check_requires: bool) -> Self {
        Self {
            closed: false,
            schema: "verum-source-supervised/1",
            request_sha256: (bytes.len() <= WORKER_LIMITS.admission.max_bytes)
                .then(|| sha256(bytes).into()),
            check_requires,
            elaborator: elaborator_identity(),
            checker: admission::checker_identity().into(),
            worker: WorkerReceipt {
                requested: WORKER_LIMITS,
                installed: None,
            },
            outcome: ReplayOutcome::Inconclusive,
            diagnostic: None,
            report: None,
        }
    }

    fn consume(
        &mut self,
        bytes: &[u8],
        expected: InstalledLimits,
        request: &SourceRequest,
    ) -> Result<(), Diagnostic> {
        if bytes == b"output_limit" || bytes.len() as u64 > expected.output_bytes {
            return Err(output_limit());
        }
        if bytes == b"sandbox_unavailable" {
            return Err(diagnostic(
                "process",
                "sandbox_unavailable",
                "The worker could not install process limits.",
            ));
        }
        let split = bytes
            .iter()
            .position(|&b| b == b'\n')
            .ok_or_else(protocol)?;
        let header: Header = serde_json::from_slice(&bytes[..split]).map_err(|_| protocol())?;
        if header.installed != expected
            || header.closed != self.closed
            || header.check_requires != self.check_requires
            || Some(&header.request_sha256) != self.request_sha256.as_ref()
        {
            return Err(protocol());
        }
        let body = &bytes[split + 1..];
        if body == b"output_limit" {
            self.worker.installed = Some(header.installed);
            return Err(output_limit());
        }
        let (report, status) = SourceReport::decode_for_mode(body, request, self.check_requires)
            .map_err(|_| protocol())?;
        (self.outcome, self.diagnostic) = classify(&report, status)?;
        self.worker.installed = Some(header.installed);
        self.report = Some(report);
        Ok(())
    }

    fn launch(
        &mut self,
        bytes: &[u8],
        executable: &std::path::Path,
        required: Maybe<SourceProfile>,
    ) -> Result<(), Diagnostic> {
        if self.request_sha256.is_none() {
            return Err(diagnostic(
                "decode",
                "byte_limit",
                "Source request exceeds its byte budget.",
            ));
        }
        let Ok(request) = serde_json::from_slice::<SourceRequest>(bytes) else {
            self.outcome = ReplayOutcome::Rejected;
            self.diagnostic = Some(diagnostic(
                "decode",
                "invalid_source_request",
                "Expected one strict source request.",
            ));
            return Ok(());
        };
        if !SourceProfile::ALL
            .iter()
            .any(|p| p.as_str() == request.profile)
        {
            self.outcome = ReplayOutcome::Unsupported;
            self.diagnostic = Some(diagnostic(
                "profile",
                "unsupported_profile",
                "Unknown source profile.",
            ));
            return Ok(());
        }
        if required.is_some_and(|profile| profile.as_str() != request.profile) {
            self.outcome = ReplayOutcome::Unsupported;
            self.diagnostic = Some(diagnostic(
                "profile",
                "unsupported_statement_profile",
                "Statement replay requires a closed Pi/Id declaration.",
            ));
            return Ok(());
        }
        let expected = effective_limits(WORKER_LIMITS.process).map_err(|_| {
            diagnostic(
                "process",
                "sandbox_unavailable",
                "Cannot determine inherited worker ceilings.",
            )
        })?;
        let arg = if self.closed {
            CLOSED_WORKER
        } else if self.check_requires {
            REQUIRES_WORKER
        } else {
            WORKER
        };
        let response = run_worker_with_limits(executable, arg, bytes, WORKER_LIMITS)?;
        self.consume(&response, expected, &request)
    }

    fn write(mut self, mut output: impl Write) -> io::Result<()> {
        // The public receipt adds fields to the private frame. The same
        // source-output ceiling applies to the entire serialized receipt.
        let encoded = serde_json::to_vec(&self)?;
        let ceiling = self
            .worker
            .installed
            .map_or(WORKER_LIMITS.process.output_bytes, |limits| {
                limits.output_bytes
            });
        if encoded.len() as u64 <= ceiling {
            return output.write_all(&encoded);
        }
        self.report = None;
        self.outcome = ReplayOutcome::ResourceExhausted;
        self.diagnostic = Some(output_limit());
        serde_json::to_writer(output, &self)?;
        Ok(())
    }
}

#[doc(hidden)]
pub fn run(bytes: &[u8], check_requires: bool) -> io::Result<()> {
    let mut receipt = Receipt::new(bytes, check_requires);
    let result = std::env::current_exe()
        .map_err(|_| {
            diagnostic(
                "process",
                "worker_unavailable",
                "Cannot locate the configured source worker.",
            )
        })
        .and_then(|executable| receipt.launch(bytes, &executable, None));
    if let Err(error) = result {
        receipt.outcome = interrupted(&error);
        receipt.diagnostic = Some(error);
    }
    receipt.write(io::stdout().lock())
}

#[cfg(test)]
#[path = "../tests/unit/source_supervisor.rs"]
mod tests;
