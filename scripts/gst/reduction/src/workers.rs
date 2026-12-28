use crate::{Error, Evidence, Plan, Result, Segment, digest, encode::Block};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    fmt::Write as _,
    fs::{self, File},
    io::{Read, Write as _},
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
};
use tempfile::TempDir;
use verum_common::{Maybe, Text};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    limits::{InstalledLimits, WorkerReceipt},
    process,
};
use verum_source_proof::{
    SourceOutcome, SourceReport, WORKER_LIMITS,
    finite::{ObligationKind, reachability::Outcome},
    sha256, supervised,
};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Pin {
    pub source_sha256: Text,
    pub native_sha256: Text,
}

/// Only exact reviewed bytes run. A subsequent replacement at either original
/// path cannot switch a worker between segments. The executable directory is
/// private to this process, independent of any transported evidence.
pub struct Pair {
    pin: Pin,
    dir: TempDir,
}

fn unavailable(_: std::io::Error) -> Error {
    Error::Interrupted("worker_io".into())
}

fn snapshot(input: &Path, output: &Path, expected: &str) -> Result<()> {
    let mut file = File::open(input).map_err(unavailable)?;
    let metadata = file.metadata().map_err(unavailable)?;
    const MAX_EXECUTABLE: u64 = 512 * 1024 * 1024;
    if !metadata.is_file() || metadata.len() > MAX_EXECUTABLE || expected.len() != 64 {
        return Err(Error::ToolchainMismatch);
    }
    let mut dest = File::create_new(output).map_err(unavailable)?;
    let mut hash = Sha256::new();
    let mut buf = [0u8; 16384];
    let mut size = 0u64;
    loop {
        let n = file.read(&mut buf).map_err(unavailable)?;
        if n == 0 {
            break;
        }
        size += n as u64;
        if size > metadata.len() {
            return Err(Error::ToolchainMismatch);
        }
        hash.update(&buf[..n]);
        dest.write_all(&buf[..n]).map_err(unavailable)?;
    }
    let mut actual = Text::new();
    for byte in hash.finalize().iter() {
        write!(actual, "{byte:02x}").unwrap();
    }
    if size != metadata.len() || actual.as_str() != expected {
        return Err(Error::ToolchainMismatch);
    }
    dest.set_permissions(fs::Permissions::from_mode(0o500))
        .map_err(unavailable)
}

impl Pair {
    /// Provide digests from the trusted release independently of the submitted
    /// manifest. Matching the linked elaborator and checker is also mandatory.
    pub fn open(source: &Path, native: &Path, pin: Pin) -> Result<Self> {
        let dir = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(unavailable)?;
        snapshot(source, &dir.path().join("source"), &pin.source_sha256)?;
        snapshot(native, &dir.path().join("native"), &pin.native_sha256)?;
        Ok(Self { pin, dir })
    }

    pub fn pin(&self) -> &Pin {
        &self.pin
    }

    pub(super) fn source_worker(&self) -> PathBuf {
        self.dir.path().join("source")
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Header {
    check_requires: bool,
    request_sha256: Text,
    installed: InstalledLimits,
}

fn failure(code: &str) -> Error {
    match code {
        "byte_limit"
        | "input_file_limit"
        | "wall_limit"
        | "cpu_limit"
        | "output_limit"
        | "memory_limit"
        | "parser_limit"
        | "derivation_limit"
        | "normalization_limit"
        | "structural_limit"
        | "finite_case_limit"
        | "source_node_limit" => Error::Exhausted(code.into()),
        _ => Error::Interrupted(code.into()),
    }
}

fn prove_source(pair: &Pair, block: &Block<'_>) -> Result<(SourceReport, SourceOutcome, Header)> {
    let input = serde_json::to_vec(&block.request).map_err(|_| Error::EvidenceMismatch)?;
    let installed = process::effective_limits(WORKER_LIMITS.process).map_err(unavailable)?;
    let reply = process::run_worker_with_limits(
        &pair.source_worker(),
        supervised::REQUIRES_WORKER,
        &input,
        WORKER_LIMITS,
    )
    .map_err(|d| failure(&d.code))?;
    if reply == b"output_limit" {
        return Err(failure("output_limit"));
    }
    let sep = reply
        .iter()
        .position(|&c| c == b'\n')
        .ok_or_else(|| failure("source_protocol"))?;
    let header: Header =
        serde_json::from_slice(&reply[..sep]).map_err(|_| failure("source_protocol"))?;
    if !header.check_requires
        || header.request_sha256.as_str() != sha256(&input)
        || header.installed != installed
    {
        return Err(Error::EvidenceMismatch);
    }
    let bytes = &reply[sep + 1..];
    if bytes == b"output_limit" {
        return Err(failure("output_limit"));
    }
    let (report, status) = SourceReport::decode_for_mode(bytes, &block.request, true)
        .map_err(|_| Error::EvidenceMismatch)?;
    if report
        .native
        .as_ref()
        .is_some_and(|n| n.outcome == ReplayOutcome::ResourceExhausted)
    {
        return Err(Error::Exhausted(
            report
                .diagnostic
                .as_ref()
                .map_or("native_limit", |d| d.code.as_str())
                .into(),
        ));
    }
    if !matches!(status, SourceOutcome::Verified | SourceOutcome::Rejected) {
        return Err(failure(
            report
                .diagnostic
                .as_ref()
                .map_or("missing_report", |d| d.code.as_str()),
        ));
    }
    if !report.source.span.as_ref().is_some_and(|s| {
        s.start as usize == block.function_offset && s.end as usize == block.request.source.len()
    }) {
        return Err(Error::EvidenceMismatch);
    }
    Ok((report, status, header))
}

fn extract<'a>(
    plan: &Plan<'_>,
    index: usize,
    block: &Block<'_>,
    report: &'a SourceReport,
    status: SourceOutcome,
) -> Result<(&'a Judgment, Maybe<usize>)> {
    let (judgment, counterexample) = match status {
        SourceOutcome::Verified => {
            let implementation = report
                .implementation
                .as_ref()
                .ok_or(Error::EvidenceMismatch)?;
            let exact_decl = |name: &str, offset: usize| {
                implementation.dependencies.iter().any(|d| {
                    d.declaration == name
                        && d.span.as_ref().is_some_and(|s| {
                            s.start as usize == offset
                                && block.request.source[offset..].find('\n')
                                    == Some((s.end - s.start) as usize)
                        })
                })
            };
            if implementation.input_cases != block.slots.len()
                || implementation.dependencies.len() != block.columns.len() + 2
                || !exact_decl("Owner", block.owner_offset)
                || !block.columns.iter().all(|c| exact_decl(&c.name, c.offset))
                || implementation.requires_count != 0
                || implementation.ensures_count != 1
                || !matches!(
                    implementation.requires_evidence,
                    Some(Outcome::Unconditional)
                )
                || implementation.obligations.len() != 1
                || implementation.obligations[0].owner != report.source
                || implementation.obligations[0].kind != ObligationKind::FunctionContract
            {
                return Err(Error::EvidenceMismatch);
            }
            (
                report.judgment.as_ref().ok_or(Error::EvidenceMismatch)?,
                None,
            )
        }
        SourceOutcome::Rejected => {
            if !report
                .native
                .as_ref()
                .is_some_and(|n| n.outcome == ReplayOutcome::Rejected)
                || !report
                    .diagnostic
                    .as_ref()
                    .is_some_and(|d| d.code == "type_mismatch")
            {
                return Err(failure("unexpected_source_rejection"));
            }
            // Failure to admit a universal proof is never a negative result.
            let witness = report
                .counterexample
                .as_ref()
                .ok_or_else(|| failure("missing_witness"))?;
            if witness.obligation.kind != ObligationKind::FunctionContract
                || witness.obligation.owner != report.source
                || witness.arguments.len() != 1
            {
                return Err(Error::EvidenceMismatch);
            }
            let index = (0..block.slots.len())
                .find(|i| witness.arguments[0].as_str() == format!("Owner[{i}]"))
                .ok_or(Error::EvidenceMismatch)?;
            (&witness.judgment, Some(index))
        }
        _ => return Err(failure("unexpected_source_outcome")),
    };
    let expected = plan.reference_goal(index, &block.request, counterexample)?;
    if judgment.statement != expected.statement
        || judgment.certificate.claimed_type != expected.statement
        || report.implementation.as_ref().is_some_and(|i| {
            i.function != expected.function || i.function_type != expected.function_type
        })
    {
        return Err(Error::EvidenceMismatch);
    }
    Ok((judgment, counterexample))
}

impl Pair {
    pub(super) fn admit(&self, bytes: &[u8]) -> Result<admission::Report> {
        let native = process::replay(&self.dir.path().join("native"), bytes);
        if native.outcome == ReplayOutcome::ResourceExhausted {
            return Err(Error::Exhausted(
                native
                    .diagnostic
                    .as_ref()
                    .map_or("native_limit", |d| d.code.as_str())
                    .into(),
            ));
        }
        if native.outcome != ReplayOutcome::Accepted
            || !native.is_consistent()
            || !native.worker.is_some_and(|w| w.installed.is_some())
            || native.checker != admission::checker_identity()
            || native.profile != admission::PROFILE
        {
            return Err(failure(
                native
                    .diagnostic
                    .as_ref()
                    .map_or("native_protocol", |d| d.code.as_str()),
            ));
        }
        Ok(native)
    }
}

impl Plan<'_> {
    /// Run both bounded workers, including the second admission of a concrete
    /// false instance on rejection. No input can choose the command or limits.
    pub fn evidence(&self, pair: &Pair, index: usize) -> Result<Evidence> {
        let block = self.block(index)?;
        let (report, status, header) = prove_source(pair, &block)?;
        let (judgment, counterexample) = extract(self, index, &block, &report, status)?;
        let bytes = serde_json::to_vec(judgment).map_err(|_| Error::EvidenceMismatch)?;
        let native = pair.admit(&bytes)?;
        let segment = Segment {
            bounds: self.segments[index].clone(),
            source_sha256: report.source.sha256.as_str().into(),
            request_sha256: header.request_sha256,
            statement_sha256: digest(&judgment.statement)?,
            judgment_sha256: sha256(&bytes).into(),
            counterexample,
        };
        Ok(Evidence {
            request: block.request,
            report,
            native,
            segment,
            source_worker: WorkerReceipt {
                requested: WORKER_LIMITS,
                installed: Some(header.installed),
            },
        })
    }
}
