//! Compare the program's raw stdout on the interpreter and native paths.
//! Each invocation is a child of the real CLI. A separate, fresh receipt
//! identifies the path it reached, even when native execution replaces the
//! child via exec. Matching compiler failures cannot establish tier parity.

use crate::tier::{RunRoute, Tier};
use anyhow::{Context, Result};
use serde::Serialize;
use std::io::Read;
use std::path::Path;
use std::process::{Command, Output};

mod streams;

#[derive(Debug, Serialize)]
pub struct TierObservation {
    pub exit: String,
    pub stdout: String,
    pub stderr: String,
    /// Absent if execution never reached a known boundary.
    pub route: Option<RunRoute>,
    /// Preserve the original JSON text fields. Only non-UTF-8 streams need
    /// a lossless secondary representation.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stdout_hex: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stderr_hex: Option<String>,
}

fn render_stream(bytes: Vec<u8>) -> (String, Option<String>) {
    match String::from_utf8(bytes) {
        Ok(text) => (text, None),
        Err(err) => (
            String::from_utf8_lossy(err.as_bytes()).into_owned(),
            Some(hex::encode(err.as_bytes())),
        ),
    }
}

struct Captured {
    output: Output,
    route: Option<RunRoute>,
}

impl Captured {
    fn observation(self) -> TierObservation {
        let exit = match self.output.status.code() {
            Some(code) => code.to_string(),
            None => format!("signal:{:?}", self.output.status),
        };
        let (stdout, stdout_hex) = render_stream(self.output.stdout);
        let (stderr, stderr_hex) = render_stream(self.output.stderr);
        TierObservation {
            exit,
            stdout,
            stderr,
            route: self.route,
            stdout_hex,
            stderr_hex,
        }
    }
}

/// Append-only JSON contract shared by the CLI and the agent protocol.
#[derive(Debug, Serialize)]
pub struct DiffTiersReport {
    pub file: String,
    pub tier0: TierObservation,
    pub tier1: TierObservation,
    pub verdict: String,
    /// One-based stdout line of the first unequal byte.
    pub first_divergence_line: Option<usize>,
    /// Zero-based offset, including the common prefix length for unequal EOF.
    pub first_divergence_byte: Option<usize>,
    pub reason: Option<&'static str>,
}

fn run_tier(exe: &Path, tier: Tier, file: &Path, receipts: &Path) -> Result<Captured> {
    let receipt = receipts.join(tier.as_str());
    let selector = match tier {
        Tier::Interpret => "--interp",
        Tier::Aot => "--aot",
    };
    let output = Command::new(exe)
        .args(["run", "--quiet", selector, "--execution-receipt"])
        .arg(&receipt)
        .arg(file)
        .output()
        .with_context(|| format!("spawning tier {}", tier.as_str()))?;
    let route = std::fs::File::open(receipt)
        .ok()
        .and_then(|file| serde_json::from_reader(file.take(64)).ok());
    Ok(Captured { output, route })
}

fn compare(file: &Path, interp: Captured, aot: Captured) -> DiffTiersReport {
    let difference = streams::difference(&interp.output.stdout, &aot.output.stdout);
    let reason = if !interp.output.status.success() || !aot.output.status.success() {
        Some("execution_failed")
    } else if interp.route.map(RunRoute::tier) != Some(Tier::Interpret)
        || aot.route.map(RunRoute::tier) != Some(Tier::Aot)
    {
        Some("unconfirmed_route")
    } else if difference.is_some() {
        Some("stdout_mismatch")
    } else {
        None
    };
    DiffTiersReport {
        file: file.display().to_string(),
        tier0: interp.observation(),
        tier1: aot.observation(),
        verdict: if reason.is_none() {
            "identical"
        } else {
            "DIVERGENT"
        }
        .into(),
        reason,
        first_divergence_byte: difference.map(|(offset, _)| offset),
        first_divergence_line: difference.map(|(_, line)| line),
    }
}

/// Both entry points use the same judge and the same production run paths.
pub fn judge(file: &Path) -> Result<DiffTiersReport> {
    let exe = std::env::current_exe().context("locating the verum binary")?;
    let dir = tempfile::tempdir().context("creating tier receipt directory")?;
    let receipts = std::path::absolute(dir.path())?;
    let input = std::path::absolute(file)?;
    let interp = run_tier(&exe, Tier::Interpret, &input, &receipts)?;
    let aot = run_tier(&exe, Tier::Aot, &input, &receipts)?;
    Ok(compare(file, interp, aot))
}

pub fn execute(file: &Path, json: bool) -> Result<()> {
    let report = judge(file)?;
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!("tier-identity judgment for {}", report.file);
        println!(
            "  tier0 exit {}, tier1 exit {}",
            report.tier0.exit, report.tier1.exit
        );
        println!("  verdict: {}", report.verdict);
        if let Some(reason) = report.reason {
            println!("  reason: {reason}");
            if let (Some(line), Some(offset)) =
                (report.first_divergence_line, report.first_divergence_byte)
            {
                println!("  first stdout divergence at program line {line}, byte offset {offset}");
                for (name, tier) in [("tier0", &report.tier0), ("tier1", &report.tier1)] {
                    let byte = match &tier.stdout_hex {
                        Some(raw) => raw.get(2 * offset..2 * offset + 2).map(str::to_owned),
                        None => tier
                            .stdout
                            .as_bytes()
                            .get(offset)
                            .map(|byte| format!("{byte:02x}")),
                    };
                    println!("    {name}: {}", byte.as_deref().unwrap_or("EOF"));
                }
            }
            for (name, tier) in [("tier0", &report.tier0), ("tier1", &report.tier1)] {
                if !tier.stderr.is_empty() {
                    println!("  {name} stderr tail:");
                    let tail: Vec<_> = tier.stderr.lines().rev().take(4).collect();
                    for line in tail.into_iter().rev() {
                        println!("    {line}");
                    }
                }
            }
        }
    }
    if report.reason.is_some() {
        std::process::exit(3);
    }
    Ok(())
}
