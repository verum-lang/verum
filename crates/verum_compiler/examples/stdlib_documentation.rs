//! Audit public source declarations selected by the host configuration.
//! Run from the checkout root:
//! `cargo run -p verum_compiler --example stdlib_documentation -- [--require-complete]`.
//! This is a source inventory, not a measurement of resolved SDK exports.

use anyhow::{Context, Result, anyhow, ensure};
use clap::Parser;
use serde::{Serialize, Serializer};
use std::fs;
use std::io::{self, Write};
use std::path::{MAIN_SEPARATOR, Path};
use verum_ast::{
    FileId,
    cfg::{CfgEvaluator, TargetConfig},
};
use verum_common::{List, Text};
use verum_fast_parser::VerumParser;

#[derive(Parser)]
#[command(about = "Audit core/**/*.vr using host cfg and emit one JSON report")]
struct Options {
    /// Also fail for missing public descriptions and parameter tags.
    #[arg(long)]
    require_complete: bool,
}

const CODES: [&str; 6] = ["DOC001", "DOC002", "DOC003", "DOC004", "DOC005", "DOC006"];

fn by_code<S: Serializer>(counts: &[usize; CODES.len()], serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_map(CODES.into_iter().zip(counts))
}

#[derive(Default, Serialize)]
struct Counts {
    public_declarations: usize,
    described: usize,
    named_parameters: usize,
    documented_parameters: usize,
    #[serde(serialize_with = "by_code")]
    issue_counts: [usize; CODES.len()],
}

impl Counts {
    fn add(&mut self, other: &Self) {
        self.public_declarations += other.public_declarations;
        self.described += other.described;
        self.named_parameters += other.named_parameters;
        self.documented_parameters += other.documented_parameters;
        for (total, count) in self.issue_counts.iter_mut().zip(other.issue_counts) {
            *total += count;
        }
    }
}

#[derive(Serialize)]
struct Finding {
    code: &'static str,
    message: Text,
    /// Checkout-relative path, one-based line and one-based byte column.
    location: Text,
    byte_start: u32,
    byte_end: u32,
}

#[derive(Serialize)]
struct FileReport {
    source: Text,
    source_blake3: Text,
    counts: Counts,
    issues: List<Finding>,
}

#[derive(Serialize)]
struct Report<'a> {
    schema_version: u8,
    scope: &'static str,
    host_cfg: &'a TargetConfig,
    require_complete: bool,
    file_count: usize,
    totals: Counts,
    files: List<FileReport>,
}

fn sources() -> Result<List<Text>> {
    let mut pending = List::new();
    pending.push(Path::new("core").to_path_buf());
    let mut files = List::new();
    while let Some(path) = pending.pop() {
        let metadata = fs::symlink_metadata(&path).with_context(|| path.display().to_string())?;
        ensure!(
            !metadata.is_symlink(),
            "Symlink in source tree: {}",
            path.display()
        );
        if metadata.is_dir() {
            let entries = fs::read_dir(&path).with_context(|| path.display().to_string())?;
            for entry in entries {
                pending.push(entry.with_context(|| path.display().to_string())?.path());
            }
        } else {
            ensure!(metadata.is_file(), "Not a regular file: {}", path.display());
            if path.extension().is_some_and(|ext| ext == "vr") {
                let name = path
                    .to_str()
                    .with_context(|| format!("Non-UTF-8 path: {}", path.display()))?;
                files.push(Text::from(name.replace(MAIN_SEPARATOR, "/")));
            }
        }
    }
    ensure!(!files.is_empty(), "No core/**/*.vr sources found");
    files.sort();
    Ok(files)
}

fn audit(source: &str, id: FileId, cfg: &CfgEvaluator) -> Result<FileReport> {
    let before = fs::symlink_metadata(source)?;
    ensure!(before.is_file(), "Expected a regular source file");
    ensure!(
        before.len() <= u64::from(u32::MAX),
        "Source exceeds span range"
    );
    let text = fs::read_to_string(source)?;
    let after = fs::symlink_metadata(source)?;
    ensure!(
        after.is_file()
            && before.len() == text.len() as u64
            && before.len() == after.len()
            && before.modified()? == after.modified()?,
        "Source changed or was incompletely read"
    );
    let mut module = VerumParser::new()
        .parse_module_str(&text, id)
        .map_err(|errors| anyhow!("Parse failed: {errors:?}"))?;
    verum_vbc::source::select_members(&mut module.items, cfg)
        .map_err(|span| anyhow!("Invalid cfg at bytes {}..{}", span.start, span.end))?;
    let docs = verum_modules::documentation::collect(&module, &text);
    let mut counts = Counts::default();
    for entry in docs.items.iter().filter(|entry| entry.public) {
        counts.public_declarations += 1;
        counts.described += usize::from(entry.has_description);
        counts.named_parameters += entry.params.len();
    }
    counts.documented_parameters = counts.named_parameters;
    let lines: List<_> = std::iter::once(0)
        .chain(text.match_indices('\n').map(|(i, _)| i + 1))
        .collect();
    let mut issues = List::new();
    for issue in docs.issues.into_iter().filter(|issue| issue.public) {
        let index = CODES
            .iter()
            .position(|code| *code == issue.code)
            .with_context(|| format!("Unclassified documentation issue {}", issue.code))?;
        counts.issue_counts[index] += 1;
        if issue.code == "DOC004" {
            counts.documented_parameters = counts
                .documented_parameters
                .checked_sub(1)
                .context("More missing parameter tags than named inputs")?;
        }
        let span = issue.span;
        let start = span.start as usize;
        ensure!(
            span.file_id == id && text.get(start..span.end as usize).is_some(),
            "Invalid documentation span: {span:?}"
        );
        let line = lines.as_slice().partition_point(|offset| *offset <= start);
        let column = start - lines[line - 1] + 1;
        issues.push(Finding {
            code: issue.code,
            message: issue.message,
            location: format!("{source}:{line}:{column}").into(),
            byte_start: span.start,
            byte_end: span.end,
        });
    }
    Ok(FileReport {
        source: source.into(),
        source_blake3: blake3::hash(text.as_bytes()).to_hex().to_string().into(),
        counts,
        issues,
    })
}

fn main() -> Result<()> {
    let options = Options::parse();
    let cfg = CfgEvaluator::new();
    let mut totals = Counts::default();
    let mut files = List::new();
    for (index, source) in sources()?.into_iter().enumerate() {
        let id = FileId::new(u32::try_from(index + 1)?);
        let file = audit(source.as_str(), id, &cfg).with_context(|| source.to_string())?;
        totals.add(&file.counts);
        files.push(file);
    }
    let failures: usize = CODES
        .into_iter()
        .zip(totals.issue_counts)
        .filter(|(code, _)| options.require_complete || !matches!(*code, "DOC001" | "DOC004"))
        .map(|(_, count)| count)
        .sum();
    let report = Report {
        schema_version: 1,
        scope: "host-cfg-public-source",
        host_cfg: cfg.config(),
        require_complete: options.require_complete,
        file_count: files.len(),
        totals,
        files,
    };
    let mut out = io::BufWriter::new(io::stdout().lock());
    serde_json::to_writer(&mut out, &report)?;
    writeln!(out)?;
    out.flush()?;
    ensure!(
        failures == 0,
        "{failures} public documentation issues failed policy"
    );
    Ok(())
}
