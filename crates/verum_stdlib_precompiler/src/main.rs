//! T4 of the single-path archive-driven epic.
//!
//! Standalone binary that produces `target/precompiled-stdlib/runtime.vbca`
//! and `target/precompiled-stdlib/runtime.core_metadata`.  Same as
//! `verum stdlib precompile` but in a binary that does NOT depend
//! on the embedded archive — `verum_cli` does, so its build can't
//! invoke itself for the precompile step (chicken-and-egg).
//!
//! Invoked by `verum_compiler/build.rs` (T3) when the
//! checksum-cached archive is stale.  Caller passes the workspace
//! root as the first argument; the binary writes to
//! `<workspace>/target/precompiled-stdlib/runtime.{vbca,core_metadata}`
//! and exits with status 0 on success.

/// The bake is the heaviest step this toolchain runs (~8 GB peak), and
/// on macOS there is no working outer limit — `ulimit -v` reports
/// `setrlimit failed: invalid argument` and leaves the process
/// unlimited. Without a ceiling of its own, a runaway bake takes the
/// machine down with it, which has happened repeatedly. See
/// `verum_common::memory_budget`.
#[global_allocator]
static ALLOC: verum_common::memory_budget::BudgetedAllocator =
    verum_common::memory_budget::BudgetedAllocator::new();

use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result};

#[allow(dead_code)] // Reader lives in the outer build script.
#[path = "../../verum_compiler/build_support/availability.rs"]
mod availability;

fn main() -> ExitCode {
    // Initialise tracing so `tracing::warn!("[lenient] SKIP …")` emissions
    // from `verum_vbc::codegen` are visible at build time.  Honours
    // `RUST_LOG`; defaults to `warn` so the lenient-skip surface always
    // shows up in CI logs without requiring per-developer setup.
    let _ = tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| tracing_subscriber::EnvFilter::new("warn")),
        )
        .with_writer(std::io::stderr)
        .try_init();

    // Bootstrap uses the same ordinary worker stack as the compiler. Source
    // nesting is bounded at parsing/elaboration, not by growing this stack.
    let result = std::thread::Builder::new()
        .name("verum-stdlib-precompiler".into())
        .spawn(run)
        .context("could not start stdlib compiler worker")
        .and_then(|worker| match worker.join() {
            Ok(result) => result,
            Err(panic) => std::panic::resume_unwind(panic),
        });

    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("verum_stdlib_precompiler: {:?}", e);
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let workspace_root = match args.next() {
        Some(p) => PathBuf::from(p),
        None => std::env::current_dir()
            .context("no workspace root supplied and CWD lookup failed")?,
    };

    if !workspace_root.join("core").join("mod.vr").is_file() {
        anyhow::bail!(
            "expected `core/mod.vr` under workspace root {} — pass the verum workspace path as the first argument",
            workspace_root.display()
        );
    }

    let mut cfg = verum_compiler::precompile::PrecompileConfig::for_workspace(&workspace_root)?;
    cfg.threads = match std::env::var("VERUM_PRECOMPILE_THREADS") {
        Ok(value) => Some(value.parse().context("VERUM_PRECOMPILE_THREADS must be a positive integer")?),
        Err(std::env::VarError::NotPresent) => None,
        Err(error) => return Err(error).context("invalid VERUM_PRECOMPILE_THREADS"),
    };
    // Per-target-dir isolation: when build.rs sets VERUM_PRECOMPILE_OUT_DIR
    // (to `<target_root>/precompiled-stdlib`), write the archive there
    // instead of the workspace's default `target/precompiled-stdlib`. This
    // keeps concurrent builds with distinct CARGO_TARGET_DIRs (e.g. an
    // isolated `verum` build) from racing on / clobbering a single shared
    // `runtime.vbca`. The sibling `runtime.core_metadata` follows the
    // archive's directory automatically (written via `with_extension`).
    if let Ok(out_dir) = std::env::var("VERUM_PRECOMPILE_OUT_DIR")
        && !out_dir.is_empty()
    {
        cfg.output_path = PathBuf::from(out_dir).join("runtime.vbca");
    }
    let result = verum_compiler::precompile::precompile_stdlib(&cfg)
        .context("precompile_stdlib failed")?;

    // Emit only after the archive, sidecars and receipt pass readback.
    // The full roster must be available even when tracing is filtered.
    eprintln!("{}", result.unavailable_report_line());
    // Cargo normally hides successful child stderr. Only its private staging
    // directory receives a summary. Standalone SDK outputs stay unchanged.
    if std::env::var_os(availability::REQUEST).as_deref() == Some(std::ffi::OsStr::new("1")) {
        let counts = availability::Counts {
            operations: result.unavailable_operations.len() as u64,
            modules: result.unavailable_module_count() as u64,
        };
        if let Err(error) = counts.stage(&result.output_path, |data| {
            *verum_compiler::hash::hash_bytes(data).as_bytes()
        }) {
            eprintln!("could not stage stdlib availability counts: {error}");
        }
    }
    eprintln!(
        "verum_stdlib_precompiler: {} modules, {} functions in {:?}, {} bytes",
        result.modules_compiled,
        result.functions_compiled,
        result.total_time,
        result.output_size,
    );
    Ok(())
}
