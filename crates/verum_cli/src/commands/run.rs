//! Run command - builds and executes the project
//!
//! # Two-Tier Architecture
//!
//! The execution tiers are:
//! - Tier 0: VBC Interpreter (direct VBC execution, full diagnostics)
//! - Tier 1: AOT compilation via LLVM (native executable)
//!
//! Use `verum run --tier 1` or `--tier aot` for native execution.

use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;
use verum_common::{List, Text};

use crate::config::{CompilationTier, Manifest};
use crate::error::{CliError, Result};
use crate::tier::{RunClock, RunObservation, RunRoute};
use crate::ui;

mod project_cache;

/// Execute the `verum run` command
pub fn execute(
    tier: Option<u8>,
    profile: Option<Text>,
    release: bool,
    example: Option<Text>,
    bin: Option<Text>,
    args: List<Text>,
    observation: &RunObservation,
    on_tier: impl FnOnce(bool) -> Result<()>,
) -> Result<()> {
    let clock = observation.start();
    // Install the embedded scripting-engine compiler hook up front — on the
    // main thread, before any interpreter is created or run — so a host
    // program's very first `script_engine_eval` can never race the lazy
    // install (the per-interpret-phase install can be concurrent with the host
    // starting). Idempotent.
    verum_compiler::api::ensure_scripting_compiler_installed();

    // Determine compilation tier. Apply CLI feature overrides so
    // `--tier`, `-Z codegen.tier=...`, etc. are respected here as well.
    let manifest_dir = Manifest::find_manifest_dir()?;
    let manifest_path = Manifest::manifest_path(&manifest_dir);
    let manifest_source = std::fs::read_to_string(&manifest_path)
        .map_err(|_| CliError::ProjectNotFound(manifest_path.clone()))?;
    let mut manifest = Manifest::from_content(&manifest_source)?;
    crate::feature_overrides::apply_global(&mut manifest)?;
    let selected = crate::config::build_profile(profile.as_deref(), release);

    // Tier resolution priority:
    //  1. Explicit CLI tier (from --tier/--interp/--aot via run_with_tier)
    //  2. [codegen].tier from verum.toml (new unified config system)
    //  3. [profile.dev/release].tier (legacy per-profile config)
    let compilation_tier = if let Some(t) = tier {
        CompilationTier::from_u8(t)
            .ok_or_else(|| CliError::InvalidArgument(format!("Invalid tier {}. Must be 0-1", t)))?
    } else {
        // Check [codegen].tier first (unified config takes precedence).
        match manifest.codegen.tier.as_str() {
            "interpret" => CompilationTier::Interpreter,
            "aot" => CompilationTier::Aot,
            "check" => {
                return Err(CliError::InvalidArgument(
                    "[codegen].tier = \"check\" is for `verum check`, not `verum run`".into(),
                ));
            }
            _ => manifest.get_profile(selected).tier,
        }
    };

    on_tier(matches!(compilation_tier, CompilationTier::Aot))?;
    verum_error::crash::set_tier(compilation_tier.name());

    let bin_name = if let Some(b) = bin {
        b
    } else if let Some(e) = example {
        e
    } else {
        manifest.cog.name.clone()
    };

    // Execute based on compilation tier.
    //

    // Tier 0 (interpreter) skips the AOT build entirely and routes
    // through the canonical `CompilationPipeline::run_interpreter`
    // path so it applies the same safety_gate / type_check /
    // cbgr_analysis phases that production `verum build` enforces.
    // Earlier this command rebuilt VbcCodegen + Interpreter in
    // place — that bypassed every static-analysis phase and made
    // `verum run` divergent from `verum build` (and from vtest,
    // which already uses the canonical path).
    //

    // Tier 1 (AOT) builds first then exec's the binary.
    match compilation_tier {
        CompilationTier::Interpreter => {
            run_vbc_interpreted(
                &manifest_dir, &manifest_path, &manifest, &manifest_source, selected, &args,
                clock, observation.timings,
            )
        }
        CompilationTier::Aot => {
            // Build first (only the AOT path needs a binary on disk).
            super::build::execute(
                profile.clone(),
                None, // refs
                None, // verify
                release,
                crate::config::LlvmConfig::default(),
                None,       // jobs
                false,      // keep_temps
                false,      // all_features
                false,      // no_default_features
                None,       // features
                false,      // timings
                None,       // lto
                false,      // static_link
                false,      // strip
                false,      // strip_debug
                verum_compiler::options::EmitMode::Binary,
                None,       // emit_output
                false,      // emit_types
                false,      // emit_vbc
                None,       // windows_subsystem_cli
                verum_compiler::lint::LintConfig::default(),
                false,      // smt_stats
            )?;
            run_native(&manifest_dir, selected.directory(), &bin_name, &args, clock)
        }
    }
}

/// Run VBC interpreted (Tier 0).
///
/// On a cache miss, `CompilationPipeline::run_interpreter` checks the
/// project and runs the shared `phase_interpret` with the invocation's
/// arguments. An empty argument list follows the same validation path.
///
/// **History**: this function previously rebuilt `VbcCodegen` +
/// `Interpreter` in place from a manually-merged AST, bypassing
/// every static-analysis phase. That made `verum run --tier 0`
/// divergent from `verum build` (no safety_gate / type_check /
/// cbgr_analysis) and divergent from `vtest` (which has used the
/// canonical pipeline since #178). Consolidated 2026-04-27
/// (task #35) so the three entry points all hit the same code
/// path — fixes in the pipeline reach every consumer immediately.
fn run_vbc_interpreted(
    manifest_dir: &PathBuf,
    manifest_path: &std::path::Path,
    manifest: &Manifest,
    manifest_source: &str,
    selected: verum_compiler::options::BuildProfile,
    args: &[Text],
    clock: RunClock<'_>,
    timings: bool,
) -> Result<()> {
    use verum_compiler::options::{CompilerOptions, VerifyMode};
    use verum_compiler::pipeline::CompilationPipeline;
    use verum_compiler::session::Session;

    // Resolve entry point. Prefer src/main.vr (cog convention),
    // fall back to a top-level main.vr for script-style projects.
    let main_file = {
        let primary = manifest_dir.join("src").join("main.vr");
        if primary.exists() {
            primary
        } else {
            let secondary = manifest_dir.join("main.vr");
            if secondary.exists() {
                secondary
            } else {
                return Err(CliError::Custom(format!(
                    "Entry point not found: {}. Create src/main.vr with a fn main() function.",
                    primary.display()
                )));
            }
        }
    };

    ui::status("Interpreting", &format!("{}", main_file.display()));

    let start = Instant::now();

    let mut options = CompilerOptions {
        input: main_file,
        language_features: crate::feature_overrides::manifest_to_features(manifest)?,
        // `verum run` defaults to Auto verify_mode (matches the
        // CompilerOptions default — runtime + SMT heuristic).
        // Manifest-driven verify_mode propagation is a separate
        // plumbing follow-up to keep this consolidation strictly
        // behaviour-equivalent for the validated subset.
        verify_mode: VerifyMode::Auto,
        ..Default::default()
    };
    manifest.apply_profile(selected, &mut options);
    let mut session = Session::new(options);
    session.set_jit_reporting(timings);
    let installed_sources =
        crate::registry::installed::register(&mut session, manifest_dir, manifest)?;

    // Both fresh and cached VBC receive the original invocation.
    let args_list: List<Text> = args.iter().cloned().collect();

    let cache = if installed_sources.is_none() {
        project_cache::ProjectCache::prepare(
            &session, manifest_path, manifest_source, manifest,
        )
    } else {
        None
    };
    let cached = cache.as_ref().map(|cache| cache.load(&mut session)).transpose()?.flatten();
    let exit = if let Some((file, module)) = cached {
        // Never retry after admission to the VM. User code may have run.
        let (exit, jit) = super::file::execute_cached_vbc(
            session, args_list, module, Some(file), false, None,
        )?;
        super::file::finish_vm_observation(clock, RunRoute::ProjectCachedVbc, jit)?;
        exit
    } else {
        crate::error::ensure_runtime_prepared()?;
        let result = CompilationPipeline::new_interpreter(&mut session).run_interpreter(args_list);
        let jit = super::file::finish_vm_result(&session, result, None)?;
        super::file::finish_vm_observation(clock, RunRoute::ProjectInterpreter, jit)?;
        if let Some(cache) = cache {
            cache.publish(&session);
        }
        session.take_exit_code()
    };
    let elapsed = start.elapsed();
    ui::note(&format!("executed in {}", ui::format_duration(elapsed)));

    // Translate the program's recorded exit code to a process exit.
    // The pipeline records via `Session::record_exit_code` instead of
    // calling `process::exit` directly, so any post-execution work
    // (timing prints, future telemetry flushes) runs first. `None`
    // means the program returned `()` or a non-numeric value — exit
    // 0 by convention, which the CLI's normal Ok-path delivers.
    drop(installed_sources);
    if let Some(code) = exit {
        std::process::exit(code);
    }

    Ok(())
}

/// Run native executable (Tier 1: AOT)
fn run_native(
    manifest_dir: &PathBuf,
    mode: &str,
    bin_name: &Text,
    args: &[Text],
    clock: RunClock<'_>,
) -> Result<()> {
    let exe_path = manifest_dir
        .join("target")
        .join(mode)
        .join(bin_name.as_str());

    #[cfg(target_os = "windows")]
    let exe_path = exe_path.with_extension("exe");

    if !exe_path.exists() {
        return Err(CliError::Custom(format!(
            "Executable not found: {}. Run 'verum build' first.",
            exe_path.display()
        )));
    }

    ui::status("Running", &format!("`{}`", exe_path.display()));

    let start = Instant::now();

    let mut cmd = Command::new(&exe_path);
    for arg in args {
        cmd.arg(arg.as_str());
    }

    clock.finish(RunRoute::ProjectAot)?;
    let status = cmd.status().map_err(|e| {
        CliError::Custom(format!("Failed to execute {}: {}", exe_path.display(), e))
    })?;

    let elapsed = start.elapsed();

    if !status.success() {
        // A child that died on a SIGNAL has `status.code() == None`. Collapsing
        // that to exit 1 hid the crash CLASS from harnesses — a SIGSEGV(139)
        // looked identical to a clean `exit 1`, so AOT crash triage had to
        // bypass this wrapper with the raw binary + lldb just to SEE the signal
        // (T0204). Honour the shell convention: report 128+signum loudly, and
        // name the signal so the crash class is visible in the run output.
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            if let Some(signum) = status.signal() {
                let name = signal_name(signum);
                ui::error(&format!(
                    "process died on signal {} ({}) — exiting {}",
                    signum,
                    name,
                    128 + signum
                ));
                std::process::exit(128 + signum);
            }
        }
        let code = status.code().unwrap_or(1);
        ui::error(&format!("process exited with code: {}", code));
        std::process::exit(code);
    }

    ui::note(&format!("completed in {}", ui::format_duration(elapsed)));
    Ok(())
}

// `load_source_modules` / `parse_source_file` removed in task #35:
// the canonical CompilationPipeline does its own multi-file
// discovery via `Session.discover_project_files()` +
// `phase_load_source` / `phase_parse`, so the duplicated
// walkdir+VerumParser scaffolding here was redundant.

/// Map a POSIX signal number to its conventional name (T0204). A bare
/// number tells a human almost nothing; the NAME is the crash class —
/// SIGSEGV (bad memory access) vs SIGABRT (assert/`abort`) vs SIGBUS
/// (misaligned/unmapped) vs SIGILL (bad instruction) route triage down
/// entirely different paths. Unknown signals fall back to `SIG<n>`.
#[cfg(unix)]
fn signal_name(signum: i32) -> &'static str {
    match signum {
        1 => "SIGHUP",
        2 => "SIGINT",
        3 => "SIGQUIT",
        4 => "SIGILL",
        6 => "SIGABRT",
        7 => "SIGBUS",
        8 => "SIGFPE",
        9 => "SIGKILL",
        11 => "SIGSEGV",
        13 => "SIGPIPE",
        15 => "SIGTERM",
        _ => "SIG?",
    }
}
