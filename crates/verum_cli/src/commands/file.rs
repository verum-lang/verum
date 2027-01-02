//! File-based compilation commands
//!
//! This module provides single-file operations that work independently
//! of Verum projects. These commands are useful for quick scripts,
//! testing, and REPL-style development.
//!
//! Single-file compilation commands integrated into the main verum CLI.

use anyhow::Result;
use colored::Colorize;
use std::path::PathBuf;
use std::time::Instant;
use verum_common::{List, Text};

use crate::error::CliError;
use crate::script::Invocation;
use crate::script::context::{ScriptContext, ScriptSnapshot};
use crate::script::permission_flags::PermissionFlags;
use crate::tier::{RunObservation, RunRoute, Tier};
use crate::ui;

use verum_compiler::{
    options::{BuildProfile, CompilerOptions, OutputFormat, VerifyMode, VerifyStrategy},
    pipeline::CompilationPipeline,
    repl::Repl,
    session::{JitReport, ProjectLocation, ScriptProjectInputs, Session},
};
#[cfg(feature = "embedded-verify")]
use verum_compiler::verify_cmd::VerifyCommand;

/// Parse verify mode from string.
///
/// Accepts the three core verify modes (`auto`, `runtime`, `proof`) plus
/// the focused tactic-family aliases `cubical` and `dependent` and the
/// strategy rungs `thorough` / `certified` (proof pipeline at a
/// stricter `VerifyStrategy` — mandatory termination obligations,
/// Certified adds the kernel recheck; T0671). The tactic-family
/// aliases route through the proof pipeline at the `VerifyMode` layer
/// (the underlying tactic dispatch happens inside
/// `verum_smt::tactic_evaluation` based on the obligation shape, not the
/// CLI mode); the CLI just acknowledges the user's intent so the
/// invocation doesn't error out.
fn parse_verify_mode(mode: &str) -> Result<(VerifyMode, VerifyStrategy), CliError> {
    match mode.to_lowercase().as_str() {
        "auto" => Ok((VerifyMode::Auto, VerifyStrategy::Proof)),
        "runtime" => Ok((VerifyMode::Runtime, VerifyStrategy::Proof)),
        "proof" | "cubical" | "dependent" | "compare" => {
            Ok((VerifyMode::Proof, VerifyStrategy::Proof))
        }
        "thorough" => Ok((VerifyMode::Proof, VerifyStrategy::Thorough)),
        "certified" => Ok((VerifyMode::Proof, VerifyStrategy::Certified)),
        _ => Err(CliError::InvalidArgument(format!(
            "Invalid verify mode: {}. Must be one of: auto, runtime, proof, thorough, certified, cubical, dependent, compare",
            mode
        ))),
    }
}

/// Build single file to executable.
///
/// The single-file path uses the same explicit LLVM target selection as a
/// project build, without inheriting project-specific manifest defaults.
pub fn build(
    file: &str,
    emit_output: Option<PathBuf>,
    profile: Option<BuildProfile>,
    verify_mode: &str,
    timeout: u64,
    show_costs: bool,
    emit_vbc: bool,
    target: crate::config::LlvmConfig,
    emit_mode: verum_compiler::options::EmitMode,
    lint_config: verum_compiler::lint::LintConfig,
) -> Result<(), CliError> {
    let start = std::time::Instant::now();

    let input = PathBuf::from(file);
    if !input.exists() {
        return Err(CliError::FileNotFound(file.to_string()));
    }

    let target_label = target.target_triple.as_deref()
        .map(|t| format!(" → {}", t))
        .unwrap_or_default();
    ui::status("Compiling", &format!("{} (AOT){}", file, target_label));

    let (verify_mode, verify_strategy) = parse_verify_mode(verify_mode)?;

    // Inherit CLI feature overrides so single-file AOT build fires
    // the same gates as `verum build` / `verum run`.
    let language_features = crate::feature_overrides::source_features(&input)?;
    let mut options = CompilerOptions {
        input: input.clone(),
        emit_output,
        verify_mode,
        verify_strategy,
        smt_timeout_secs: timeout,
        show_verification_costs: show_costs,
        output_format: OutputFormat::Human,
        emit_vbc,
        emit_mode,
        lint_config,
        language_features,
        ..file_options(profile, Tier::Aot)
    };
    super::build::configure_target(&mut options, target, &crate::config::LlvmConfig::default())?;

    // If the single file is script-shaped (`#!` or `// /// script`), validate
    // frontmatter version constraints, resolve declared dependencies, and
    // bake the resolved permission policy into the native executable — exact
    // parity with `verum run --aot` and Tier 0.
    let mut script_cog_resolver: Option<verum_modules::cog_resolver::CogResolver> = None;
    #[cfg(feature = "embedded-aot")]
    let mut aot_permission_policy = None;
    let mut _source_snapshots = Vec::new();
    if is_script_shaped(&input) {
        use crate::script::context::{ScriptContext, ScriptContextOptions};
        let ctx = ScriptContext::from_path(
            &input,
            &ScriptContextOptions {
                flags: crate::script::permission_flags::PermissionFlags::default(),
                compiler_version: env!("CARGO_PKG_VERSION").to_string(),
                extra_cache_flags: Vec::new(),
            },
        )
        .map_err(|e| CliError::Custom(format!("script context: {e}")))?;
        if let Some(fm) = ctx.frontmatter.as_ref() {
            check_frontmatter_version(fm)?;
            apply_script_optimization(&mut options, fm.profile.as_ref());
            if !fm.dependencies.is_empty() {
                let resolved = resolve_script_dependencies(fm, &input)?;
                persist_script_lockfile(&ctx, &input, &resolved.locked)?;
                script_cog_resolver = Some(resolved.resolver);
                _source_snapshots = resolved.sources;
            }
        }
        #[cfg(feature = "embedded-aot")]
        {
            aot_permission_policy = build_aot_permission_policy(&ctx);
        }
    }

    crate::error::ensure_runtime_prepared()?;
    let mut session = Session::new(options);
    let opt_tag = super::build::optimization_label(session.options());
    #[cfg(feature = "embedded-aot")]
    if let Some(policy) = aot_permission_policy {
        session.set_aot_permission_policy(policy);
    }
    if let Some(resolver) = script_cog_resolver {
        session.set_cog_resolver(resolver);
    }
    let mut pipeline = CompilationPipeline::new(&mut session);

    // Build native executable instead of interpreting
    let executable_path = pipeline
        .run_native_compilation()
        .map_err(|e| CliError::CompilationFailed(e.to_string()))?;
    drop(_source_snapshots);

    ui::success(&format!(
        "[{}] target(s) in {}",
        opt_tag,
        ui::format_duration(start.elapsed())
    ));

    if executable_path.exists() {
        let binary_size = std::fs::metadata(&executable_path)
            .map(|m| ui::format_size(m.len()))
            .unwrap_or_else(|_| "unknown".to_string());
        ui::detail(
            match emit_mode {
                verum_compiler::options::EmitMode::Object => "Object",
                verum_compiler::options::EmitMode::Assembly => "Assembly",
                _ => "Binary",
            },
            &format!("{} ({})", executable_path.display(), binary_size),
        );
    }

    Ok(())
}

/// Check single file without compilation
pub fn check(file: &str, continue_on_error: bool, parse_only: bool, script_mode: bool) -> Result<(), CliError> {
    let start = std::time::Instant::now();

    let input = PathBuf::from(file);
    if !input.exists() {
        return Err(CliError::FileNotFound(file.to_string()));
    }

    if parse_only {
        ui::status("Parsing", file);
    } else {
        ui::status("Checking", file);
    }

    // Build LanguageFeatures from any installed CLI overrides so
    // `verum check file.vr -Z safety.unsafe_allowed=false` fires the
    // same gates as `verum run` / `verum build`.
    let language_features = crate::feature_overrides::source_features(&input)?;
    let options = CompilerOptions {
        input,
        output_format: OutputFormat::Human,
        continue_on_error,
        script_mode,
        language_features,
        ..Default::default()
    };

    let mut session = Session::new(options);
    let mut pipeline = CompilationPipeline::new(&mut session);

    if parse_only {
        pipeline.run_parse_only()
            .map_err(|e| CliError::CompilationFailed(e.to_string()))?;
    } else {
        pipeline.run_check_only()
            .map_err(|e| CliError::CompilationFailed(e.to_string()))?;
    }
    ui::success(&format!(
        "{} {} in {}",
        if parse_only { "parsing" } else { "checking" },
        file,
        ui::format_duration(start.elapsed())
    ));
    Ok(())
}

/// Run single file (interpret or compile and execute)
pub fn run(file: &str, args: List<Text>, skip_verify: bool) -> Result<(), CliError> {
    run_with_tier(file, args, skip_verify, None, false)
}

/// Run single file with tier selection
///
/// Tier selection:
/// - Tier 0 (interpreter): Direct interpretation, instant start
/// - Tier 1 (aot): AOT compilation via LLVM, production quality
pub fn run_with_tier(
    file: &str,
    args: List<Text>,
    skip_verify: bool,
    tier: Option<u8>,
    timings: bool,
) -> Result<(), CliError> {
    run_with_tier_and_flags(
        file,
        args,
        skip_verify,
        tier,
        timings,
        crate::script::permission_flags::PermissionFlags::default(),
    )
}

/// Run single file with tier selection AND CLI permission overrides.
///
/// Permission flags (`--allow`, `--allow-all`, `--deny-all`) merge
/// with the script's frontmatter `permissions = [...]` declaration
/// per the Deno-style precedence in [`build_permission_set`]:
/// frontmatter ∪ CLI flags, then `--allow-all` / `--deny-all`
/// overrides. For non-script invocations the flags are ignored —
/// the permission policy is built only when the entry source has a
/// frontmatter `permissions = [...]` field OR a CLI grant is
/// present.
pub fn run_with_tier_and_flags(
    file: &str,
    args: List<Text>,
    skip_verify: bool,
    tier: Option<u8>,
    timings: bool,
    permission_flags: crate::script::permission_flags::PermissionFlags,
) -> Result<(), CliError> {
    run_with_observation(
        file, args, skip_verify, tier, None, &RunObservation::with_timings(timings), permission_flags, None,
    )
}

/// Execute an inline script (`verum -e` or `verum -` stdin) purely in-memory
/// without writing a temporary file to `$TMPDIR` and without prepending a
/// synthetic `#!` line (preserving exact 1-based line numbers in diagnostics
/// and avoiding single-use pollution of `~/.verum/script-cache/`).
pub fn run_inline_script(
    label: &str,
    source: String,
    args: List<Text>,
    profile: Option<BuildProfile>,
    observation: &RunObservation,
    permission_flags: crate::script::permission_flags::PermissionFlags,
    runtime_report: Option<crate::runtime_diagnostics::ReportRequest>,
) -> Result<(), CliError> {
    let started_at = observation.start_instant();
    let virtual_path = PathBuf::from(format!("<{label}>"));
    let options = CompilerOptions {
        input: virtual_path,
        script_mode: true,
        ..file_options(profile, Tier::Interpret)
    };
    let run = FileRun::bind(
        ScriptEntry::Anonymous(source.into_bytes().into()),
        options,
        Tier::Interpret,
        &permission_flags,
        started_at,
    )?;
    run_script_interpreted(run, args, observation, permission_flags, runtime_report)
}

/// Execute the supplied buffer at its logical project path. Only sibling
/// modules and dependencies are read from the filesystem.
pub fn run_stdin_at(
    path: PathBuf,
    source: String,
    args: List<Text>,
    profile: Option<BuildProfile>,
    observation: &RunObservation,
    permission_flags: crate::script::permission_flags::PermissionFlags,
    runtime_report: Option<crate::runtime_diagnostics::ReportRequest>,
    source_mode: verum_common::source_mode::SourceMode,
) -> Result<(), CliError> {
    let started_at = observation.start_instant();
    let input = std::path::absolute(path)?;
    if input.file_name().is_none() || input.is_dir() {
        return Err(CliError::InvalidArgument(
            "--stdin-filepath must name a file".into(),
        ));
    }
    let options = CompilerOptions {
        input,
        script_mode: source_mode == verum_common::source_mode::SourceMode::Script,
        ..file_options(profile, Tier::Interpret)
    };
    let run = FileRun::bind(
        ScriptEntry::NamedBuffer(source.into_bytes().into()),
        options,
        Tier::Interpret,
        &permission_flags,
        started_at,
    )?;
    run_script_interpreted(run, args, observation, permission_flags, runtime_report)
}

/// Owned preparation shared by cache lookup and the worker on a miss.
/// The logical path is retained for project resolution and diagnostics.
pub(crate) struct FileRun {
    pub(crate) tier: Tier,
    options: CompilerOptions,
    ctx: ScriptContext,
    project: ScriptProjectInputs,
    in_memory: bool,
    native_admission: Option<blake3::Hash>,
    cached_native: Option<PathBuf>,
    started_at: Option<Instant>,
}

enum ScriptEntry {
    File(ScriptSnapshot),
    NamedBuffer(List<u8>),
    Anonymous(List<u8>),
}

// Files without a selected profile keep their tier defaults. The script's
// explicit opt-level can then override the chosen default, including with 0.
fn file_options(profile: Option<BuildProfile>, tier: Tier) -> CompilerOptions {
    let mut options = CompilerOptions::default();
    if let Some(profile) = profile {
        options.build_profile = Some(profile);
        options.optimization_level = profile.default_opt_level();
        options.debug_info = profile.default_debug_info();
    } else if tier == Tier::Aot {
        options.optimization_level = 2;
    }
    options
}

fn apply_script_optimization(
    options: &mut CompilerOptions,
    profile: Option<&crate::script::frontmatter::ProfileOverrides>,
) {
    if let Some(level) = profile.and_then(|p| p.opt_level) {
        options.optimization_level = level.min(3);
    }
}

impl FileRun {
    pub(crate) fn read(
        file: &str,
        invocation: Invocation,
        skip_verify: bool,
        tier: Option<u8>,
        selected: Option<BuildProfile>,
        permissions: &PermissionFlags,
        started_at: Option<Instant>,
    ) -> Result<Self, CliError> {
        let input = PathBuf::from(file);
        let snapshot = ScriptSnapshot::read(&input).map_err(|error| match error {
            crate::script::context::ScriptContextError::Io { source, .. }
                if source.kind() == std::io::ErrorKind::NotFound =>
            {
                CliError::FileNotFound(file.to_owned())
            }
            other => CliError::Custom(format!("script context: {other}")),
        })?;
        // A prefix probe permits argv rewriting only. Authorize these exact
        // bytes before tier selection, cache lookup or compilation.
        if invocation == Invocation::Shebang && !snapshot.has_shebang() {
            return Err(CliError::InvalidArgument(
                crate::script::missing_shebang_message(&input),
            ));
        }
        let profile = snapshot.profile();
        let tier = match tier.or_else(|| profile.and_then(|p| p.tier)) {
            None | Some(0) => Tier::Interpret,
            Some(1) => Tier::Aot,
            Some(t) => {
                return Err(CliError::InvalidArgument(format!(
                    "Invalid tier '{t}'. Valid tiers: 0 (interpreter), 1 (aot)"
                )));
            }
        };
        let (verify_mode, verify_strategy) = if skip_verify {
            (VerifyMode::Runtime, VerifyStrategy::default())
        } else if let Some(verify) = profile.and_then(|p| p.verify.as_deref()) {
            parse_verify_mode(verify)?
        } else {
            (VerifyMode::Auto, VerifyStrategy::default())
        };
        let options = CompilerOptions {
            input,
            verify_mode,
            verify_strategy,
            output_format: OutputFormat::Human,
            ..file_options(selected, tier)
        };
        Self::bind(ScriptEntry::File(snapshot), options, tier, permissions, started_at)
    }

    fn bind(
        entry: ScriptEntry,
        mut options: CompilerOptions,
        tier: Tier,
        permissions: &PermissionFlags,
        started_at: Option<Instant>,
    ) -> Result<Self, CliError> {
        let discovery_error = |error: anyhow::Error| {
            CliError::Custom(format!("discover project sources: {error:#}"))
        };
        let anonymous = matches!(&entry, ScriptEntry::Anonymous(_));
        let logical = if anonymous {
            options.input.clone()
        } else {
            std::path::absolute(&options.input)?
        };
        // A named stdin buffer uses its project's policy but never the
        // contents or execution profile of a file at the logical path.
        let (snapshot, in_memory) = match entry {
            ScriptEntry::File(snapshot) => (snapshot, false),
            ScriptEntry::Anonymous(source) => (
                ScriptSnapshot::anonymous(&logical, source)
                    .map_err(|error| CliError::Custom(format!("script context: {error}")))?,
                true,
            ),
            ScriptEntry::NamedBuffer(source) => (
                ScriptSnapshot::from_buffer(&options.input, source)
                    .map_err(|error| CliError::Custom(format!("script context: {error}")))?,
                true,
            ),
        };
        apply_script_optimization(&mut options, snapshot.profile());
        let kind = match tier {
            Tier::Aot => ScriptCacheInput::Native,
            Tier::Interpret => ScriptCacheInput::Interpreted {
                in_memory,
                script_mode: options.script_mode,
            },
        };
        let canonical = snapshot.source_path();
        let location = if anonymous {
            ProjectLocation::anonymous(canonical)
        } else {
            CompilationPipeline::project_location(&logical, canonical).map_err(discovery_error)?
        };
        let (features, policy) = crate::feature_overrides::source_policy(location.policy_manifest())?;
        options.language_features = features;
        let mut context = script_context_options(&options, canonical, permissions, kind)?;
        if location.declaration_manifest().is_none()
            && let Some(boundary) = location.lookup_boundary()
        {
            context.extra_cache_flags.push(format!(
                "lookup-boundary={}",
                hex::encode(boundary.as_os_str().as_encoded_bytes())
            ));
        }
        let project = location
            .script_inputs(policy.as_ref().map(Text::as_str))
            .map_err(discovery_error)?;
        let flags = &mut context.extra_cache_flags;
        flags.push(format!("project-membership={}", project.membership));
        if logical != canonical {
            flags.push(format!(
                "logical-entry={}",
                hex::encode(logical.as_os_str().as_encoded_bytes())
            ));
        }
        // A symlink may select different invocation and declaration
        // manifests. Hash each once, in the original cache-key order.
        for (role, path, digest) in project.manifest_identities() {
            flags.push(format!(
                "{role}-manifest={}:{}",
                hex::encode(path.as_os_str().as_encoded_bytes()),
                digest,
            ));
        }
        flags.push(format!(
            "stdlib={}",
            verum_compiler::embedded_stdlib_vbc::resolved_stdlib_identity()
        ));
        let ctx = ScriptContext::from_snapshot(snapshot, &context)
            .map_err(|e| CliError::Custom(format!("script context: {e}")))?;
        if let Some(fm) = ctx.frontmatter.as_ref() {
            check_frontmatter_version(fm)?;
        }
        if !project.is_virtual() && !ctx.matches_entry(&options.input) {
            return Err(CliError::Custom(format!(
                "source entry target changed during preparation: {}",
                options.input.display()
            )));
        }
        let native_admission = (tier == Tier::Aot).then(|| ctx.native_admission(&context));
        let cached_native = if cfg!(feature = "embedded-aot") && tier == Tier::Aot
            && script_header(&ctx)
            && !is_ephemeral_temp_script(&options.input)
        {
            lookup_aot_binary(ctx.cache_key, ctx.source.len() as u64)
        } else {
            None
        };
        Ok(Self {
            tier,
            options,
            ctx,
            project,
            in_memory,
            native_admission,
            cached_native,
            started_at,
        })
    }

    pub(crate) fn native_admission(&self) -> Option<blake3::Hash> {
        self.native_admission
    }

    pub(crate) fn source(&self) -> &[u8] {
        &self.ctx.source
    }
}

fn script_header(ctx: &ScriptContext) -> bool {
    ctx.frontmatter.is_some() || crate::script::starts_with_shebang(&ctx.source)
}

/// Fast-path pre-LLVM, pre-thread-spawn lookup for cached Tier-1 AOT scripts.
///
/// Called on the main thread from `main_inner` when `verum run --aot <file>`
/// (or a script whose frontmatter declares `[profile] tier = 1`) targets an
/// on-disk script. On a verified cache hit (entry bytes, compiler, flags,
/// features, stdlib digest, and every transitive `CacheDep` all match),
/// replaces the current process directly via Unix `execve` without touching
/// LLVM or spawning the compiler worker.
///
/// Returns `Ok(false)` on cache miss (or any non-script / unsupported case)
/// so the normal compiler pipeline runs seamlessly.
pub(crate) fn try_fast_exec_cached_aot(
    run: &FileRun,
    args: &[String],
    permission_flags: &PermissionFlags,
    observation: &RunObservation,
) -> Result<bool, CliError> {
    let Some(cached) = &run.cached_native else {
        return Ok(false);
    };
    let script_ctx = &run.ctx;
    if script_ctx.enforced_permissions().is_some()
        && (!permission_flags.allow.is_empty()
            || permission_flags.allow_all
            || permission_flags.deny_all
            || ui::is_verbose())
    {
        ui::status(
            "Permissions",
            &format!(
                "{} grants baked into AOT binary",
                script_ctx.permissions.len()
            ),
        );
    }
    if ui::is_verbose() {
        ui::status("Running", &format!("`{}` (cached AOT)", cached.display()));
    }
    let args_list: List<Text> = args.iter().map(|s| s.clone().into()).collect();
    observation.start_at(run.started_at).finish(RunRoute::FastCachedAot)?;
    exec_native_binary(cached, &args_list, true)?;
    Ok(true)
}

pub fn run_with_observation(
    file: &str,
    args: List<Text>,
    skip_verify: bool,
    tier: Option<u8>,
    profile: Option<BuildProfile>,
    observation: &RunObservation,
    permission_flags: crate::script::permission_flags::PermissionFlags,
    runtime_report: Option<crate::runtime_diagnostics::ReportRequest>,
) -> Result<(), CliError> {
    let run = FileRun::read(
        file,
        Invocation::Command,
        skip_verify,
        tier,
        profile,
        &permission_flags,
        observation.start_instant(),
    )?;
    run_prepared(run, args, observation, permission_flags, runtime_report)
}

pub(crate) fn run_prepared(
    run: FileRun,
    args: List<Text>,
    observation: &RunObservation,
    permission_flags: PermissionFlags,
    runtime_report: Option<crate::runtime_diagnostics::ReportRequest>,
) -> Result<(), CliError> {
    if runtime_report.is_some() && run.tier == Tier::Aot {
        return Err(CliError::InvalidArgument(
            "Runtime diagnostics require interpreter execution".into(),
        ));
    }
    match run.tier {
        Tier::Interpret => {
            run_script_interpreted(run, args, observation, permission_flags, runtime_report)?;
        }
        #[cfg(not(feature = "embedded-aot"))]
        Tier::Aot => return Err(CliError::CompilationFailed(
            "native execution requires the matching verum-aot component".into(),
        )),
        #[cfg(feature = "embedded-aot")]
        Tier::Aot => {
            let FileRun {
                options,
                ctx: script_ctx,
                project,
                cached_native,
                started_at,
                ..
            } = run;
            let input = options.input.clone();
            let clock = observation.start_at(started_at);
            let is_script = script_header(&script_ctx);
            let aot_permission_policy = build_aot_permission_policy(&script_ctx);
            if aot_permission_policy.is_some() {
                ui::status(
                    "Permissions",
                    &format!(
                        "{} grants baked into AOT binary",
                        script_ctx.permissions.len()
                    ),
                );
            }
            let is_temp_script = is_ephemeral_temp_script(&input);
            let aot_cache_key = if is_script && !is_temp_script {
                if let Some(cached) = cached_native {
                    if ui::is_verbose() {
                        ui::status("Running", &format!("`{}` (cached AOT)", cached.display()));
                    }
                    clock.finish(RunRoute::CachedAot)?;
                    return exec_native_binary(&cached, &args, true);
                }
                Some(script_ctx.cache_key)
            } else {
                None
            };

            let mut script_cog_resolver: Option<verum_modules::cog_resolver::CogResolver> = None;
            let mut _source_snapshots = Vec::new();
            if let Some(fm) = script_ctx.frontmatter.as_ref()
                && !fm.dependencies.is_empty()
            {
                let resolved = resolve_script_dependencies(fm, &input)?;
                if !is_temp_script {
                    persist_script_lockfile(&script_ctx, &input, &resolved.locked)?;
                }
                script_cog_resolver = Some(resolved.resolver);
                _source_snapshots = resolved.sources;
            }

            crate::error::ensure_runtime_prepared()?;
            let mut session = Session::new(options);
            register_script_source(&mut session, &script_ctx, &project)?;
            if let Some(policy) = aot_permission_policy {
                session.set_aot_permission_policy(policy);
            }
            if let Some(resolver) = script_cog_resolver {
                session.set_cog_resolver(resolver);
            }
            let mut pipeline = CompilationPipeline::new(&mut session);

            match pipeline.run_native_compilation() {
                Ok(executable) => {
                    if observation.timings {
                        print_phase_timings(&session);
                    }

                    // Persist the freshly-compiled AOT binary + transitive
                    // mount dependencies in the script cache so subsequent
                    // runs skip LLVM while still invalidating on sibling edits.
                    if let Some(key) = aot_cache_key
                        && script_ctx.matches_entry(&input)
                        && let Some(deps) = script_cache_deps(&session, project.membership)
                    {
                        if let Err(e) = store_aot_binary(
                            key,
                            &executable,
                            script_ctx.source.len() as u64,
                            &deps,
                        ) {
                            ui::warn(&format!("AOT cache store failed: {e}"));
                        }
                    }
                    drop(_source_snapshots);

                    if !is_script || ui::is_verbose() {
                        ui::status("Running", &format!("`{}`", executable.display()));
                    }

                    clock.finish(RunRoute::CompiledAot)?;
                    exec_native_binary(&executable, &args, !is_temp_script)?;
                }
                Err(aot_err) => {
                    drop(_source_snapshots);
                    // Tier 1 is an explicit execution request. Reporting an
                    // interpreter success here would conceal a broken native
                    // build and execute the program under a different tier.
                    return Err(CliError::CompilationFailed(aot_err.to_string()));
                }
            }
        }
    }

    Ok(())
}

/// Owned tempfile that auto-removes its path on drop. The script
/// runner threads the path through the on-disk script pipeline so
/// inline `-e` and stdin invocations get the same parser, permission
/// model, and exit-code semantics as a real script file. Drop must
/// fire AFTER the runner returns; callers hold the value across the
/// run and let it drop at the natural scope boundary.
pub struct ScriptTempFile {
    path: std::path::PathBuf,
}

impl ScriptTempFile {
    /// Path to the temporary `.vr` file. Lives until `Drop`.
    pub fn path(&self) -> &std::path::Path {
        &self.path
    }
}

impl Drop for ScriptTempFile {
    fn drop(&mut self) {
        // Best-effort cleanup. A leftover temp on a panicking exit
        // is harmless — the OS will reclaim it on next reboot, and
        // the unique filename prevents collisions.
        let _ = std::fs::remove_file(&self.path);
    }
}

/// Materialise a script source string as a temporary `.vr` file
/// rooted in `$TMPDIR`. The file always carries a shebang line at
/// byte 0 so the script-mode parser engages — callers don't need
/// to hand-shebang their inline expressions or stdin payloads.
///
/// `kind` is a short descriptor (`"eval"` / `"stdin"`) embedded in
/// the filename for diagnostic clarity. PID + nanosecond suffix
/// disambiguates concurrent invocations.
pub fn synthesize_script_temp(body: &str, kind: &str) -> std::io::Result<ScriptTempFile> {
    use std::io::Write;
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let path =
        std::env::temp_dir().join(format!("verum-{kind}-{}-{}.vr", std::process::id(), nanos));
    let mut f = std::fs::File::create(&path)?;
    if !body.starts_with("#!") {
        writeln!(f, "#!/usr/bin/env verum")?;
    }
    f.write_all(body.as_bytes())?;
    if !body.ends_with('\n') {
        writeln!(f)?;
    }
    drop(f);
    Ok(ScriptTempFile { path })
}

/// Quick content sniff: does the file at `path` look like a Verum
/// script? A script either starts with a `#!` shebang at byte 0
/// (BOM-tolerant) OR carries an inline `// /// script` frontmatter
/// block somewhere in its first ~4 KiB. Reading more than that is
/// rare and not worth the latency — frontmatter conventionally
/// appears immediately after the shebang.
fn is_script_shaped(path: &std::path::Path) -> bool {
    use std::fs::File;
    use std::io::Read;
    let mut f = match File::open(path) {
        Ok(f) => f,
        Err(_) => return false,
    };
    let mut buf = [0u8; 4096];
    let n = match f.read(&mut buf) {
        Ok(n) => n,
        Err(_) => return false,
    };
    has_script_header(&buf[..n])
}

/// Inspect a bounded prefix of the source used for this invocation. A
/// multibyte character split at the limit cannot hide a complete marker.
fn has_script_header(bytes: &[u8]) -> bool {
    let head = &bytes[..bytes.len().min(4096)];
    let head = head.strip_prefix(b"\xef\xbb\xbf").unwrap_or(head);
    head.starts_with(b"#!") || head.split(|b| *b == b'\n').any(|line| {
        line.trim_ascii_start().starts_with(b"// /// script")
    })
}

/// Compare the running compiler's version against a script's
/// frontmatter `verum = "<spec>"` constraint. Returns Ok on match
/// (or no constraint), Err with a human-actionable message on
/// mismatch or unparseable spec.
fn check_frontmatter_version(fm: &crate::script::frontmatter::Frontmatter) -> Result<(), CliError> {
    let Some(spec) = fm.verum.as_deref() else {
        return Ok(());
    };
    let req = match semver::VersionReq::parse(spec) {
        Ok(r) => r,
        Err(e) => {
            return Err(CliError::InvalidArgument(format!(
                "script frontmatter `verum = {spec:?}` is not a valid semver constraint: {e}"
            )));
        }
    };
    let cur_str = env!("CARGO_PKG_VERSION");
    let cur = semver::Version::parse(cur_str).map_err(|e| {
        CliError::Custom(format!(
            "internal: compiler version {cur_str:?} is not valid semver: {e}"
        ))
    })?;
    if !req.matches(&cur) {
        return Err(CliError::InvalidArgument(format!(
            "script requires `verum {spec}` but running compiler is {cur_str}.\n\
             help: install a matching toolchain or relax the script's `verum` field."
        )));
    }
    Ok(())
}

/// Bind to the compiler's actual disk reads, excluding the independently
/// supplied entry snapshot and virtual sources. A physical source that has
/// disappeared cannot be downgraded to a virtual source at publication.
pub(super) fn script_cache_deps(
    session: &Session,
    membership: blake3::Hash,
) -> Option<List<crate::script::cache::CacheDep>> {
    use crate::script::cache::{CacheDep, dep_hash};

    // No bytecode path can faithfully replay compile-time diagnostics.
    if session.has_errors() || !session.diagnostics().is_empty() {
        return None;
    }
    let mut deps = List::new();
    for src in session.script_dependencies(membership)? {
        let path = src.path.as_ref()?;
        // Store exactly the lossless name retained at admission. Never
        // substitute a replacement symlink target for an observed source.
        if path.canonicalize().ok()?.as_path() != path.as_path() || !path.is_file() {
            return None;
        }
        let bytes = src.source.as_bytes();
        deps.push(CacheDep::Source {
            path: path.to_str()?.to_owned(),
            len: bytes.len() as u64,
            hash: dep_hash(bytes),
        });
    }

    for (path, state) in session.script_path_observations()? {
        deps.push(CacheDep::Lookup { path: path.to_str()?.into(), state });
    }

    // Stable order — `meta.toml` is read by humans and compared as text
    // by the cache tests.
    deps.sort();
    deps.dedup();

    if std::env::var_os("VERUM_TRACE_SCRIPT_DEPS").is_some() {
        eprintln!(
            "[script-deps] {} recorded for {}",
            deps.len(),
            session.options().input.display()
        );
        for d in &deps {
            eprintln!("[script-deps]   {}", d.path());
        }
    }

    Some(deps)
}

/// Register the exact bytes used for this invocation before phase_load_source.
/// The session's source registry then satisfies parser and diagnostic requests.
fn register_script_source(
    session: &mut Session,
    ctx: &ScriptContext,
    project: &ScriptProjectInputs,
) -> Result<verum_ast::FileId, CliError> {
    let source = std::str::from_utf8(&ctx.source)
        .map_err(|error| CliError::Custom(format!("Script source is not UTF-8: {error}")))?;
    session
        .load_entry_snapshot(source, &ctx.source_path, project)
        .map_err(|error| CliError::Custom(format!("Load script snapshot: {error}")))
}

/// Validate cached bytecode before dependency resolution. Only cold runs
/// need the compiler, while project hits still parse their entry declaration.
fn run_script_interpreted(
    run: FileRun,
    args: List<Text>,
    observation: &RunObservation,
    permission_flags: PermissionFlags,
    runtime_report: Option<crate::runtime_diagnostics::ReportRequest>,
) -> Result<(), CliError> {
    use crate::script::cache::ScriptCache;
    use verum_compiler::compilation_metrics::invocation::mark;

    let clock = observation.start_at(run.started_at);
    let FileRun {
        mut options,
        ctx,
        project,
        in_memory,
        ..
    } = run;
    let entry = options.input.clone();
    let input = entry.as_path();
    // Adjacent honesty (same finding): VERUM_CORE_PATH does NOT drive
    // `verum run` — the embedded archive stays authoritative unless
    // VERUM_STDLIB_PATH points at a core/ SOURCE tree. Say so instead of
    // letting a corrupt-core control run green.
    if std::env::var_os("VERUM_CORE_PATH").is_some()
        && std::env::var_os("VERUM_STDLIB_PATH").is_none()
    {
        ui::warn(
            "VERUM_CORE_PATH is inert for `verum run` (embedded stdlib stays              authoritative); use VERUM_STDLIB_PATH=<core dir> to override",
        );
    }
    let mut runtime_report = runtime_report
        .map(|request| request.open(&ctx.source))
        .transpose()?;
    options.runtime_diagnostics = runtime_report.is_some();

    // Install the context's explicit policy, including empty grants.
    //    Sources with neither permission declarations nor flags keep the legacy
    //    unrestricted mode.
    let script_header = script_header(&ctx);
    let permission_policy = build_script_permission_policy(&ctx);
    let explicit_perm_cli = !permission_flags.allow.is_empty()
        || permission_flags.allow_all
        || permission_flags.deny_all;
    if permission_policy.is_some() && (explicit_perm_cli || !script_header || ui::is_verbose()) {
        ui::status(
            "Permissions",
            &format!("{} grants installed", ctx.permissions.len()),
        );
    }

    // Persistent VBC cache lookup BEFORE network/git dependency resolution!
    //    On a warm hit (whose transitive CacheDep hashes all still match),
    //    skip registry HTTP / git checkout and lockfile writes completely.
    //    Ephemeral `-e` / stdin temp files bypass the on-disk cache so they
    //    never pollute `~/.verum/script-cache/` with single-use entries.
    let is_temp_script = project.is_virtual() || is_ephemeral_temp_script(input);
    let cache: Option<ScriptCache> = if is_temp_script {
        None
    } else {
        ScriptCache::at_default().ok()
    };

    mark("lookup_begin");
    let cached = if let Some(cache) = cache.as_ref() {
        let entry = ctx.cache_lookup(cache);
        mark("lookup_end");
        validated_cached_image(entry)
    } else {
        mark("lookup_skipped");
        None
    };
    mark("admission_end");

    // Only resolve frontmatter dependencies on a cache MISS.
    let mut script_cog_resolver: Option<verum_modules::cog_resolver::CogResolver> = None;
    let mut _source_snapshots = Vec::new();
    if cached.is_none()
        && let Some(fm) = ctx.frontmatter.as_ref()
        && !fm.dependencies.is_empty()
    {
        let resolved = resolve_script_dependencies(fm, input)?;
        if !in_memory && !is_temp_script {
            persist_script_lockfile(&ctx, input, &resolved.locked)?;
        }
        script_cog_resolver = Some(resolved.resolver);
        _source_snapshots = resolved.sources;
    }

    let mut session = Session::new(options);
    session.set_jit_reporting(observation.timings);
    // Both compilation and CBGR source locations use the snapshot that determined
    // the permissions and cache identity, including when running cached bytecode.
    let check_entry = project.requires_entry_check();
    let project_file = if cached.is_none() || runtime_report.is_some() || check_entry {
        let file = register_script_source(&mut session, &ctx, &project)?;
        check_entry.then_some(file)
    } else {
        None
    };
    if let Some(policy) = permission_policy {
        session.set_script_permission_policy(policy);
    }
    if let Some(resolver) = script_cog_resolver {
        session.set_cog_resolver(resolver);
    }
    let quiet_script_banner = in_memory || is_temp_script || script_header;
    if let Some(module) = cached {
        if !quiet_script_banner || ui::is_verbose() {
            ui::status("Running", &format!("{} (cached VBC)", input.display()));
        }
        let (exit_code, jit) = execute_cached_vbc(
            session, args, module, project_file, observation.timings, runtime_report,
        )?;
        finish_vm_observation(clock, RunRoute::CachedVbc, jit)?;
        mark("cached_return");
        drop(_source_snapshots);
        if let Some(code) = exit_code {
            mark("script_exit");
            std::process::exit(code);
        }
        return Ok(());
    }
    if !quiet_script_banner || ui::is_verbose() {
        ui::status("Running", &format!("{} (interpreter)", input.display()));
    }
    crate::error::ensure_runtime_prepared()?;
    let result = {
        let mut pipeline = CompilationPipeline::new(&mut session);
        pipeline.run_interpreter(args)
    };
    let jit = finish_vm_result(&session, result, runtime_report.as_mut())?;
    finish_vm_observation(clock, RunRoute::Interpreter, jit)?;
    mark("compiled_return");

    if observation.timings {
        print_phase_timings(&session);
    }

    // The cache compresses the whole artifact once, including code and tables.
    // A failed write is diagnostic only. User code has already run.
    mark("publication_begin");
    let cache_start = observation.start_instant();
    if let (Some(c), Some(mut vbc)) = (cache.as_ref(), session.take_compiled_vbc())
        && ctx.matches_entry(input)
        && let Some(deps) = script_cache_deps(&session, project.membership)
    {
        match verum_vbc::serialize::serialize_pruned_interpreter_cache(std::sync::Arc::make_mut(&mut vbc)) {
            Ok(bytes) => {
                let publish_start = observation.start_instant();
                if let Err(e) = ctx.cache_store(c, &bytes, deps.into()) {
                    ui::warn(&format!("script cache store failed: {e}"));
                }
                if let (Some(start), Some(publish)) = (cache_start, publish_start) {
                    eprintln!(
                        "  Script cache after execution: prepare {:.3} ms, publish and prune {:.3} ms",
                        publish.duration_since(start).as_secs_f64() * 1000.0,
                        publish.elapsed().as_secs_f64() * 1000.0,
                    );
                }
            }
            Err(e) => ui::warn(&format!("script VBC serialise failed: {e}")),
        }
    }

    mark("publication_end");
    // Translate the script's recorded exit code to process exit.
    //  The pipeline records via `Session::record_exit_code` instead
    //  of calling `process::exit` directly, so the cache-store step
    //  above runs first. `None` here means the script returned `()`
    //  or a non-numeric value — exit 0 by convention.
    drop(_source_snapshots);
    if let Some(code) = session.take_exit_code() {
        mark("script_exit");
        std::process::exit(code);
    }

    Ok(())
}

/// Run validated bytecode without creating a compilation pipeline for standalone scripts.
pub(super) fn validated_cached_image(
    entry: crate::script::cache::CacheResult<Option<crate::script::cache::CacheEntry>>,
) -> Option<verum_vbc::interpreter::InterpreterImage> {
    // Disk entries are not in-process compiler output. Validate hashes,
    // instruction revisions and references before skipping dependency
    // resolution. No execution error can turn into a second invocation.
    match entry {
        Ok(Some(entry)) => match verum_vbc::interpreter::InterpreterImage::decode_cache(&entry.vbc) {
            Ok(image) if image.module().header.flags.is_interpretable() => Some(image),
            Ok(_) => {
                ui::warn("cached VBC is not interpretable; recompiling");
                None
            }
            Err(error) => {
                // A single outdated cache writer can omit evidence from
                // thousands of declarations. Report the count and first cause.
                match &error {
                    verum_vbc::VbcError::MultipleErrors(errors) if !errors.is_empty() => {
                        ui::warn(&format!(
                            "cached VBC validation failed; recompiling ({} errors, first: {})",
                            errors.len(), errors[0]
                        ));
                    }
                    _ => ui::warn(&format!("cached VBC validation failed; recompiling: {error}")),
                }
                None
            }
        },
        Ok(None) => None,
        Err(error) => {
            ui::warn(&format!("script cache lookup failed: {error}"));
            None
        }
    }
}

/// Drain the two independent observations before an execution error can
/// discard the session. Successful runs print after the existing route timer.
pub(super) fn finish_vm_result(
    session: &Session,
    result: Result<()>,
    runtime_report: Option<&mut crate::runtime_diagnostics::ReportFile>,
) -> Result<Option<JitReport>, CliError> {
    let reported = runtime_report
        .map(|report| report.finish(session))
        .transpose();
    if let Err(error) = &reported {
        ui::warn(&format!("Runtime report: {error}"));
    }
    let jit = session.take_jit_report();
    if result.is_err() || reported.is_err() {
        print_jit_timing(jit);
    }
    result.map_err(|e| CliError::interpreter_failure(session, e))?;
    reported?;
    Ok(jit)
}

/// Keep the route timer ahead of serialization. A failed receipt write is a
/// CLI error and must not discard or reclassify the completed VM observation.
pub(super) fn finish_vm_observation(
    clock: crate::tier::RunClock<'_>,
    route: RunRoute,
    jit: Option<JitReport>,
) -> Result<(), CliError> {
    let receipt = clock.finish(route);
    print_jit_timing(jit);
    receipt
}

fn print_jit_timing(snapshot: Option<JitReport>) {
    use std::io::Write;
    if let Some(report) = snapshot
        && let Ok(json) = serde_json::to_string(&report)
    {
        let _ = writeln!(std::io::stderr().lock(), "  Baseline JIT {json}");
    }
}

pub(super) fn execute_cached_vbc(
    mut session: Session,
    args: List<Text>,
    mut image: verum_vbc::interpreter::InterpreterImage,
    project_file: Option<verum_ast::FileId>,
    timings: bool,
    mut runtime_report: Option<crate::runtime_diagnostics::ReportFile>,
) -> Result<(Option<i32>, Option<JitReport>), CliError> {
    // Deserialization already resolves external bands. Recreate the
    // remaining derived dispatch tables only after validation (T0737).
    verum_compiler::compilation_metrics::invocation::mark("dispatch_begin");
    image.prepare_dispatch();
    verum_compiler::compilation_metrics::invocation::mark("dispatch_ready");
    let result = session.run_compiled_vbc(image, args, project_file);
    let jit = finish_vm_result(&session, result, runtime_report.as_mut())?;
    if timings {
        print_phase_timings(&session);
    }
    Ok((session.take_exit_code(), jit))
}

/// Resolve a script's frontmatter dependencies into a populated
/// `CogResolver` ready to be installed on the run-time `Session`.
///
/// Three resolution kinds, all uniform from the resolver's POV
/// (`register_cog(name, version, root_path)`):
///
///  1. **Path-form** (`{ name = "foo", path = "./local-cogs/foo" }`):
///  resolved relative to the script's directory, canonicalised
///  so the script remains runnable from any cwd. No I/O beyond
///  `canonicalize`.
///  2. **Registry-form** (short `"json@1"` or long `{ name = "json",
///  version = "^1.0" }`): version constraint resolved via the
///  registry HTTP client (`get_metadata` for exact versions,
///  `get_latest_version` for bare names / range constraints
///  since the registry doesn't yet expose `list_versions`),
///  tarball retained in the cog cache (`<cache>/verum/cogs/
///  <name>/<version>/<name>-<version>.tar.gz`), verified and
///  materialized into an owned private snapshot. A cached archive
///  avoids downloading; stale or partial extracted trees are never used.
///  3. **Git-form** (`{ name = "x", git = "https://...", rev = "..." }`):
///  cloned into `<cache>/verum/git/<name>-<rev>/`, checked out
///  to the requested rev/branch/tag, registered with the
///  resolver. Cache hits skip the clone.
///
/// All three kinds emit a `LockedDep` for the script's lockfile
/// (`path+<dir>` / `registry+<url>` / `git+<url>#<sha>`) so a
/// `verum lockfile verify` can fail-closed on supply-chain drift.
///
/// Network errors during registry/git resolution surface as
/// `CliError` (the script run aborts) rather than warn-and-continue —
/// silently dropping a declared dependency would let
/// `mount foo.client.Response` "succeed" with an empty cog and the
/// resulting `unbound symbol` errors at use site would mislead the
/// user.
struct ResolvedDeps {
    resolver: verum_modules::cog_resolver::CogResolver,
    locked: Vec<crate::script::lockfile::LockedDep>,
    sources: Vec<crate::registry::cache_manager::SourceSnapshot>,
}

fn resolve_script_dependencies(
    fm: &crate::script::frontmatter::Frontmatter,
    script_path: &std::path::Path,
) -> Result<ResolvedDeps, CliError> {
    use crate::script::frontmatter::DepSpec;
    use crate::script::lockfile::LockedDep;
    let mut resolver = verum_modules::cog_resolver::CogResolver::new();
    let mut locked: Vec<LockedDep> = Vec::new();
    let mut sources = Vec::new();
    let script_dir = script_path
        .parent()
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| std::path::PathBuf::from("."));

    let mut path_count = 0usize;
    let mut registry_count = 0usize;
    let mut git_count = 0usize;
    for dep in &fm.dependencies {
        match dep {
            DepSpec::Long(long) if long.path.is_some() => {
                let raw_path = long.path.as_deref().unwrap();
                let resolved = if std::path::Path::new(raw_path).is_absolute() {
                    std::path::PathBuf::from(raw_path)
                } else {
                    script_dir.join(raw_path)
                };
                let canonical = resolved.canonicalize().map_err(|e| {
                    CliError::Custom(format!(
                        "script dependency `{}`: cannot resolve path `{}`: {e}",
                        long.name,
                        resolved.display()
                    ))
                })?;
                let version = long.version.clone().unwrap_or_else(|| "0.0.0".to_string());
                let integrity = compute_path_cog_integrity(&canonical);
                resolver.register_cog(long.name.as_str(), version.as_str(), canonical.clone());
                locked.push(LockedDep {
                    name: long.name.clone(),
                    version,
                    source: format!("path+{}", canonical.display()),
                    integrity,
                });
                path_count += 1;
            }
            DepSpec::Long(long) if long.git.is_some() => {
                let entry = resolve_git_dep(long)?;
                resolver.register_cog(
                    long.name.as_str(),
                    entry.version.as_str(),
                    entry.root.clone(),
                );
                locked.push(entry.locked);
                git_count += 1;
            }
            DepSpec::Long(long) => {
                let entry = resolve_registry_dep(long.name.as_str(), long.version.as_deref())?;
                register_resolved_cog(
                    &mut resolver,
                    long.name.as_str(),
                    entry.version.as_str(),
                    &entry,
                );
                locked.push(entry.locked);
                sources.extend(entry.source);
                registry_count += 1;
            }
            DepSpec::Short(spec) => {
                let (name, version_req) = parse_short_dep(spec).ok_or_else(|| {
                    CliError::Custom(format!(
                        "script dependency `{spec}`: malformed short-form (expected `name` or `name@version`)"
                    ))
                })?;
                let entry = resolve_registry_dep(name.as_str(), version_req.as_deref())?;
                register_resolved_cog(
                    &mut resolver,
                    name.as_str(),
                    entry.version.as_str(),
                    &entry,
                );
                locked.push(entry.locked);
                sources.extend(entry.source);
                registry_count += 1;
            }
        }
    }

    if path_count > 0 {
        ui::status(
            "Dependencies",
            &format!("{path_count} path-cog(s) registered"),
        );
    }
    if registry_count > 0 {
        ui::status(
            "Dependencies",
            &format!("{registry_count} registry-cog(s) registered"),
        );
    }
    if git_count > 0 {
        ui::status(
            "Dependencies",
            &format!("{git_count} git-cog(s) registered"),
        );
    }
    Ok(ResolvedDeps { resolver, locked, sources })
}

/// Resolved registry/git dependency: extracted root + lockfile entry.
struct ResolvedDepEntry {
    root: std::path::PathBuf,
    version: String,
    locked: crate::script::lockfile::LockedDep,
    source: Option<crate::registry::cache_manager::SourceSnapshot>,
}

/// Parse a short-form dep spec `"name@version"` or `"name"` into
/// `(name, Option<version_req>)`. Returns `None` on malformed input.
fn parse_short_dep(spec: &str) -> Option<(String, Option<String>)> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return None;
    }
    match trimmed.split_once('@') {
        Some((name, ver)) => {
            let n = name.trim();
            let v = ver.trim();
            if n.is_empty() || v.is_empty() {
                None
            } else {
                Some((n.to_string(), Some(v.to_string())))
            }
        }
        None => Some((trimmed.to_string(), None)),
    }
}

/// Resolve a registry-form dependency: pick the concrete version,
/// verify the cached archive and own its complete private source snapshot.
fn resolve_registry_dep(
    name: &str,
    version_req: Option<&str>,
) -> Result<ResolvedDepEntry, CliError> {
    let client = crate::registry::RegistryClient::from_manifest()?;
    let cache_dir = crate::registry::cache_dir()?;
    resolve_registry_dep_with(name, version_req, &client, &cache_dir)
}

fn resolve_registry_dep_with(
    name: &str,
    version_req: Option<&str>,
    client: &crate::registry::RegistryClient,
    cache_dir: &std::path::Path,
) -> Result<ResolvedDepEntry, CliError> {
    use crate::registry::{cache_manager::CacheManager, vbca_fetcher};
    if !crate::config::is_valid_cog_name(name) {
        return Err(CliError::Registry("Invalid registry dependency name".into()));
    }
    let requirement = version_req.map(semver::VersionReq::parse).transpose()?;
    let cache_manager = CacheManager::new(cache_dir.to_owned())?;

    // Version resolution. The registry doesn't expose a
    // `list_versions` endpoint yet, so:
    //  - No constraint → `get_latest_version`.
    //  - Pure-numeric `"1.4.0"` (parses as `semver::Version`) → as-is.
    //  - Range `"^1.0"`, `">=2.0"` → fall back to `get_latest_version`
    //  and pin the resolved version in the lockfile (subsequent
    //  runs hit a stable target regardless of registry drift).
    let version: String = match version_req {
        None => client.get_latest_version(name)?.as_str().to_string(),
        Some(req) => {
            if is_exact_version(req) {
                req.to_string()
            } else {
                client.get_latest_version(name)?.as_str().to_string()
            }
        }
    };
    let parsed_version = semver::Version::parse(&version)?;
    if requirement.is_some_and(|req| !req.matches(&parsed_version)) {
        return Err(CliError::Registry(format!(
            "Registry version {version} does not satisfy the requirement for {name}"
        )));
    }

    // Phase 14: VBCA fast-path. When the registry exposes a
    // precompiled `.vbca` for `(name, version, compiler-version)`,
    // download it and skip the source-extraction round-trip
    // entirely. The fetcher is opt-in via `VERUM_PREFER_VBCA=1`
    // until the registry's build worker (Phase 13) ships and starts
    // emitting artefacts; with the gate off the call short-circuits
    // to None and the legacy source path runs unchanged. When the
    // gate is on AND the registry has a `.vbca`, we get the binary
    // artefact in one HTTP round-trip, write it to
    // `~/.verum/cogs/<name>/<version>/<name>-<version>-verum-<compiler>.vbca`,
    // and return its path as the cog root. The CogResolver-side
    // dispatcher (`register_cog_vbca`) keys downstream pipeline
    // selection on this artefact-kind tag.
    if let Some(vbca_path) = vbca_fetcher::try_resolve_registry_vbca(
        &cache_dir,
        client.base_url(),
        name,
        &version,
    ) {
        let integrity = compute_vbca_integrity(&vbca_path);
        let locked = crate::script::lockfile::LockedDep {
            name: name.to_string(),
            version: version.clone(),
            source: format!("registry-vbca+{}", client.base_url()),
            integrity,
        };
        return Ok(ResolvedDepEntry {
            root: vbca_path,
            version,
            locked,
            source: None,
        });
    }

    let metadata = client.get_metadata(name, &version)?;
    if metadata.name.as_str() != name || metadata.version.as_str() != version {
        return Err(CliError::Registry(format!(
            "Registry metadata does not match {name} {version}"
        )));
    }
    let url = client.download_url(name, &version);
    cache_manager.get_or_download(name, &version, url.as_str(), metadata.checksum.as_str())?;
    let source = cache_manager.materialize_source(name, &version, metadata.checksum.as_str())?;
    let root = source.path().to_path_buf();
    let integrity = format!("sha256-source-{}", source.checksum());
    let locked = crate::script::lockfile::LockedDep {
        name: name.to_string(),
        version: version.clone(),
        source: format!("registry+{}", client.base_url()),
        integrity,
    };
    Ok(ResolvedDepEntry {
        root,
        version,
        locked,
        source: Some(source),
    })
}

/// Dispatch the right `CogResolver::register_*` call based on the
/// resolved artefact kind — VBCA artefacts (single `.vbca` file
/// path) go through `register_cog_vbca`; source artefacts (extracted
/// directory of `.vr` files) go through `register_cog`. The
/// downstream pipeline checks `CogLocation.artifact_kind` to decide
/// between source codegen and `VbcLinker::add_archive`.
fn register_resolved_cog(
    resolver: &mut verum_modules::cog_resolver::CogResolver,
    name: &str,
    version: &str,
    entry: &ResolvedDepEntry,
) {
    let is_vbca = entry.locked.source.starts_with("registry-vbca+")
        || entry
            .root
            .extension()
            .and_then(|e| e.to_str())
            .map(|s| s.eq_ignore_ascii_case("vbca"))
            .unwrap_or(false);
    if is_vbca {
        resolver.register_cog_vbca(name, version, entry.root.clone());
    } else {
        resolver.register_cog(name, version, entry.root.clone());
    }
}

/// Compute the integrity hash for a VBCA cog artefact — single
/// file blake3, distinct from the directory-walk hash used for
/// source-tarball cogs (`compute_path_cog_integrity`).
fn compute_vbca_integrity(vbca_path: &std::path::Path) -> String {
    use std::io::Read;
    let mut hasher = blake3::Hasher::new();
    if let Ok(mut f) = std::fs::File::open(vbca_path) {
        let mut buf = [0u8; 64 * 1024];
        while let Ok(n) = f.read(&mut buf) {
            if n == 0 {
                break;
            }
            hasher.update(&buf[..n]);
        }
    }
    format!("blake3-vbca-{}", hasher.finalize().to_hex())
}

/// Resolve a git-form dependency: clone into the git cache (skip if
/// already cloned), checkout to the requested rev/branch/tag, return
/// the source root + lockfile entry.
fn resolve_git_dep(
    long: &crate::script::frontmatter::DepLong,
) -> Result<ResolvedDepEntry, CliError> {
    let url = long.git.as_deref().ok_or_else(|| {
        CliError::Custom(format!(
            "git dependency `{}` missing `git = ...` URL",
            long.name
        ))
    })?;
    let pin = long
        .rev
        .as_deref()
        .or(long.tag.as_deref())
        .or(long.branch.as_deref())
        .unwrap_or("HEAD");
    let safe_pin = sanitize_git_pin(pin);
    let dest = crate::registry::git_dir()?.join(format!("{}-{}", long.name, safe_pin));

    if !dest.join(".git").exists() {
        std::fs::create_dir_all(&dest)?;
        let status = std::process::Command::new("git")
            .arg("clone")
            .arg("--quiet")
            .arg(url)
            .arg(&dest)
            .status()
            .map_err(|e| {
                CliError::Custom(format!(
                    "git dep `{}`: spawn `git clone` failed: {e}",
                    long.name
                ))
            })?;
        if !status.success() {
            return Err(CliError::Custom(format!(
                "git dep `{}`: `git clone {}` failed (exit {})",
                long.name,
                url,
                status.code().unwrap_or(-1),
            )));
        }
    }

    let status = std::process::Command::new("git")
        .arg("-C")
        .arg(&dest)
        .arg("checkout")
        .arg("--quiet")
        .arg(pin)
        .status()
        .map_err(|e| {
            CliError::Custom(format!(
                "git dep `{}`: spawn `git checkout` failed: {e}",
                long.name
            ))
        })?;
    if !status.success() {
        return Err(CliError::Custom(format!(
            "git dep `{}`: `git checkout {}` failed (exit {})",
            long.name,
            pin,
            status.code().unwrap_or(-1),
        )));
    }

    let sha_out = std::process::Command::new("git")
        .arg("-C")
        .arg(&dest)
        .arg("rev-parse")
        .arg("HEAD")
        .output()
        .map_err(|e| {
            CliError::Custom(format!(
                "git dep `{}`: spawn `git rev-parse` failed: {e}",
                long.name
            ))
        })?;
    let sha = String::from_utf8_lossy(&sha_out.stdout).trim().to_string();
    let version = long.version.clone().unwrap_or_else(|| sha.clone());

    let integrity = compute_path_cog_integrity(&dest);
    let locked = crate::script::lockfile::LockedDep {
        name: long.name.clone(),
        version: version.clone(),
        source: format!("git+{}#{}", url, sha),
        integrity,
    };
    Ok(ResolvedDepEntry {
        root: dest,
        version,
        locked,
        source: None,
    })
}

/// Heuristic: a version string is "exact" when it parses as a bare
/// `semver::Version` (no operator prefix like `^`, `~`, `>=`). Used
/// to decide whether `get_metadata` (exact) vs `get_latest_version`
/// (range) is the right registry call.
fn is_exact_version(req: &str) -> bool {
    semver::Version::parse(req).is_ok()
}

/// Sanitize a git rev/branch/tag identifier into a filesystem-safe
/// directory-name fragment. Rev SHAs are already safe; branch / tag
/// names with `/` or other non-portable chars get replaced with `_`.
/// Truncated to 64 chars to keep cache-dir names manageable.
fn sanitize_git_pin(pin: &str) -> String {
    let cleaned: String = pin
        .chars()
        .map(|c| match c {
            'a'..='z' | 'A'..='Z' | '0'..='9' | '-' | '.' | '_' => c,
            _ => '_',
        })
        .collect();
    if cleaned.len() > 64 {
        cleaned[..64].to_string()
    } else {
        cleaned
    }
}

/// Persist (or verify+refresh) a script's resolved dependencies as
/// a sidecar `<script>.lock` next to the source.
///
/// **First run** (no lockfile present) → write a fresh lockfile
/// from `locked_deps`.
///
/// **Subsequent run** (lockfile exists) → call `verify_against` to
/// detect drift in `(source_hash, compiler_version)`. On stale,
/// rewrite. Always re-hash on every run so a deps swap (path
/// repointed, integrity changed) is reflected in the lockfile —
/// drift must be observable, not silent.
///
/// I/O failures are non-fatal: the script run is the contract;
/// the lockfile is reproducibility metadata. A read-only mount or
/// a permission glitch warns and continues.
fn persist_script_lockfile(
    ctx: &crate::script::context::ScriptContext,
    script_path: &std::path::Path,
    locked_deps: &[crate::script::lockfile::LockedDep],
) -> Result<(), CliError> {
    use crate::script::lockfile::ScriptLockfile;
    let path = ScriptLockfile::sidecar_path(script_path);
    let mut fresh = ctx.fresh_lockfile(locked_deps.to_vec());
    if let Err(e) = fresh.write_to(&path) {
        ui::warn(&format!("could not write lockfile {}: {e}", path.display()));
    }
    Ok(())
}

/// Hash a path-form cog's source tree into a stable integrity
/// digest for the lockfile. blake3 over a sorted catalogue of
/// `(relative_path, content_hash)` pairs — moving the cog dir or
/// touching whitespace inside any `.vr` file changes the digest;
/// ordering of `read_dir` results does not. Best-effort: I/O
/// errors collapse to an empty digest so a momentarily-unreadable
/// file doesn't fail the entire script run.
fn compute_path_cog_integrity(root: &std::path::Path) -> String {
    let mut entries: Vec<(String, [u8; 32])> = Vec::new();
    fn walk(dir: &std::path::Path, root: &std::path::Path, out: &mut Vec<(String, [u8; 32])>) {
        let Ok(rd) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in rd.flatten() {
            let path = entry.path();
            if path.is_dir() {
                walk(&path, root, out);
            } else if path.extension().is_some_and(|e| e == "vr") {
                let rel = path
                    .strip_prefix(root)
                    .map(|p| p.display().to_string())
                    .unwrap_or_else(|_| path.display().to_string());
                if let Ok(bytes) = std::fs::read(&path) {
                    let mut h = [0u8; 32];
                    h.copy_from_slice(blake3::hash(&bytes).as_bytes());
                    out.push((rel, h));
                }
            }
        }
    }
    walk(root, root, &mut entries);
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut hasher = blake3::Hasher::new();
    for (rel, h) in &entries {
        hasher.update(rel.as_bytes());
        hasher.update(h);
    }
    hasher.finalize().to_hex().to_string()
}

/// Sentinel target_id meaning "wildcard / coarse-mode check".
/// The FFI dispatch passes this when it doesn't have a structured
/// target value to hash; the policy treats it as "any grant of
/// the scope's matching kind allows". Once SCRIPT-5c-followup
/// extends the gate to extract real targets (path bytes for FS,
/// host:port for Net), only specific-target lookups will hit the
/// HashMap and this sentinel becomes the all-grant fallback.
const WILDCARD_TARGET_ID: u64 = 0;

/// Compute a stable u64 hash of a granted target string. Used at
/// policy build time to pre-populate the (scope, target_id) →
/// Allow HashMap; the runtime gate hashes the same string at the
/// call site and looks up the result.
///
/// blake3-32-bit truncated. Collisions over the script's grant
/// set are vanishingly improbable (≈2⁻³² for unrelated strings)
/// and would only over-grant — never under-grant — because the
/// HashMap stores explicit Allow entries and the default is Deny.
fn hash_grant_target(target: &str) -> u64 {
    let h = blake3::hash(target.as_bytes());
    let bytes = h.as_bytes();
    u64::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ])
}

/// Map a CLI permission kind to the runtime PermissionScope used
/// by the interpreter's `PermissionRouter`. Mirror of the inline
/// match in `build_script_permission_policy`'s closure — kept
/// separate so the policy builder and the lookup-key constructor
/// agree byte-for-byte on the mapping.
fn cli_kind_to_router_scopes(
    kind: crate::script::permissions::PermissionKind,
) -> &'static [verum_vbc::interpreter::permission::PermissionScope] {
    use crate::script::permissions::PermissionKind;
    use verum_vbc::interpreter::permission::PermissionScope;
    match kind {
        PermissionKind::Ffi => &[PermissionScope::Syscall],
        PermissionKind::FsRead => &[PermissionScope::FsRead, PermissionScope::FileSystem],
        PermissionKind::FsWrite => &[PermissionScope::FsWrite, PermissionScope::FileSystem],
        PermissionKind::Net => &[PermissionScope::Network],
        PermissionKind::Run => &[PermissionScope::Process],
        PermissionKind::Env => &[PermissionScope::EnvRead, PermissionScope::EnvWrite],
        PermissionKind::Time | PermissionKind::Random => &[PermissionScope::Time],
    }
}

/// Split an endpoint target (`host`, `host:port`, `[::1]:443`, `:port`) into
/// `(host, Option<port>)` for `PermissionRequest::Net`.
fn parse_net_endpoint(endpoint: &str) -> (&str, Option<u16>) {
    if let Some(port_str) = endpoint.strip_prefix(':') {
        return ("", port_str.parse::<u16>().ok());
    }
    if let Some((host, port_str)) = endpoint.rsplit_once(':')
        && let Ok(port) = port_str.parse::<u16>()
    {
        return (host.trim_start_matches('[').trim_end_matches(']'), Some(port));
    }
    (endpoint.trim_start_matches('[').trim_end_matches(']'), None)
}

/// Build a permission policy from a script's `ScriptContext`.
/// Returns `None` for scripts whose frontmatter does not declare a
/// `permissions = [...]` field — such scripts run unrestricted (the
/// router's default), preserving the legacy behaviour for the wide
/// existing surface that hasn't opted into sandboxing.
///
/// When the frontmatter DOES declare permissions, the returned
/// policy enforces deny-by-default coarse-grained gating: each
/// runtime check against a `PermissionScope` is granted iff the
/// script's `PermissionSet` carries at least one grant of the
/// matching `PermissionKind`. The mapping:
///
/// | Scope | Granted iff PermissionSet has any of |
/// |----------------|---------------------------------------------------------|
/// | `Syscall` | `ffi` |
/// | `FileSystem` | `fs:read`, `fs:write` |
/// | `Network` | `net` |
/// | `Process` | `run` |
/// | `Memory` | (always allowed — no script-level memory grants exist) |
/// | `Cryptography` | (always allowed — covered by language-level audits) |
/// | `Time` | `time`, `random` |
///
/// **Coarse-by-construction.** The current `PermissionAssert`
/// dispatch carries a u64 `target_id` that, for raw syscalls, is
/// the syscall NUMBER — not the path / host / etc. that a
/// fine-grained `permissions = ["fs:read=./data"]` grant would
/// authorise on. Fine-grained per-target enforcement requires
/// extending the codegen to hash the structured target value
/// (path bytes, host:port) at the call site; that work is tracked
/// separately. The current policy gives meaningful protection at
/// the kind level and is the natural insertion point for the
/// future per-target check.
/// Build the AOT-side counterpart of [`build_script_permission_policy`]:
/// the same `PermissionSet`, packaged as compile-time data the LLVM
/// lowerer can bake into the generated binary at every
/// `PermissionAssert` site.
///
/// `None` is returned only when ScriptContext selected legacy unrestricted
/// execution. Explicit empty grants install a policy in both execution tiers.
///
/// The mapping mirrors `build_script_permission_policy` exactly so
/// the two execution tiers agree on which scope/target combinations
/// are allowed:
///
/// * `Memory` and `Cryptography` go into `always_allow` (no script
///  permission kind maps to them today).
/// * Wildcard CLI-scope grants populate the `wildcards` set.
/// * Specific-target grants populate `specific` with the same
///  `(scope_tag, target_id)` pairs — `target_id` hashed via
///  `hash_grant_target` to match the runtime gate's input shape.
#[cfg(feature = "embedded-aot")]
fn build_aot_permission_policy(
    ctx: &crate::script::context::ScriptContext,
) -> Option<verum_codegen::llvm::AotPermissionPolicy> {
    use crate::script::permissions::PermissionScope as CliScope;
    use verum_codegen::llvm::AotPermissionPolicy;
    use verum_vbc::interpreter::permission::PermissionScope;

    let permissions = ctx.enforced_permissions()?;

    let mut policy = AotPermissionPolicy::default();

    // Memory and Cryptography have no script-level kinds; the
    // interpreter policy treats them as always allowed regardless of
    // declared grants. Mirror that here so AOT and interpreter agree
    // on every scope, not just the kinds the script wrote.
    policy
        .always_allow
        .insert(PermissionScope::Memory.to_wire_tag());
    policy
        .always_allow
        .insert(PermissionScope::Cryptography.to_wire_tag());

    for grant in iterate_grants(permissions) {
        for &scope in cli_kind_to_router_scopes(grant.kind) {
            let scope_tag = scope.to_wire_tag();
            match &grant.scope {
                CliScope::Any => {
                    policy.wildcards.insert(scope_tag);
                }
                CliScope::Targets(targets) => {
                    for t in targets {
                        policy.specific.insert((scope_tag, hash_grant_target(t)));
                    }
                }
            }
        }
    }

    Some(policy)
}

fn build_script_permission_policy(
    ctx: &crate::script::context::ScriptContext,
) -> Option<verum_compiler::session::ScriptPermissionPolicy> {
    use crate::script::permissions::{PermissionRequest, PermissionScope as CliScope};
    use std::collections::HashSet;
    use verum_compiler::session::ScriptPermissionPolicy;
    use verum_vbc::interpreter::permission::{PermissionDecision, PermissionScope};

    // Mode is resolved once by ScriptContext. An explicit empty grant set
    // installs a denying policy rather than restoring ambient authority.
    let permissions = ctx.enforced_permissions()?;

    // 1. Hash-keyed `(scope, target_id)` policy for raw syscalls and bytecode
    //    `PermissionAssert` checks.
    let mut allow_set: HashSet<(PermissionScope, u64)> = HashSet::new();
    for grant in iterate_grants(permissions) {
        for &scope in cli_kind_to_router_scopes(grant.kind) {
            match &grant.scope {
                CliScope::Any => {
                    allow_set.insert((scope, WILDCARD_TARGET_ID));
                }
                CliScope::Targets(targets) => {
                    for t in targets {
                        allow_set.insert((scope, hash_grant_target(t)));
                    }
                }
            }
        }
    }

    let hash_policy = move |scope: PermissionScope, target_id: u64| -> PermissionDecision {
        if allow_set.contains(&(scope, target_id))
            || allow_set.contains(&(scope, WILDCARD_TARGET_ID))
        {
            PermissionDecision::Allow
        } else {
            match scope {
                PermissionScope::Memory | PermissionScope::Cryptography => {
                    PermissionDecision::Allow
                }
                _ => PermissionDecision::Deny,
            }
        }
    };

    // 2. Structured string-target policy delegating directly to `PermissionSet`
    //    so path-prefix matching (with `..` normalization), read-vs-write fs
    //    separation, wildcard net subdomains (`*.example.com:443`), exact env
    //    keys, and exact process names all work identically to the documented
    //    permission grammar.
    let perm_set = permissions.clone();
    let target_policy = move |scope: PermissionScope, target: &str| -> PermissionDecision {
        let allowed = match scope {
            PermissionScope::FsRead => {
                perm_set.check(&PermissionRequest::FsRead(std::path::Path::new(target))).is_ok()
            }
            PermissionScope::FsWrite => {
                perm_set.check(&PermissionRequest::FsWrite(std::path::Path::new(target))).is_ok()
            }
            PermissionScope::FileSystem => {
                let p = std::path::Path::new(target);
                perm_set.check(&PermissionRequest::FsRead(p)).is_ok()
                    || perm_set.check(&PermissionRequest::FsWrite(p)).is_ok()
            }
            PermissionScope::Network => {
                let (host, port) = parse_net_endpoint(target);
                perm_set.check(&PermissionRequest::Net { host, port }).is_ok()
            }
            PermissionScope::EnvRead | PermissionScope::EnvWrite => {
                perm_set.check(&PermissionRequest::Env(target)).is_ok()
            }
            PermissionScope::Process => perm_set.check(&PermissionRequest::Run(target)).is_ok(),
            PermissionScope::Syscall => perm_set.check(&PermissionRequest::Ffi(target)).is_ok(),
            PermissionScope::Time => {
                perm_set.check(&PermissionRequest::Time).is_ok()
                    || perm_set.check(&PermissionRequest::Random).is_ok()
            }
            PermissionScope::Memory | PermissionScope::Cryptography => true,
        };
        if allowed {
            PermissionDecision::Allow
        } else {
            PermissionDecision::Deny
        }
    };

    Some(ScriptPermissionPolicy::with_target(
        Box::new(hash_policy),
        Box::new(target_policy),
    ))
}

/// Walk every grant in a `PermissionSet`. The set's API exposes
/// `grants_of(kind)` per-kind iteration — this helper merges all
/// kinds into a single sequence so the policy builder doesn't
/// have to enumerate kinds explicitly. Mirrors the canonical
/// kind list from `script::permissions::PermissionKind`.
fn iterate_grants<'a>(
    set: &'a crate::script::permissions::PermissionSet,
) -> impl Iterator<Item = &'a crate::script::permissions::Permission> {
    use crate::script::permissions::PermissionKind;
    [
        PermissionKind::FsRead,
        PermissionKind::FsWrite,
        PermissionKind::Net,
        PermissionKind::Env,
        PermissionKind::Run,
        PermissionKind::Ffi,
        PermissionKind::Time,
        PermissionKind::Random,
    ]
    .into_iter()
    .flat_map(move |k| set.grants_of(k))
}

const AOT_CACHE_SCHEMA_VERSION: u32 = 2;

#[derive(Debug, serde::Serialize, serde::Deserialize)]
struct AotCacheMeta {
    schema_version: u32,
    source_len: u64,
    #[serde(default)]
    deps: Vec<crate::script::cache::CacheDep>,
}

fn is_ephemeral_temp_script(path: &std::path::Path) -> bool {
    let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
        return false;
    };
    (name.starts_with("verum-eval-") || name.starts_with("verum-stdin-"))
        && path.parent().is_some_and(|p| p == std::env::temp_dir())
}

enum ScriptCacheInput {
    Native,
    Interpreted { in_memory: bool, script_mode: bool },
}

/// AOT preflight, native compilation and interpretation must bind the same
/// effective settings. ScriptContext adds the source, toolchain and grants.
fn script_context_options(
    options: &CompilerOptions,
    canonical: &std::path::Path,
    permissions: &crate::script::permission_flags::PermissionFlags,
    kind: ScriptCacheInput,
) -> Result<crate::script::context::ScriptContextOptions, CliError> {
    let strategy = match options.verify_strategy {
        VerifyStrategy::Proof => "proof",
        VerifyStrategy::Thorough => "thorough",
        VerifyStrategy::Certified => "certified",
    };
    let mut extra_cache_flags = vec![
        format!("verify={}", options.verify_mode.as_str()),
        format!("strategy={strategy}"),
        format!("opt={}", options.optimization_level),
        format!("features={}", options.language_features.cache_digest()?),
        format!("target={}", std::env::consts::ARCH),
        format!("os={}", std::env::consts::OS),
    ];
    let origin = match kind {
        ScriptCacheInput::Native => {
            extra_cache_flags.push("aot=1".to_owned());
            if let Some(profile) = options.build_profile {
                extra_cache_flags.push(format!("link-profile={}", profile.name()));
            }
            "file"
        }
        ScriptCacheInput::Interpreted { in_memory, script_mode } => {
            extra_cache_flags.push(format!("script_mode={script_mode}"));
            if in_memory { "stdin" } else { "file" }
        }
    };

    // Byte-identical files can select different project declarations and
    // different sibling bodies, including after a rename.
    extra_cache_flags.push(format!(
        "{origin}-entry={}",
        hex::encode(canonical.as_os_str().as_encoded_bytes())
    ));
    Ok(crate::script::context::ScriptContextOptions {
        flags: permissions.clone(),
        compiler_version: env!("CARGO_PKG_VERSION").to_owned(),
        extra_cache_flags,
    })
}

/// Resolve the AOT script-binary cache root: `~/.verum/script-aot-cache/`.
/// Cross-platform via `dirs::home_dir()`.
fn aot_cache_root() -> Option<std::path::PathBuf> {
    let home = dirs::home_dir()?;
    Some(home.join(".verum").join("script-aot-cache"))
}

/// Look up a previously-compiled AOT binary for the given cache key, verifying
/// `source_len` and every recorded transitive mount dependency so edits to
/// sibling `.vr` modules invalidate the cached binary cleanly.
fn lookup_aot_binary(
    key: crate::script::cache::CacheKey,
    expected_source_len: u64,
) -> Option<std::path::PathBuf> {
    let root = aot_cache_root()?;
    let entry = root.join(key.to_hex());
    let bin_name = if cfg!(windows) {
        "binary.exe"
    } else {
        "binary"
    };
    let bin = entry.join(bin_name);
    let meta_path = entry.join("meta.toml");
    if !bin.is_file() || !meta_path.is_file() {
        return None;
    }
    let meta_text = std::fs::read_to_string(&meta_path).ok()?;
    let meta: AotCacheMeta = toml::from_str(&meta_text).ok()?;
    if meta.schema_version != AOT_CACHE_SCHEMA_VERSION || meta.source_len != expected_source_len {
        return None;
    }
    if !meta.deps.iter().all(crate::script::cache::CacheDep::matches_disk) {
        return None;
    }
    Some(bin)
}

/// Persist a freshly-compiled AOT binary and its transitive dependency
/// metadata into the cache atomically via rename.
fn store_aot_binary(
    key: crate::script::cache::CacheKey,
    src_binary: &std::path::Path,
    source_len: u64,
    deps: &[crate::script::cache::CacheDep],
) -> std::io::Result<()> {
    let root = aot_cache_root()
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::NotFound, "home dir unavailable"))?;
    let entry = root.join(key.to_hex());
    std::fs::create_dir_all(&entry)?;
    let bin_name = if cfg!(windows) {
        "binary.exe"
    } else {
        "binary"
    };
    let final_path = entry.join(bin_name);
    let tmp_path = entry.join(format!("{}.tmp-{}", bin_name, std::process::id()));
    std::fs::copy(src_binary, &tmp_path)?;
    // Preserve the executable bit on Unix so the cached binary can
    // be exec'd directly without a chmod step on every lookup.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mut perms = std::fs::metadata(&tmp_path)?.permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&tmp_path, perms)?;
    }
    std::fs::rename(&tmp_path, &final_path)?;

    let meta = AotCacheMeta {
        schema_version: AOT_CACHE_SCHEMA_VERSION,
        source_len,
        deps: deps.to_vec(),
    };
    let meta_text = toml::to_string(&meta)
        .map_err(|e| std::io::Error::other(format!("serialize aot meta: {e}")))?;
    let meta_final = entry.join("meta.toml");
    let meta_tmp = entry.join(format!("meta.toml.tmp-{}", std::process::id()));
    std::fs::write(&meta_tmp, meta_text)?;
    std::fs::rename(&meta_tmp, &meta_final)?;
    Ok(())
}

/// Exec a native AOT binary with the script's args, propagating its exit
/// code (and `128 + signal` on Unix signal termination).
///
/// When `replace_process` is true on Unix (and no caller-side Drop cleanup
/// remains), replaces the `verum` process directly via `execve` for zero
/// wrapper overhead and native signal semantics.
fn exec_native_binary(
    binary: &std::path::Path,
    args: &List<Text>,
    replace_process: bool,
) -> Result<(), CliError> {
    let args_str: Vec<&str> = args.iter().map(|s| s.as_str()).collect();
    #[cfg(unix)]
    if replace_process {
        use std::os::unix::process::CommandExt;
        let err = std::process::Command::new(binary).args(&args_str).exec();
        return Err(CliError::RuntimeError(format!(
            "Failed to exec AOT binary {}: {}",
            binary.display(),
            err
        )));
    }
    let _ = replace_process;
    let status = std::process::Command::new(binary)
        .args(&args_str)
        .status()
        .map_err(|e| {
            CliError::RuntimeError(format!(
                "Failed to run AOT binary {}: {}",
                binary.display(),
                e
            ))
        })?;
    if !status.success() {
        #[cfg(unix)]
        let exit_code = {
            use std::os::unix::process::ExitStatusExt;
            status
                .code()
                .or_else(|| status.signal().map(|sig| 128 + sig))
                .unwrap_or(1)
        };
        #[cfg(not(unix))]
        let exit_code = status.code().unwrap_or(1);
        std::process::exit(exit_code);
    }
    Ok(())
}

/// Print compilation phase timings from session metrics
fn print_phase_timings(session: &Session) {
    let phases = session.get_phase_timings();
    if phases.is_empty() {
        return;
    }

    eprintln!("\n  Compilation Timings:");
    eprintln!("  ────────────────────────────────────");

    let mut total = std::time::Duration::ZERO;
    for (name, duration) in &phases {
        total += *duration;
        eprintln!(
            "  {:<19}{:>8.1}ms",
            format!("{}:", name),
            duration.as_secs_f64() * 1000.0
        );
    }

    eprintln!("  ────────────────────────────────────");
    eprintln!("  {:<19}{:>8.1}ms", "Total:", total.as_secs_f64() * 1000.0);
    eprintln!();
}

/// Verify refinement types in single file
/// Verify a single `.vr` file directly (requires `embedded-verify`).
#[cfg(feature = "embedded-verify")]
pub fn verify(
    file: &str,
    mode: &str,
    show_costs: bool,
    timeout: u64,
    solver: &str,
    function: Option<&str>,
    profile: &super::verify::ProfileConfig,
) -> Result<(), CliError> {
    ui::step(&format!("Verifying {}", file));

    let input = PathBuf::from(file);
    if !input.exists() {
        return Err(CliError::FileNotFound(file.to_string()));
    }

    let (verify_mode, verify_strategy) = parse_verify_mode(mode)?;
    let language_features = crate::feature_overrides::source_features(&input)?;
    // Always validate the --solver routing mode so typos error out regardless of
    // the `verification` feature.
    let _backend = crate::commands::verify::SolverChoice::parse(solver).map_err(|e| {
        CliError::VerificationFailed(format!(
            "{e}. Accepted values: auto, portfolio, capability"
        ))
    })?;

    #[cfg(feature = "verification")]
    let smt_solver_choice: verum_smt::backend_switcher::BackendChoice = _backend.into();
    #[cfg(not(feature = "verification"))]
    let smt_solver_choice = Default::default();

    let options = CompilerOptions {
        input,
        verify_mode,
        verify_strategy,
        smt_timeout_secs: timeout,
        smt_solver: smt_solver_choice,
        show_verification_costs: show_costs,
        output_format: OutputFormat::Human,
        language_features,
        ..profile.observation_options()
    };

    let mut session = Session::new(options);
    let verify_cmd = VerifyCommand::new(&mut session);

    verify_cmd
        .run(function)
        .map_err(|e| CliError::VerificationFailed(e.to_string()))?;

    ui::success("Verification complete");
    Ok(())
}

/// Interactive REPL with optional file preload
pub fn repl(preload: Option<&str>, skip_verify: bool) -> Result<(), CliError> {
    ui::step("Starting REPL");

    let language_features = crate::feature_overrides::scratch_features()?;
    let options = CompilerOptions {
        verify_mode: if skip_verify {
            VerifyMode::Runtime
        } else {
            VerifyMode::Auto
        },
        output_format: OutputFormat::Human,
        language_features,
        ..Default::default()
    };

    let session = Session::new(options);
    let mut repl = Repl::new(session);

    if let Some(preload_path) = preload {
        let path = PathBuf::from(preload_path);
        if !path.exists() {
            return Err(CliError::FileNotFound(preload_path.to_string()));
        }
        repl.preload(&path)
            .map_err(|e| CliError::ReplError(e.to_string()))?;
    }

    repl.run().map_err(|e| CliError::ReplError(e.to_string()))?;

    Ok(())
}

/// Display compiler information
pub fn info(features: bool, llvm: bool, all: bool) -> Result<(), CliError> {
    println!("{}", "Verum Compiler Information".bold());
    println!("{}", "=".repeat(50));
    println!("Version: {}", env!("CARGO_PKG_VERSION"));
    println!("Repository: {}", env!("CARGO_PKG_REPOSITORY"));
    println!();

    if features || all {
        println!("{}", "Features:".bold());
        println!("  {} Refinement types with SMT verification", "✓".green());
        println!("  {} CBGR memory management (1.2–1.7ns measured)", "✓".green());
        println!("  {} Bidirectional type checking", "✓".green());
        println!("  {} Stream comprehensions", "✓".green());
        println!("  {} Context system (DI)", "✓".green());
        println!();
    }

    if llvm || all {
        println!("{}", "LLVM Backend:".bold());
        #[cfg(feature = "embedded-aot")]
        {
            let (major, minor, patch) = verum_llvm::support::get_llvm_version();
            println!("  Version: {major}.{minor}.{patch}");
            println!("  Bindings: verum_llvm (in-tree fork)");
        }
        #[cfg(not(feature = "embedded-aot"))]
        println!("  External component: verum-aot");
        println!();
    }

    println!("{}", "Components:".bold());
    println!("  Lexer: verum_lexer v{}", env!("CARGO_PKG_VERSION"));
    println!("  Parser: verum_parser v{}", env!("CARGO_PKG_VERSION"));
    println!("  Type Checker: verum_types v{}", env!("CARGO_PKG_VERSION"));
    println!("  Proof Engine: Verum formal verifier v{}", env!("CARGO_PKG_VERSION"));
    println!("  CBGR Runtime: verum_cbgr v{}", env!("CARGO_PKG_VERSION"));
    println!();

    println!("{}", "Usage:".bold());
    println!("  Project commands: verum build, verum run, verum test");
    println!("  Single file commands: verum run <file.vr>, verum check <file.vr>");
    println!("  For help: verum --help");

    Ok(())
}

#[cfg(test)]
mod script_dep_tests {
    use super::{is_exact_version, parse_short_dep, sanitize_git_pin};

    #[test]
    fn parse_short_dep_bare_name() {
        let (n, v) = parse_short_dep("json").unwrap();
        assert_eq!(n, "json");
        assert!(v.is_none());
    }

    #[test]
    fn parse_short_dep_name_at_version() {
        let (n, v) = parse_short_dep("json@1.4.0").unwrap();
        assert_eq!(n, "json");
        assert_eq!(v.as_deref(), Some("1.4.0"));
    }

    #[test]
    fn parse_short_dep_name_at_range() {
        let (n, v) = parse_short_dep("http@^0.2").unwrap();
        assert_eq!(n, "http");
        assert_eq!(v.as_deref(), Some("^0.2"));
    }

    #[test]
    fn parse_short_dep_trims_whitespace() {
        let (n, v) = parse_short_dep("  json  @  1  ").unwrap();
        assert_eq!(n, "json");
        assert_eq!(v.as_deref(), Some("1"));
    }

    #[test]
    fn parse_short_dep_rejects_empty() {
        assert!(parse_short_dep("").is_none());
        assert!(parse_short_dep("   ").is_none());
        assert!(parse_short_dep("@1.0").is_none());
        assert!(parse_short_dep("name@").is_none());
    }

    #[test]
    fn is_exact_version_recognises_full_semver() {
        assert!(is_exact_version("1.0.0"));
        assert!(is_exact_version("0.2.5"));
        assert!(is_exact_version("2.10.3-alpha.1"));
    }

    #[test]
    fn is_exact_version_rejects_ranges_and_partials() {
        assert!(!is_exact_version("^1.0"));
        assert!(!is_exact_version("~0.2"));
        assert!(!is_exact_version(">=2.0"));
        assert!(!is_exact_version("1"));
        assert!(!is_exact_version("1.2"));
    }

    #[test]
    fn sanitize_git_pin_passes_safe_chars() {
        assert_eq!(sanitize_git_pin("a1b2c3d4"), "a1b2c3d4");
        assert_eq!(sanitize_git_pin("v1.2.3"), "v1.2.3");
        assert_eq!(sanitize_git_pin("feature_branch-1"), "feature_branch-1");
    }

    #[test]
    fn sanitize_git_pin_replaces_unsafe_chars() {
        assert_eq!(sanitize_git_pin("feature/foo"), "feature_foo");
        assert_eq!(sanitize_git_pin("refs/tags/v1"), "refs_tags_v1");
        assert_eq!(sanitize_git_pin("user@host:path"), "user_host_path");
    }

    #[test]
    fn sanitize_git_pin_truncates_long_input() {
        let long = "a".repeat(200);
        let s = sanitize_git_pin(&long);
        assert_eq!(s.len(), 64);
        assert!(s.chars().all(|c| c == 'a'));
    }
}

#[cfg(test)]
#[path = "../../tests/file/script_dependencies.rs"]
mod script_dependency_tests;

#[cfg(test)]
#[path = "../../tests/file/script_permission_policy.rs"]
mod script_permission_policy_tests;

#[cfg(test)]
#[path = "../../tests/file/registry_materialization.rs"]
mod registry_materialization_tests;
