//! Native LLVM AOT codegen + linking (Phase 6, Tier 1 execution).
//!
//! Extracted from `pipeline.rs` (#106 Phase 12). Houses the
//! AST → VBC → LLVM IR → native-binary path, plus the C-stubs
//! / linker discovery / lld driver helpers it depends on.
//!
//! Methods:
//!
//!  * `phase_generate_native` — primary AOT entry; lowers VBC
//!  to LLVM IR via `VbcToLlvmLowering`, runs LLVM optimisation
//!  passes, emits object files, links the executable.
//!  * `get_project_root` — find Verum.toml-rooted project for
//!  output-directory resolution.
//!  * `detect_c_compiler` — host-`cc` discovery (clang / gcc),
//!  used ONLY as the platform linker driver — no C is compiled
//!  anywhere in the pipeline (the whole runtime is LLVM IR:
//!  platform_ir.rs / tensor_ir.rs / metal_ir.rs).
//!  * `link_executable` — orchestrate linker invocation.
//!  * `load_linker_config` / `link_with_config` /
//!  `link_with_lld` — Verum.toml-driven linker configuration
//!  and lld-fallback driver.

use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Context as AnyhowContext, Result};
use tracing::{debug, info, warn};

use verum_ast::Module;
use verum_common::List;

use crate::linker_config::ProjectConfig;
use crate::phases::ExecutionTier;
use crate::phases::linking::{FinalLinker, LinkingConfig, ObjectFile};

use super::CompilationPipeline;

// The CLI prints the returned error and the test runner also appends
// session errors. Render just this failure here, once. The diagnostic gate
// already displayed the earlier phases' warnings before native codegen.
fn native_monomorphization_error(diagnostics: &[verum_diagnostics::Diagnostic]) -> anyhow::Error {
    use verum_diagnostics::{RenderConfig, Renderer, compilation_failure_summary};

    let mut renderer = Renderer::new(RenderConfig::no_color());
    let mut details = verum_common::Text::new();
    for diagnostic in diagnostics {
        details.push_str(&renderer.render(diagnostic));
    }
    let errors = diagnostics.iter().filter(|d| d.is_error()).count();
    anyhow::anyhow!(
        "{}\n{details}  help: {}",
        compilation_failure_summary(errors),
        verum_common::strictness::ESCAPE_HINT
    )
}

#[cfg(test)]
#[path = "../../tests/unit/native_mono_diagnostics.rs"]
mod native_mono_diagnostics;

/// LLVM opens its output for truncation. Stage in the destination directory so
/// an emission failure (including a late verification failure) leaves the
/// previous artifact intact, even when -o points into target/build.
struct TerminalArtifact {
    _staging: tempfile::TempDir,
    path: PathBuf,
    destination: PathBuf,
    requested: PathBuf,
}

impl TerminalArtifact {
    fn prepare(pipeline: &CompilationPipeline<'_>) -> Result<Self> {
        let options = pipeline.session.options();
        let extension = options.emit_mode.meta().extension;
        let destination = options
            .emit_output
            .clone()
            .unwrap_or_else(|| options.input.with_extension(extension));
        let Some(name) = destination.file_name() else {
            anyhow::bail!("Expected an output file, got {}", destination.display());
        };
        // file_name strips trailing separators and "/.". Do not silently
        // turn a directory request into a file replacement when joining.
        if !destination
            .as_os_str()
            .as_encoded_bytes()
            .ends_with(name.as_encoded_bytes())
        {
            anyhow::bail!("Expected an output file, got {}", destination.display());
        }
        if destination == options.input {
            anyhow::bail!("Output would overwrite input {}", destination.display());
        }
        let parent = destination
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        std::fs::create_dir_all(parent)
            .with_context(|| format!("Failed to create {}", parent.display()))?;
        // A missing component followed by ".." can resolve back to the
        // input only after create_dir_all. Keep this resolved parent for
        // both staging and publication, even through a directory symlink.
        let parent = parent
            .canonicalize()
            .with_context(|| format!("Cannot resolve output directory {}", parent.display()))?;
        let resolved = parent.join(name);
        Self::check_destination(pipeline, &resolved)?;
        let staging = tempfile::Builder::new()
            .prefix(".verum-emit-")
            .tempdir_in(&parent)
            .with_context(|| format!("Cannot stage output {}", destination.display()))?;
        let path = staging.path().join(format!("artifact.{extension}"));
        Ok(Self {
            _staging: staging,
            path,
            destination: resolved,
            requested: destination,
        })
    }

    fn check_destination(pipeline: &CompilationPipeline<'_>, destination: &Path) -> Result<()> {
        let metadata = match destination.symlink_metadata() {
            Ok(metadata) => metadata,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(error) => {
                return Err(error)
                    .with_context(|| format!("Cannot inspect output {}", destination.display()));
            }
        };
        let resolved = destination
            .canonicalize()
            .with_context(|| format!("Cannot resolve output {}", destination.display()))?;
        if pipeline.session.has_source_path(&resolved) {
            anyhow::bail!("Output would overwrite input {}", destination.display());
        }
        // rename replaces the link itself. Refuse to discard one, or to
        // open a device or FIFO for the identity comparison below.
        if !metadata.is_file() {
            anyhow::bail!("Expected a regular output file, got {}", destination.display());
        }
        // A project input is a directory. Use the parser's actual entry
        // and check file identity as canonical paths miss hard links.
        let entry = pipeline.source_entry_path()?;
        if pipeline.session.script_project().is_some_and(|project| project.is_virtual()) {
            return Ok(());
        }
        if entry.try_exists()? && same_file::is_same_file(&entry, destination)? {
            anyhow::bail!("Output would overwrite input {}", destination.display());
        }
        if let Some(manifest) = CompilationPipeline::source_project_manifest(&entry)
            && same_file::is_same_file(&manifest, destination)?
        {
            anyhow::bail!("Output would overwrite project manifest {}", manifest.display());
        }
        Ok(())
    }

    fn publish(self, pipeline: &CompilationPipeline<'_>) -> Result<PathBuf> {
        if self.path.metadata()?.len() == 0 {
            anyhow::bail!(
                "LLVM emitted an empty artifact for {}",
                self.destination.display()
            );
        }
        // The destination may have appeared while LLVM was running.
        Self::check_destination(pipeline, &self.destination)?;
        std::fs::rename(&self.path, &self.destination)
            .with_context(|| format!("Failed to publish {}", self.destination.display()))?;
        Ok(self.requested)
    }
}

impl<'s> CompilationPipeline<'s> {
    /// Phase 6: Generate native executable.
    pub(super) fn phase_generate_native(
        &mut self,
        module: &Module,
        test_entry: Option<verum_ast::Span>,
        siblings: super::compile_orchestration::CheckedSiblings,
    ) -> Result<PathBuf> {
        info!("Generating native executable");
        let start = Instant::now();

        // Get input path and determine project root
        let input_path = &self.session.options().input;
        let project_root = self.get_project_root(input_path);

        // Unnamed compiler invocations retain their conventional output paths.
        // A named profile chooses the manifest section even at a custom level.
        let options = self.session.options();
        let (profile, directory) = match options.build_profile {
            Some(profile) => (profile.name(), profile.directory()),
            None if options.is_release() => ("release", "release"),
            None => ("debug", "debug"),
        };

        // Diagnose a conflicting linker target before lowering or writing objects.
        // Terminal emit modes do not invoke the linker.
        let emit_mode = self.session.options().emit_mode;
        let emit_only =
            emit_mode.meta().is_terminal && emit_mode != crate::options::EmitMode::Binary;
        if !emit_only && self.session.options().emit_output.is_some() {
            anyhow::bail!("An explicit emit output requires object or assembly emission");
        }
        let terminal = emit_only.then(|| TerminalArtifact::prepare(self)).transpose()?;
        let mut linker_config = if emit_only && self.session.options().target_triple.is_some() {
            // Explicit terminal targets may have no linker ABI (e.g. assembly).
            LinkingConfig::default()
        } else {
            // Never silently emit a host object for a linker-only cross target.
            self.load_linker_config(&project_root, profile)?
        };
        if !emit_only
            && let Some(triple) = linker_config.embedded_target()?
            && linker_config.output_kind == crate::phases::linking::OutputKind::Executable
        {
            verum_codegen::link::validate_board(
                triple,
                linker_config.linker_script.as_deref(),
                linker_config.startup_object.as_deref(),
                linker_config.effective_entry_point(),
            )?;
        }

        // Create target directory structure
        let target_dir = project_root.join("target");
        let profile_dir = target_dir.join(directory);
        let build_dir = target_dir.join("build");

        // Create directories if they don't exist
        std::fs::create_dir_all(&profile_dir).with_context(|| {
            format!(
                "Failed to create target directory: {}",
                profile_dir.display()
            )
        })?;
        std::fs::create_dir_all(&build_dir).with_context(|| {
            format!("Failed to create build directory: {}", build_dir.display())
        })?;

        // Determine output path
        let output_path = if self
            .session
            .options()
            .output
            .to_str()
            .unwrap_or("")
            .is_empty()
        {
            // Default: use input filename without extension in target/<profile>/
            let exe_name = input_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("main");
            let target_is_windows = linker_config
                .no_libc_config
                .as_ref()
                .is_some_and(|cfg| cfg.platform == verum_codegen::link::Platform::Windows);
            profile_dir.join(if target_is_windows {
                format!("{}.exe", exe_name)
            } else {
                exe_name.to_string()
            })
        } else {
            // User-specified output path (use as-is)
            self.session.options().output.clone()
        };

        // Test cases from one input have independent binaries and must
        // never write their object files or IR to the same path.
        let artifact = if test_entry.is_some() { &output_path } else { input_path };
        let module_name = artifact
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("main");

        info!("  Converting AST to VBC bytecode (multi-module)");

        // compile_ast_to_vbc collects sibling declarations and bodies under
        // their respective owners. Keep the application entry AST distinct.
        let project_entry = if test_entry.is_none() {
            self.project_main_name(module)?
        } else {
            None
        };

        // Phase 1: Convert AST to VBC bytecode with full multi-module resolution
        // This uses the same path as the interpreter, collecting stdlib imports
        // and resolving cross-module dependencies before compilation.
        let vbc_module = self
            .compile_ast_to_vbc(module, siblings)
            .map_err(|e| anyhow::anyhow!("Failed to compile AST to VBC: {e:#}"))?;

        // Resolve the original declaration after module qualification.
        // Never fall back to another main if this source body disappeared.
        let entry_name = if let Some(span) = test_entry {
            let mut matches = vbc_module.functions.iter().filter(|function| {
                !function.is_method()
                    && function.has_source_body
                    && function.has_definition()
                    && function.source_signature.as_ref().is_some_and(|s| s.name.span == span)
            });
            let entry = matches.next().context("missing native test entry body")?;
            anyhow::ensure!(matches.next().is_none(), "ambiguous native test entry body");
            Some(vbc_module.get_string(entry.name).context("missing native test entry name")?.to_owned())
        } else {
            project_entry
        };

        info!(
            "  VBC bytecode: {} functions ({} with instructions)",
            vbc_module.functions.len(),
            vbc_module
                .functions
                .iter()
                .filter(|f| f.instructions.is_some())
                .count()
        );
        info!(
            "  VBC bytecode generated: {} functions",
            vbc_module.functions.len()
        );

        // Phase 1.5: Monomorphize generic functions
        // Specializes generic VBC functions with concrete type arguments before LLVM lowering.
        // This resolves CallG instructions to direct Call instructions.
        info!("  Monomorphizing generic functions");
        let vbc_module = {
            let mono = crate::phases::VbcMonomorphizationPhase::new();
            let mono = if !self
                .session
                .language_features()
                .codegen
                .monomorphization_cache
            {
                mono.without_cache()
            } else {
                mono
            };
            // T0693: only explicit leniency can use the original module on
            // failure. Keep it intact in that case. The default strict path
            // (including VERUM_STRICT_MONO) can transfer ownership outright.
            let fallback = if verum_common::strictness::is_strict(
                verum_common::strictness::Site::Mono,
            ) {
                None
            } else {
                Some(std::sync::Arc::clone(&vbc_module))
            };
            let mut mono = mono;
            match mono.monomorphize_program(vbc_module, entry_name.as_deref()) {
                Ok(mut mono_module) => {
                    info!(
                        "  Monomorphization complete: {} functions",
                        mono_module.functions.len()
                    );
                    // T0144: the mono merge reassembles the function
                    // table — recompute the carried-fact band map so
                    // AOT lowering resolves cross-module band ids
                    // against the FINAL table.
                    let _ = mono_module.resolve_external_bands();
                    // T0103 LEG-2b: re-bind any residue to synthesized
                    // intrinsic wrappers (pre-mono wrappers survive the
                    // merge and re-resolve by exact name; this covers
                    // names the mono reassembly newly orphaned).
                    let _ = mono_module.synthesize_intrinsic_band_wrappers();
                    // T0106: precompute (concrete tid, method) → fid for
                    // dyn-carrier dispatch on the FINAL mono table.
                    let _ = mono_module.resolve_protocol_dispatch();
                    std::sync::Arc::new(mono_module)
                }
                Err(diagnostics) => {
                    let Some(original) = fallback else {
                        return Err(native_monomorphization_error(&diagnostics));
                    };
                    // Log warnings but fall back to unspecialized module
                    for d in diagnostics.iter() {
                        warn!("Monomorphization warning: {:?}", d);
                    }
                    info!("  Monomorphization skipped (fallback to unspecialized)");
                    original
                }
            }
        };

        // Emit VBC bytecode dump if requested
        if self.session.options().emit_vbc {
            let dump = verum_vbc::disassemble::disassemble_module(&vbc_module);
            let vbc_path = self.session.options().input.with_extension("vbc.txt");
            if let Err(e) = std::fs::write(&vbc_path, &dump) {
                warn!("Failed to write VBC dump: {}", e);
            } else {
                info!(
                    "Wrote VBC dump: {} ({} bytes)",
                    vbc_path.display(),
                    dump.len()
                );
            }
        }

        // ════════════════════════════════════════════════════════════
        // AOT-STDLIB-NATIVE-CACHE-1 — whole-module native-object cache.
        //
        // The LLVM leg (`lower_optimize_and_emit_object`: VBC→IR
        // lowering of the merged stdlib+user module, pass pipeline,
        // machine codegen) is a multi-second fixed baseline per
        // compile, dominated by the ~9K precompiled-stdlib functions
        // that are byte-identical across runs.  Key the final object
        // by the compile's deterministic INPUTS — input source bytes
        // + embedded archive + compiler digest (including declaration
        // metadata) + a fingerprint of every
        // out-of-module knob the lowering reads — and skip the whole
        // leg on a hit.  (NOT keyed on the VBC module: its
        // serialization is per-process-HashMap-order nondeterministic
        // — measured identical length / different bytes every run —
        // so a VBC key never hits.)  See
        // `pipeline/aot_object_cache.rs` for the boundary rationale
        // (whole-module vs stdlib-split) and the on-disk contract.
        //
        // Everything the key needs (pass string, target identity) is
        // hoisted ABOVE the lowering; the hoisted values are then
        // passed into `lower_optimize_and_emit_object` unchanged so
        // the miss path compiles exactly as before.
        //
        // Kill switch: VERUM_NO_OBJECT_CACHE=1.  LTO and the IR-dump
        // diagnostic paths bypass the cache (they need the live LLVM
        // module), as do compiles with merged project modules /
        // external cogs (their file set isn't part of the key) and
        // builds with non-embedded stdlib inputs.
        // ════════════════════════════════════════════════════════════
        let opt_level = self.session.options().optimization_level;
        let obj_path = match &terminal {
            Some(artifact) => artifact.path.clone(),
            None => build_dir.join(format!("{}.o", module_name)),
        };

        // The requested pipeline is part of the object cache identity. Reject
        // a malformed override instead of caching an object with other passes.
        let passes = match std::env::var("VERUM_PASSES_OVERRIDE") {
            Ok(value) if value.trim().is_empty() => {
                anyhow::bail!("VERUM_PASSES_OVERRIDE requires a nonempty LLVM pass pipeline")
            }
            Ok(value) => value,
            Err(std::env::VarError::NotUnicode(_)) => {
                anyhow::bail!("VERUM_PASSES_OVERRIDE must be UTF-8")
            }
            Err(std::env::VarError::NotPresent) => match opt_level {
                0 => "always-inline,globaldce",
                1 => "globaldce,default<O1>",
                2 => "globaldce,default<O2>",
                _ => "globaldce,default<O3>",
            }
            .to_owned(),
        };

        // Validate once. Use the same machine for optimization and emission
        // that selected the CPU and features recorded in the cache key.
        use verum_codegen::llvm::verum_llvm::{OptimizationLevel, targets::RelocMode};
        let target_settings = self.session.target_settings()?;
        // Use SelectionDAG at O0 as well (GLOBALISEL-NULLMMO-1). Keep the
        // machine optimization cap independent of the IR optimization level.
        let machine_level = match opt_level {
            0 | 1 => OptimizationLevel::Less,
            _ => OptimizationLevel::Default,
        };
        let machine = target_settings.machine_with_options(machine_level, RelocMode::Default)?;
        let (triple_str, cpu_str, features_str) = (
            target_settings.triple.as_str(), target_settings.cpu.as_str(), target_settings.features.as_str(),
        );

        // Validate the requested device partition before consulting the
        // host object cache or publishing any terminal output. The source
        // scan sees only the entry file, VBC also sees imported kernels.
        let gpu_required = self.session.language_features().gpu_enabled()
            && !self.session.options().is_no_gpu()
            && (self.session.options().has_gpu_kernels
                || vbc_module.functions.iter().any(|func| func.is_gpu_only));
        if gpu_required {
            self.run_mlir_aot(&vbc_module, triple_str)
                .map_err(|error| {
                    anyhow::anyhow!(
                        "GPU compilation failed for @device(gpu) before native emission: {error:#}"
                    )
                })?;
        }

        let platform = verum_codegen::link::Platform::from_triple(triple_str);
        // Reject a missing process ABI before runtime generation and before
        // any cached executable object can skip lowering. Terminal artifacts
        // already bypass both caches and must pass the freestanding checks.
        if !emit_only && platform == Some(verum_codegen::link::Platform::Linux)
            && !verum_codegen::llvm::syscall_registry::has_direct_linux_syscall_abi(triple_str)
        {
            anyhow::bail!(
                "no direct Linux syscall ABI for {triple_str}. Use --emit-obj or --emit-asm for standalone code"
            );
        }
        let prebuilt_runtime = if self.session.options().emit_mode == crate::options::EmitMode::Binary
            && platform.is_some_and(|abi| abi.has_process_runtime())
            && !self.session.options().lto
            && !self.session.options().emit_ir
            && std::env::var_os("VERUM_NO_RUNTIME_ARCHIVE").is_none()
            && std::env::var_os("VERUM_DUMP_IR").is_none()
            && std::env::var_os("VERUM_DUMP_PRE_PASS").is_none()
        {
            match crate::cache_identity::executable() {
                Ok(compiler_hash) => {
                    let compiler_id = compiler_hash.to_hex().to_string();
                    let panic_strategy = verum_codegen::llvm::PanicStrategy::from_manifest_text(
                        self.session
                            .options()
                            .language_features
                            .runtime
                            .panic
                            .as_str(),
                    );
                    let runtime_cache_dir = target_dir.join("runtime-cache");
                    let spec = verum_codegen::llvm::runtime_archive::RuntimeArtifactSpec {
                        cache_dir: &runtime_cache_dir,
                        compiler_id: &compiler_id,
                        target_triple: triple_str,
                        target_cpu: cpu_str,
                        target_features: features_str,
                        opt_level,
                        panic_strategy,
                    };
                    Some(
                        verum_codegen::llvm::runtime_archive::ensure_prebuilt_runtime(&spec)
                            .map_err(|e| {
                                anyhow::anyhow!("Failed to prepare prebuilt runtime: {e}")
                            })?,
                    )
                }
                Err(error) => {
                    debug!(
                        %error,
                        "prebuilt runtime cache disabled: executable identity unavailable"
                    );
                    None
                }
            }
        } else {
            None
        };

        // Fingerprint of every out-of-module input the LLVM leg
        // reads: lowering-config knobs (the
        // same session fields `lower_optimize_and_emit_object`
        // resolves), monomorphization-cache flag (can reorder the
        // emitted module), permission policy (Debug over BTreeSets —
        // deterministic), target identity, pass string, and the
        // module-mutating diagnostic env (orphan sweep).
        let object_cache = {
            let lf = &self.session.options().language_features;
            let fingerprint = format!(
                "module={module}|opt={opt}|assertions={assertions:?}|dbg={dbg}|cov={cov}|panic={panic}|\
                 tco={tco}|vect={vect}|inline={inline}|futures={fut}|nurseries={nur}|\
                 awt={awt}|tss={tss}|mono_cache={mc}|perm={perm:?}|triple={triple}|\
                 cpu={cpu}|features={features}|passes={passes}|orphan_sweep={osweep}|ext_rt={ext_rt}",
                module = module_name,
                opt = opt_level,
                assertions = self.session.options().debug_assertions_override,
                dbg = self.session.options().debug_info,
                cov = self.session.options().coverage,
                panic = lf.runtime.panic.as_str(),
                tco = lf.codegen.tail_call_optimization,
                vect = lf.codegen.vectorize,
                inline = lf.codegen.inline_depth,
                fut = lf.runtime.futures,
                nur = lf.runtime.nurseries,
                awt = lf.runtime.async_worker_threads,
                tss = lf.runtime.task_stack_size,
                mc = lf.codegen.monomorphization_cache,
                perm = self.session.aot_permission_policy(),
                triple = triple_str,
                cpu = cpu_str,
                features = features_str,
                passes = passes,
                osweep = std::env::var_os("VERUM_SKIP_ORPHAN_SWEEP").is_some(),
                ext_rt = prebuilt_runtime.is_some(),
            );
            if super::aot_object_cache::bypassed(
                self.session.options().lto,
                // Any non-Binary emit mode needs the LIVE LLVM module /
                // target machine to produce its artifact (.ll/.bc/.s/.o
                // next to the input) — a cache hit would skip the whole
                // lowering leg and silently emit nothing (#45: the
                // --emit-llvm flag was dead).
                self.session.options().emit_ir
                    || self.session.options().emit_mode != crate::options::EmitMode::Binary,
            ) {
                None
            } else if !self.project_modules.is_empty() {
                // Merged project modules / external cogs are inputs
                // this key does not hash — correctness first.
                debug!(
                    "aot-object-cache: bypass — {} merged project module(s) not part of the key",
                    self.project_modules.len()
                );
                None
            } else {
                super::aot_object_cache::AotObjectCache::prepare(
                    &target_dir,
                    &self.session.options().input,
                    &fingerprint,
                    &self.stdlib_metadata,
                )
            }
        };

        let (needs_metal, needs_tensor) = match object_cache
            .as_ref()
            .and_then(|cache| cache.try_fetch(&obj_path))
        {
            Some(hit) => (hit.needs_metal, hit.needs_tensor),
            None => {
                let (needs_metal, needs_tensor) = self.lower_optimize_and_emit_object(
                    &vbc_module,
                    entry_name.as_deref(),
                    module_name,
                    &build_dir,
                    &obj_path,
                    &target_settings,
                    &machine,
                    &passes,
                    prebuilt_runtime.as_ref().map(|rt| rt.decls_bc.as_path()),
                )?;
                if let Some(cache) = object_cache.as_ref() {
                    cache.store(&obj_path, needs_metal, needs_tensor);
                }
                (needs_metal, needs_tensor)
            }
        };

        // Terminal outputs never pass through runtime or linker selection.
        if let Some(terminal) = terminal {
            if emit_mode == crate::options::EmitMode::Object
                && platform == Some(verum_codegen::link::Platform::Embedded)
            {
                verum_codegen::link::validate_embedded_object(triple_str, &terminal.path)?;
            }
            let artifact = terminal.publish(self)?;
            info!(
                "Generated {} artifact: {} ({:.2}s)",
                emit_mode.meta().name,
                artifact.display(),
                start.elapsed().as_secs_f64()
            );
            return Ok(artifact);
        }

        // Runtime: ALL runtime functions are pure LLVM IR
        // (platform_ir.rs + tensor_ir.rs + metal_ir.rs) — already inside
        // obj_path.  No C compilation step exists in the pipeline.

        // Metal GPU runtime — now in LLVM IR (metal_ir.rs), no Objective-C compilation needed
        let metal_obj: Option<PathBuf> = None;

        // Wire CLI LTO option into linker config
        if self.session.options().lto {
            use crate::phases::linking::LTOConfig;
            linker_config.lto = match self.session.options().lto_mode {
                Some(crate::options::LtoMode::Full) => LTOConfig::Full,
                Some(crate::options::LtoMode::Thin) | None => LTOConfig::Thin,
            };
            // Enable LLD for LTO support
            linker_config.use_llvm_linker = true;
        }

        // Wire CLI strip flags into linker config. Closes the
        // inert-defense pattern: pre-fix the CLI's `--strip` and
        // `--strip-debug` flags populated
        // `CompilerOptions.strip_symbols` / `.strip_debug` but
        // `link_with_config` only read from `LinkingConfig`, so
        // CLI strip overrides were silently dropped when no
        // `Verum.toml` was present.
        apply_strip_options_to_linker_config(self.session.options(), &mut linker_config);

        // Wire Windows subsystem (console / GUI) into linker config.
        // The CLI (`--windows-subsystem`) and manifest
        // (`[build].windows_subsystem`) get resolved into
        // `options.windows_subsystem` upstream by `verum_cli::commands::build`.
        // Here we apply it to the no-libc Windows configuration so the
        // produced .exe carries `/SUBSYSTEM:WINDOWS` (GUI) instead of
        // the default `/SUBSYSTEM:CONSOLE`. Ignored on non-Windows
        // targets — the linker config's flags table is unchanged when
        // `for_platform` returns a non-Windows variant.
        if let Some(ref subsystem_flag) = self.session.options().windows_subsystem {
            // Only apply when we have a no-libc config AND it's a
            // Windows config (otherwise the flag would be a silent
            // no-op). Detect via the platform field on the existing
            // config, falling back to inspection of the target triple.
            let is_windows_target = match &linker_config.no_libc_config {
                Some(cfg) => matches!(cfg.platform, verum_codegen::link::Platform::Windows),
                None => self
                    .session
                    .options()
                    .target_triple
                    .as_ref()
                    .map(|t| {
                        t.as_str().contains("windows")
                            || t.as_str().contains("msvc")
                            || t.as_str().contains("mingw")
                    })
                    .unwrap_or(false),
            };
            if is_windows_target {
                use verum_codegen::link::NoLibcConfig;
                linker_config.no_libc_config = Some(NoLibcConfig::windows_with_subsystem(
                    subsystem_flag.as_str(),
                ));
            }
        }

        // Add Metal/Foundation frameworks for macOS GPU support (LLD path).
        // Use the resolved linker target even when it came from the manifest.
        if needs_metal
            && linker_config
                .no_libc_config
                .as_ref()
                .is_some_and(|cfg| cfg.platform == verum_codegen::link::Platform::MacOS)
        {
            // Only link Metal/Foundation/objc when the program
            // actually uses GPU (post-globaldce probe — see #100).
            // Programs with no `@device(GPU)` and no tensor ops
            // above the GPU threshold get a leaner binary
            // (libSystem-only `LC_LOAD_DYLIB` table).
            linker_config.extra_flags.push("-framework".into());
            linker_config.extra_flags.push("Metal".into());
            linker_config.extra_flags.push("-framework".into());
            linker_config.extra_flags.push("Foundation".into());
            linker_config.libraries.push("objc".into());
        }

        // Link object files into executable in target/<profile>/
        info!("  Linking executable");
        let mut link_objects = vec![obj_path.clone()];
        if let Some(ref rt) = prebuilt_runtime {
            link_objects.push(rt.core_obj.clone());
            if needs_tensor {
                link_objects.push(rt.tensor_obj.clone());
                info!("  Including tensor runtime in link");
            }
            if needs_metal {
                link_objects.push(rt.metal_obj.clone());
                info!("  Including Metal GPU runtime in link");
            }
        }
        if let Some(ref metal) = metal_obj {
            link_objects.push(metal.clone());
            info!("  Including Metal GPU runtime in link");
        }
        self.link_with_config(&link_objects, &output_path, &linker_config, needs_metal)?;

        let elapsed = start.elapsed();
        info!(
            "Generated native executable: {} ({:.2}s)",
            output_path.display(),
            elapsed.as_secs_f64()
        );

        Ok(output_path)
    }

    /// The AOT LLVM leg: CBGR escape analysis → VBC→LLVM lowering →
    /// pass pipeline → verification → GPU-usage probe → object-file
    /// emission (+ LTO bitcode sidecar).  Extracted verbatim from
    /// `phase_generate_native` so the whole leg can be SKIPPED on an
    /// AOT object-cache hit (AOT-STDLIB-NATIVE-CACHE-1).
    ///
    /// Returns the post-globaldce `needs_metal` probe result (#100),
    /// the only lowering-derived fact the link step still needs.
    ///
    /// The caller selects the target and passes before looking up an object.
    #[allow(clippy::too_many_arguments)]
    fn lower_optimize_and_emit_object(
        &self,
        vbc_module: &std::sync::Arc<verum_vbc::module::VbcModule>,
        entry_name: Option<&str>,
        module_name: &str,
        build_dir: &Path,
        obj_path: &Path,
        target_settings: &verum_codegen::llvm::target_settings::TargetSettings,
        target_machine: &verum_codegen::llvm::verum_llvm::targets::TargetMachine,
        passes: &str,
        external_runtime_decls_bc: Option<&Path>,
    ) -> Result<(bool, bool)> {
        // Phase 2: Lower VBC to LLVM IR (CPU path)
        // Note: For native compilation, we use the VBC → LLVM IR path (not MLIR).
        // GPU path (VBC → MLIR) should be used via run_mlir_jit/run_mlir_aot for tensor ops.
        // CBGR escape analysis now runs lazily inside `lower_module_with_entry`
        // directly over the reachable VBC functions without cloning the full module (T5582).
        info!("  Lowering VBC to LLVM IR");

        let llvm_ctx = verum_codegen::llvm::verum_llvm::context::Context::create();

        // Resolve the panic strategy from `[runtime].panic` in
        // Verum.toml (defaults to "unwind" — see RuntimeFeatures::
        // default()). Threading this through here makes the
        // manifest setting actually drive emission of `verum_panic`
        // body shape — pre-fix the field was tracing-only at
        // session.rs:390 and the panic body always took the abort
        // path regardless.
        let panic_strategy = verum_codegen::llvm::PanicStrategy::from_manifest_text(
            self.session
                .options()
                .language_features
                .runtime
                .panic
                .as_str(),
        );

        // Resolve `[codegen].tail_call_optimization` from
        // Verum.toml. When false, every emitted function gets
        // `disable-tail-calls=true` so the LLVM backend skips TCO.
        // Pre-fix the manifest field was tracing-only at
        // session.rs:432; setting it false had zero effect on
        // generated code.
        let tail_call_optimization = self
            .session
            .options()
            .language_features
            .codegen
            .tail_call_optimization;

        // Resolve `[codegen].vectorize` from Verum.toml. When
        // false, every emitted function gets `no-loop-vectorize`
        // + `no-slp-vectorize` so LLVM's autovectorizer skips
        // those functions regardless of opt level. Sibling wire
        // to tail_call_optimization above; same pattern.
        let vectorize = self.session.options().language_features.codegen.vectorize;

        // Resolve `[codegen].inline_depth` from Verum.toml. Maps
        // to per-function `"inline-threshold"` LLVM string
        // attribute (threshold = inline_depth * 75; default 3 →
        // 225 = LLVM default, no IR emission). Pre-fix the
        // manifest field was tracing-only at session.rs:448;
        // setting it had zero effect on generated code. Closes
        // task #267.
        let inline_depth = self
            .session
            .options()
            .language_features
            .codegen
            .inline_depth;

        // Resolve manifest-driven runtime-bridge values
        // (architectural prerequisite #261). Each field flows
        // through to a `__verum_runtime_*` LLVM global at codegen
        // time and reaches stdlib code through the
        // `verum_get_runtime_*` getter functions. Default 0 keeps
        // the historical stdlib defaults (auto-detect via
        // num_cpus, platform stack size).
        let rt = &self.session.options().language_features.runtime;
        let runtime_bridge = verum_codegen::llvm::platform_ir::RuntimeBridgeValues {
            async_worker_threads: rt.async_worker_threads,
            task_stack_size: rt.task_stack_size,
        };

        let mut lowering_config = verum_codegen::llvm::LoweringConfig::new(module_name)
            .with_opt_level(self.session.options().optimization_level)
            .with_debug_info(self.session.options().debug_info)
            .with_coverage(self.session.options().coverage)
            .with_permission_policy(self.session.aot_permission_policy())
            .with_panic_strategy(panic_strategy)
            .with_tail_call_optimization(tail_call_optimization)
            .with_vectorize(vectorize)
            .with_runtime_bridge(runtime_bridge)
            .with_inline_depth(inline_depth)
            .with_futures_enabled(rt.futures)
            .with_nurseries_enabled(rt.nurseries)
            .with_shape_manifest(self.session.arch_shape_manifest_json());
        lowering_config.terminal_machine_code = matches!(
            self.session.options().emit_mode,
            crate::options::EmitMode::Object | crate::options::EmitMode::Assembly
        );
        lowering_config.target_cpu = target_settings.cpu.clone();
        lowering_config.target_features = target_settings.features.clone();
        if let Some(decls_bc) = external_runtime_decls_bc {
            lowering_config = lowering_config.with_external_runtime_decls_bc(decls_bc);
        }

        // Cross-compilation: the module's own triple is what every
        // per-platform decision in verum_codegen reads back through
        // `target_triple::target_is_*(module)` (83 call sites across
        // vbc_lowering / runtime / ffi / platform_ir / instruction).
        // Leaving it unset pinned all of them to the HOST while the
        // TargetMachine below honours `--target`, so a cross build
        // selected the right target machine, frameworks and
        // compiler-rt and then emitted host-shaped bodies into it.
        let lowering_config = lowering_config.with_target(target_settings.triple.clone());

        let mut lowering = verum_codegen::llvm::VbcToLlvmLowering::new(&llvm_ctx, lowering_config);

        lowering
            .lower_module_with_entry(vbc_module, entry_name)
            .map_err(|e| anyhow::anyhow!("Failed to lower VBC to LLVM IR: {e}"))?;

        // Report CBGR statistics
        let stats = lowering.cbgr_stats();
        if stats.refs_created > 0 {
            info!(
                "  CBGR: {} refs ({} tier0/{} tier1/{} tier2), {} runtime checks, {} eliminated",
                stats.refs_created,
                stats.tier0_refs,
                stats.tier1_refs,
                stats.tier2_refs,
                stats.runtime_checks,
                stats.checks_eliminated
            );
        }

        // Phase 3: Write intermediate files
        let ir_path = build_dir.join(format!("{}.ll", module_name));

        let opt_level = self.session.options().optimization_level;
        info!("  Optimizing LLVM IR (level {})", opt_level);

        // Write LLVM IR only when explicitly requested or emit-llvm is on.
        // The IR printer triggers TypeFinder::incorporateType which
        // crashes on modules with stdlib-generated functions containing
        // null Type references (use-after-free from arity collision
        // fixups). Disabled by default to prevent non-deterministic
        // SIGSEGV during normal builds.
        let emit_ir = self.session.options().emit_ir || std::env::var("VERUM_DUMP_IR").is_ok();
        if emit_ir && !lowering.has_arity_collisions() {
            let llvm_ir = lowering.get_ir();
            std::fs::write(&ir_path, llvm_ir.as_str().as_bytes())
                .with_context(|| format!("Failed to write LLVM IR to {}", ir_path.display()))?;
            info!("  Written LLVM IR to {}", ir_path.display());
        }

        use verum_codegen::llvm::verum_llvm::targets::FileType;
        {
            use verum_codegen::llvm::verum_llvm::passes::PassBuilderOptions;
            let pass_options = PassBuilderOptions::create();
            // Opting out must configure the pass manager itself. LLVM does
            // not promise to interpret arbitrary function string attributes.
            if !vectorize {
                pass_options.set_loop_vectorization(false);
                pass_options.set_loop_slp_vectorization(false);
            }
            if inline_depth != 3 {
                let threshold = inline_depth
                    .checked_mul(75)
                    .and_then(|value| i32::try_from(value).ok())
                    .ok_or_else(|| {
                        anyhow::anyhow!(
                            "inline_depth {inline_depth} exceeds the LLVM inliner budget"
                        )
                    })?;
                pass_options.set_inliner_threshold(threshold);
            }
            let has_ir_issues = lowering.has_arity_collisions();

            // #45: VERUM_STRICT_SIGNATURES=1 (CI) refuses to ship a
            // module with signature drift.  Arity-collided functions are
            // forward-declared without bodies — the binary links but the
            // calls resolve to garbage at runtime, and the degraded
            // tiered pass pipeline masks the drift.  Strict mode makes
            // the drift a build error so CI catches the class.
            // T0693: strict BY DEFAULT — an arity-collided function is
            // forward-declared without a body, so the binary links and
            // the call resolves to garbage at runtime.  Shipping that
            // silently is the class this policy exists to end.
            if has_ir_issues
                && verum_common::strictness::is_strict(
                    verum_common::strictness::Site::Signatures,
                )
            {
                return Err(anyhow::anyhow!(
                    "signature drift: arity_collisions={} — {}",
                    lowering.has_arity_collisions(),
                    verum_common::strictness::ESCAPE_HINT
                ));
            }

            // Signature collisions are rejected above by default. Only an
            // explicit diagnostic opt-out may reach this conservative path.
            let passes = if has_ir_issues && passes.contains("default<") {
                tracing::warn!("signature drift in {module_name}, restricting LLVM optimization");
                "always-inline,globaldce"
            } else {
                passes
            };

            info!("  Running LLVM passes: {}", passes);
            if std::env::var("VERUM_TRACE_PASSES").is_ok() {
                eprintln!(
                    "[verum-passes] running: {} (arity_collisions={})",
                    passes,
                    lowering.has_arity_collisions(),
                );
            }
            // **#98 diagnostic**: VERUM_SKIP_ORPHAN_SWEEP=1 disables the
            // module-wide orphan-block sweep to bisect whether the
            // sweep's block deletions are leaving stale LoopInfo /
            // analysis-manager state that crashes `run_passes`.
            let _skip_orphan_sweep = std::env::var_os("VERUM_SKIP_ORPHAN_SWEEP").is_some();

            // **Module-wide unreachable-block sweep** (#96).
            //
            // Runs after ALL codegen completes — VBC lowering, platform
            // IR (main wrapper), tensor IR, runtime helpers — so it
            // catches orphans from every emission site.  Per-function
            // cleanup inside `lower_function` already handles the
            // common case; this sweep mops up the residual orphans
            // from non-VBC paths (`no_main` from platform_ir, `zero_data`
            // from tensor_ir, etc.) that would otherwise crash
            // `SimplifyCFG::TryToSimplifyUncondBranchFromEmptyBlock`
            // with SIGBUS under `default<O2>`.
            let module_orphans = if _skip_orphan_sweep {
                0
            } else {
                lowering.sweep_module_orphan_blocks()
            };
            if module_orphans > 0 && std::env::var("VERUM_TRACE_PASSES").is_ok() {
                eprintln!(
                    "[verum-passes] module-wide orphan sweep deleted {} blocks",
                    module_orphans,
                );
            }

            // **Pre-pass IR dump** — capture IR before LLVM passes run.
            // Used for diagnosing crashes inside SimplifyCFG/SROA/GVN.
            if std::env::var("VERUM_DUMP_PRE_PASS").is_ok() {
                let pre_path = build_dir.join(format!("{}.pre-pass.ll", module_name));
                let _ = lowering.write_ir_to_file(&pre_path);
                eprintln!("[verum-passes] pre-pass IR -> {}", pre_path.display());
            }

            // A freshly parsed module avoids stale loop analysis after
            // lowering. Admit the original IR first: LLVM's reader can
            // terminate the process on an invalid call record before
            // post-pass verification could diagnose the instruction.
            let roundtrip = std::env::var_os("VERUM_NO_BITCODE_ROUNDTRIP").is_none();
            lowering
                .prepare_for_optimization(roundtrip)
                .map_err(|e| anyhow::anyhow!("LLVM module rejected before optimization: {e}"))?;
            if roundtrip && std::env::var_os("VERUM_TRACE_PASSES").is_some() {
                eprintln!("[verum-passes] #98 bitcode round-trip installed a fresh-parsed module");
            }
            lowering
                .module()
                .run_passes(passes, target_machine, pass_options)
                .map_err(|error| anyhow::anyhow!(
                    "LLVM optimization failed for module {module_name} on {} with pipeline {passes:?}: {error}",
                    target_settings.triple
                ))?;
        }

        // VERUM_DUMP_IR=1 — dump LLVM IR after optimization passes.
        // Useful for analyzing codegen quality and debugging optimizations.
        if std::env::var("VERUM_DUMP_IR").is_ok() {
            let ir_path = build_dir.join(format!("{}.ll", module_name));
            let _ = lowering.write_ir_to_file(&ir_path);
            info!("  LLVM IR dumped to {}", ir_path.display());
        }

        // Passes may introduce new calls. Retain the second verification
        // before native or LTO emission. A diagnostic does not need to end
        // in punctuation to be an error.
        if let Err(error) = lowering.verify() {
            if !lowering.has_arity_collisions() {
                let ir_path = build_dir.join(format!("{}_debug.ll", module_name));
                if lowering.write_ir_to_file(&ir_path).is_ok() {
                    return Err(anyhow::anyhow!(
                        "LLVM module verification failed after optimization (IR dumped to {}): {error}",
                        ir_path.display(),
                    ));
                }
            }
            return Err(anyhow::anyhow!("LLVM module verification failed after optimization: {error}"));
        }

        // **#100 GPU-usage detection** — after `run_passes` (which
        // includes globaldce), check whether any Metal/GPU runtime
        // function survived elimination.  If the entire Metal IR was
        // DCE'd, the user's program doesn't use GPU and we can skip
        // the framework links downstream.
        //
        // Pre-fix every macOS Verum AOT binary unconditionally
        // dragged in `-framework Metal -framework Foundation -lobjc`
        // even when `nm <bin>` showed zero Metal symbols.  That's
        // pure dead weight in the binary's `LC_LOAD_DYLIB` table.
        //
        // Detection probes (inline + external-runtime modes): a symbol is live
        // if it either retained a body after globaldce or still has at least
        // one IR use as an external declaration referencing `rt_metal.o` /
        // `rt_tensor.o` (T5583 / M3B-2).
        let mut needs_metal = false;
        let mut needs_tensor = false;
        {
            use verum_codegen::llvm::verum_llvm::values::BasicValue;
            let mut probe_fn = lowering.module().get_first_function();
            while let Some(f) = probe_fn {
                let name = f.get_name().to_string_lossy();
                let is_used = f.count_basic_blocks() > 0
                    || f.as_global_value()
                        .as_pointer_value()
                        .get_first_use()
                        .is_some();
                if is_used {
                    if name == "verum_metal_ensure_init" || name.starts_with("verum_metal_") {
                        needs_metal = true;
                    } else if name.starts_with("verum_tensor_") {
                        needs_tensor = true;
                    }
                }
                probe_fn = f.get_next_function();
            }
        }
        if std::env::var("VERUM_TRACE_PASSES").is_ok() {
            eprintln!(
                "[verum-passes] modular runtime probes: needs_metal = {}, needs_tensor = {}",
                needs_metal, needs_tensor,
            );
        }

        // Request exactly one machine artifact. Some LLVM targets can emit
        // assembly without an object writer, so never ask for both.
        let mode = self.session.options().emit_mode;
        let file_type = if mode == crate::options::EmitMode::Assembly {
            FileType::Assembly
        } else {
            FileType::Object
        };
        target_machine
            .write_to_file(lowering.module(), file_type, obj_path)
            .map_err(|e| anyhow::anyhow!("Failed to emit {}: {e}", obj_path.display()))?;

        // LLVM IR and bitcode are sidecars, independent of the binary path.
        match mode {
            crate::options::EmitMode::LlvmIr => {
                // Same file-writer path as the VERUM_DUMP_IR diagnostic
                // above — LLVMPrintModuleToFile tolerates skip-body /
                // arity-collision modules (unlike the get_ir() STRING
                // printer, which has a TypeFinder SIGSEGV history and
                // stays guarded).
                let ll_path = self.session.options().input.with_extension("ll");
                lowering
                    .write_ir_to_file(&ll_path)
                    .map_err(|e| anyhow::anyhow!("Failed to write LLVM IR: {}", e))?;
                info!("  Wrote LLVM IR: {}", ll_path.display());
            }
            crate::options::EmitMode::Bitcode => {
                let bc_path = self.session.options().input.with_extension("bc");
                if lowering.module().write_bitcode_to_path(&bc_path) {
                    info!("  Wrote LLVM bitcode: {}", bc_path.display());
                } else {
                    warn!("Failed to write LLVM bitcode to {}", bc_path.display());
                }
            }
            crate::options::EmitMode::Assembly | crate::options::EmitMode::Object => {
                return Ok((needs_metal, needs_tensor));
            }
            crate::options::EmitMode::Binary => {}
        }

        // Emit LLVM bitcode when LTO is enabled for cross-module optimization
        if self.session.options().lto {
            let bc_path = obj_path.with_extension("bc");
            lowering.module().write_bitcode_to_path(&bc_path);
            debug!("  Wrote LLVM bitcode for LTO: {}", bc_path.display());
        }

        Ok((needs_metal, needs_tensor))
    }

    /// Get the project root directory
    ///
    /// Searches for Verum.toml starting from the input file's directory
    /// and walking up the directory tree. Falls back to input file's parent
    /// or current working directory if no Verum.toml is found.
    pub(super) fn get_project_root(&self, input_path: &PathBuf) -> PathBuf {
        if let Some(project) = self.session.script_project()
            && let Some(root) = project.location.manifest.as_deref().and_then(Path::parent)
                .or(project.location.directory.as_deref())
        {
            return root.to_owned();
        }
        // Canonicalize the input path to get absolute path
        let abs_path = if input_path.is_absolute() {
            input_path.clone()
        } else {
            std::env::current_dir()
                .unwrap_or_else(|_| PathBuf::from("."))
                .join(input_path)
        };

        // Start from the input file's parent directory
        let mut current = abs_path.parent().map(|p| p.to_path_buf());

        // Walk up the directory tree looking for Verum.toml
        while let Some(dir) = current {
            if dir.join("Verum.toml").exists() || dir.join("verum.toml").exists() {
                return dir;
            }
            current = dir.parent().map(|p| p.to_path_buf());
        }

        // Fallback: use input file's parent directory or current working directory
        abs_path
            .parent()
            .map(|p| p.to_path_buf())
            .unwrap_or_else(|| std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")))
    }

    /// Detect available C compiler
    pub(super) fn detect_c_compiler(&self) -> Result<String> {
        let compilers = ["clang", "gcc", "cc"];

        for compiler in &compilers {
            if let Ok(output) = std::process::Command::new(compiler)
                .arg("--version")
                .output()
            {
                if output.status.success() {
                    return Ok(compiler.to_string());
                }
            }
        }

        Err(anyhow::anyhow!(
            "No C compiler found (tried: clang, gcc, cc)"
        ))
    }

    /// Link using the native compiler driver. Both native code generation and
    /// direct VBC AOT use this entry point. Only the LLD route can cross-link.
    pub(super) fn link_executable(
        &self,
        object_files: &[PathBuf],
        output_path: &PathBuf,
        needs_metal: bool,
    ) -> Result<()> {
        use verum_codegen::link::{NoLibcConfig, Platform};
        use verum_codegen::llvm::verum_llvm::targets::TargetMachine;

        let host = TargetMachine::get_default_triple();
        let host = host.as_str().to_str().context("Invalid LLVM host triple")?;
        let target = self
            .session
            .options()
            .target_triple
            .as_deref()
            .unwrap_or(host);
        let platform = Platform::for_target(target)?;
        // The driver receives no --target. Refuse before probing PATH, even
        // when a previous build left an executable at the requested path.
        if target != host
            && (platform != Platform::for_target(host)? || !same_driver_abi(host, target)?)
        {
            anyhow::bail!(
                "System linker cannot cross-link target {target} on host {host}. \
                 No new executable was produced at {}. Use LLD for a supported target \
                 ([linker] use_lld = true and unset VERUM_USE_SYSTEM_LINKER), \
                 or link the target objects with its native toolchain.",
                output_path.display()
            );
        }
        let linker = self.detect_c_compiler()?;
        debug!("Linking with {}: {}", linker, output_path.display());
        let mut cmd = std::process::Command::new(&linker);

        // Add all object files
        for obj in object_files {
            cmd.arg(obj);
        }

        // Output path
        cmd.arg("-o").arg(output_path);

        // ==========================================================================
        // NO LIBC ARCHITECTURE
        // ==========================================================================
        // Verum does NOT link against libc or system C libraries (-lm, -lpthread, -ldl).
        // All runtime functionality is provided by:
        // - LLVM intrinsics (llvm.sin.f32, llvm.sqrt.f64, etc.) for math
        // - Custom Verum runtime in /core/ for threading, memory, I/O
        // - Platform-specific system calls via /core/sys/
        //

        // Entry point: /core/sys/init.vr provides the custom _start that
        // initializes the Verum runtime before calling the user's main function.
        //

        // Exception: GPU targets may link Metal/CUDA/ROCm frameworks via MLIR path.
        // ==========================================================================

        let target_is_darwin = platform == Platform::MacOS;
        let target_is_linux = platform == Platform::Linux;

        // #28 NOSTDLIB-CC-DRIVER-1: opt-in full `-nostdlib` on the
        // cc-driver.  Default OFF preserves today's behaviour (driver
        // adds its default crt/libc); the darwin acceptance check
        // (otool -L → libSystem only) is unaffected.  Audited-clear on
        // darwin (see NoLibcConfig::nostdlib_cc_driver_enabled): codegen
        // emits zero compiler-rt builtins, so `-nostdlib -lSystem`
        // links a correct, libSystem-only binary today.
        let nostdlib_gate = NoLibcConfig::nostdlib_cc_driver_enabled();

        if target_is_darwin {
            cmd.arg("-Wl,-dead_strip");
            cmd.arg("-Wl,-undefined,dynamic_lookup");
            // 16MB stack for recursive algorithms (default 8MB causes SIGSEGV in deep recursion)
            cmd.arg("-Wl,-stack_size,0x1000000");
            if nostdlib_gate {
                // Drop the driver's default crt + default libs, then
                // re-add libSystem (Apple's required boundary — NOT
                // libc in the glibc/musl sense).  libSystem re-provides
                // every non-syscall symbol the IR references (memcpy,
                // sin/cos/pow, pthread_*), so no other library is
                // needed.  Compiler-rt builtins, if ever emitted, come
                // from the archive appended below.
                cmd.arg("-nostdlib");
                cmd.arg("-lSystem");
            }
            // Link Metal + Foundation frameworks ONLY when the program
            // actually uses GPU (post-globaldce probe — see #100).
            // Pre-fix every macOS Verum binary unconditionally pulled
            // these in even when the compiled module had zero Metal
            // symbols, bloating `LC_LOAD_DYLIB` for hello-world.
            if needs_metal {
                cmd.arg("-framework").arg("Metal");
                cmd.arg("-framework").arg("Foundation");
                cmd.arg("-lobjc");
            }
        }

        if target_is_linux {
            cmd.arg("-Wl,--gc-sections");
            // 16MB stack for recursive algorithms
            cmd.arg("-Wl,-z,stacksize=16777216");
            // NO -ldl / -lrt / -lstdc++ / -rdynamic: the emitted IR
            // references no dl* symbols, no rt-only symbols (time is
            // direct syscalls), and no C++ runtime (CBGR is pure IR).
            // Canonical no-libc flag authority is `NoLibcConfig`
            // (verum_codegen::link), consumed by the FinalLinker/lld
            // path.  This cc-driver fallback still relies on the
            // driver's default crt/libc until the no-libc punch list
            // closes (Linux strtod / setjmp bodies — see
            // docs/architecture/no-libc-architecture.md).
            if nostdlib_gate {
                // NOTE(needs native Linux verify): grep/logically
                // derived — no Linux host in this environment.  Linux
                // has no libSystem: `-nostdlib -nostartfiles` drops crt
                // AND libc; the runtime must supply its own `_start`
                // and every libc symbol via direct syscalls.  Blocked
                // until the Linux strtod / setjmp bodies land; kept
                // behind the gate so it can be exercised on a native
                // Linux box without affecting the default path.
                cmd.arg("-nostdlib");
                cmd.arg("-nostartfiles");
            }
        }

        // Compiler-rt builtins archive (compiler support, NOT libc) —
        // appended after the objects so its members resolve on demand.
        // Only relevant under the `-nostdlib` gate (the default link
        // keeps the driver's own builtins); target-aware locate, and
        // inert when no builtin is referenced (the norm today — #28).
        if nostdlib_gate {
            if let Some(archive) = NoLibcConfig::compiler_rt_builtins_archive(target) {
                cmd.arg(archive);
            }
        }

        // Execute linker
        let output = cmd.output()?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(anyhow::anyhow!("Linking failed:\n{}", stderr));
        }

        // Make executable on Unix systems
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = std::fs::metadata(output_path)?.permissions();
            perms.set_mode(0o755);
            std::fs::set_permissions(output_path, perms)?;
        }

        Ok(())
    }

    /// Load linker configuration from Verum.toml
    ///
    /// Reads the [linker] section from Verum.toml and merges with profile-specific
    /// settings. Falls back to defaults if no Verum.toml is found.
    pub(super) fn load_linker_config(
        &self,
        project_root: &Path,
        profile: &str,
    ) -> Result<LinkingConfig> {
        let loaded;
        let project_config = if let Some(project) = self.session.script_project() {
            match project.invocation.as_deref() {
                Some(pkg) => Some(pkg.config.as_ref().map_err(|error| {
                    anyhow::anyhow!("Failed to parse {}: {error}", pkg.path.display())
                })?),
                None if project.location.manifest.is_some() => {
                    anyhow::bail!("Could not read project manifest at {}", project_root.display());
                }
                None => None,
            }
        } else if let Some(verum_toml) = ["Verum.toml", "verum.toml"].iter()
            .map(|name| project_root.join(name)).find(|path| path.exists())
        {
            // Load full project configuration
            loaded = ProjectConfig::load_from_file(&verum_toml)
                .with_context(|| format!("Failed to load {}", verum_toml.display()))?;
            Some(&loaded)
        } else {
            None
        };
        if let Some(project_config) = project_config {
            let mut config = project_config.linker_for_codegen(
                profile,
                self.session
                    .options()
                    .target_triple
                    .as_ref()
                    .map(|t| t.as_str()),
            )?;
            for path in [&mut config.linker_script, &mut config.startup_object].into_iter().flatten() {
                if path.is_relative() {
                    *path = project_root.join(&*path);
                }
            }
            Ok(config)
        } else {
            let mut config = LinkingConfig::default();
            apply_target_triple_to_linker_config(self.session.options(), &mut config)?;
            Ok(config)
        }
    }

    /// Link object files using configuration from Verum.toml
    ///
    /// This method supports two linking modes:
    /// - **LLD (LLVM Linker)**: When `use_lld = true` in Verum.toml, uses FinalLinker
    ///  for LTO support and faster linking on Linux
    /// - **System Linker**: Falls back to system compiler (clang/gcc) for compatibility
    ///
    /// Configuration options from Verum.toml:
    /// - `output`: executable, shared, static, object
    /// - `lto`: none, thin, full
    /// - `use_lld`: true/false
    /// - `pic`: position-independent code
    /// - `strip`: strip debug symbols
    /// - `libraries`: additional libraries to link
    /// - `extra_flags`: raw linker flags
    pub(super) fn link_with_config(
        &self,
        object_files: &[PathBuf],
        output_path: &PathBuf,
        config: &LinkingConfig,
        needs_metal: bool,
    ) -> Result<()> {
        // Clone config and set output path
        let mut link_config = config.clone();
        link_config.output_path = output_path.clone();

        // Log configuration
        info!(
            "  Linker config: output={:?}, lto={:?}, use_lld={}, pic={}, strip={}",
            link_config.output_kind,
            link_config.lto,
            link_config.use_llvm_linker,
            link_config.pic,
            link_config.strip
        );

        let use_lld = link_config.use_llvm_linker
            && std::env::var_os("VERUM_USE_SYSTEM_LINKER").is_none();
        if use_lld {
            // Use FinalLinker with in-process LLD for AOT compilation. Metal
            // framework links flow through `link_config.extra_flags`
            // (gated upstream by the same `needs_metal` probe), so
            // the LLD path doesn't need an explicit `needs_metal`
            // parameter here.
            self.link_with_lld(object_files, &link_config)
        } else {
            // Fall back to system linker — Metal framework gating is
            // explicit since this path doesn't consume `extra_flags`.
            self.link_executable(object_files, output_path, needs_metal)
        }
    }

    /// Link object files using LLD via FinalLinker
    ///
    /// This method uses the FinalLinker from phases/linking.rs which provides:
    /// - LTO support (Thin/Full)
    /// - CBGR runtime integration
    /// - Multi-platform support (ELF, MachO, COFF, Wasm)
    pub(super) fn link_with_lld(
        &self,
        object_files: &[PathBuf],
        config: &LinkingConfig,
    ) -> Result<()> {
        // Convert PathBuf array to ObjectFile list
        let obj_files: List<ObjectFile> = object_files
            .iter()
            .map(|path| ObjectFile::from_path(path.clone()))
            .collect::<Result<Vec<_>>>()?
            .into();

        // Create FinalLinker with AOT tier
        let mut linker = FinalLinker::new(ExecutionTier::Aot, config.clone());

        // Set exported symbols
        if !config.exported_symbols.is_empty() {
            linker = linker.with_exported_symbols(config.exported_symbols.clone());
        }

        // Perform linking
        let binary = linker.link(obj_files)?;

        info!(
            "  LLD linking complete: {} ({} bytes)",
            binary.path.display(),
            binary.size
        );

        // Make executable on Unix systems
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if binary.executable {
                let mut perms = std::fs::metadata(&binary.path)?.permissions();
                perms.set_mode(0o755);
                std::fs::set_permissions(&binary.path, perms)?;
            }
        }

        Ok(())
    }
}

/// Compare the ABI axes after LLVM normalization. Vendor names and OS
/// deployment versions may differ on native builds. An explicit environment
/// (for example musl vs GNU) must agree with the driver default.
fn same_driver_abi(host: &str, target: &str) -> Result<bool> {
    use verum_ast::cfg::TargetConfig;
    use verum_codegen::llvm::verum_llvm::targets::{TargetMachine, TargetTriple};

    let resolve = |triple: &str| -> Result<TargetConfig> {
        let canonical = TargetMachine::normalize_triple(&TargetTriple::create(triple));
        Ok(TargetConfig::for_target(canonical.as_str().to_str()?))
    };
    let host = resolve(host)?;
    let target = resolve(target)?;
    fn arch(name: &str) -> &str {
        match name {
            "arm64" => "aarch64",
            "amd64" => "x86_64",
            other => other,
        }
    }
    Ok(
        arch(host.target_arch.as_str()) == arch(target.target_arch.as_str())
            && target.target_arch.as_str() != "unknown"
            && host.target_os == target.target_os
            && host.target_pointer_width == target.target_pointer_width
            && host.target_endian == target.target_endian
            && (target.target_env.is_empty() || target.target_env == host.target_env),
    )
}

/// Bridge `CompilerOptions.strip_symbols` / `.strip_debug` into the
/// linker's `LinkingConfig`. Manifest-set keys are OR'd with CLI
/// flags so a CLI override stacks on top of (rather than replaces)
/// the manifest's setting — matches the documented "CLI augments
/// manifest" semantic. `strip` is strictly stronger than
/// `strip_debug_only` (drops function names too); when both are
/// set, the linker honours `strip` and ignores `strip_debug_only`
/// at the cmd-line emission level.
fn apply_strip_options_to_linker_config(
    options: &crate::options::CompilerOptions,
    linker_config: &mut LinkingConfig,
) {
    linker_config.strip = linker_config.strip || options.strip_symbols;
    linker_config.strip_debug_only =
        linker_config.strip_debug_only || options.strip_debug;
}

/// Keep the CLI target and its no-libc ABI together for builds without a manifest.
fn apply_target_triple_to_linker_config(
    options: &crate::options::CompilerOptions,
    linker_config: &mut LinkingConfig,
) -> Result<()> {
    use verum_codegen::link::{NoLibcConfig, Platform};

    if let Some(ref triple) = options.target_triple {
        let platform = Platform::for_target(triple.as_str())?;
        linker_config.target_triple = Some(triple.clone());
        linker_config.no_libc_config = Some(NoLibcConfig::for_platform(platform));
        if platform == Platform::Embedded {
            linker_config.entry_point = None;
        }
    }
    Ok(())
}

#[cfg(test)]
mod strip_wiring_tests {
    use super::*;
    use crate::options::CompilerOptions;

    fn default_opts() -> CompilerOptions {
        CompilerOptions::default()
    }

    /// Pin: CLI `strip_symbols` flag flows into `LinkingConfig.strip`
    /// even when the manifest didn't set it. Closes the inert-defense
    /// pattern around the field.
    #[test]
    fn cli_strip_symbols_sets_linker_strip() {
        let mut linker = LinkingConfig::default();
        assert!(!linker.strip);
        let mut opts = default_opts();
        opts.strip_symbols = true;
        apply_strip_options_to_linker_config(&opts, &mut linker);
        assert!(linker.strip, "CLI strip_symbols=true must set linker.strip");
    }

    /// Pin: CLI `strip_debug` flag flows into
    /// `LinkingConfig.strip_debug_only`.
    #[test]
    fn cli_strip_debug_sets_linker_strip_debug_only() {
        let mut linker = LinkingConfig::default();
        assert!(!linker.strip_debug_only);
        let mut opts = default_opts();
        opts.strip_debug = true;
        apply_strip_options_to_linker_config(&opts, &mut linker);
        assert!(
            linker.strip_debug_only,
            "CLI strip_debug=true must set linker.strip_debug_only"
        );
    }

    /// Pin: CLI flag OR's with manifest setting — neither overrides
    /// the other. Mirrors the LTO wire-up's "CLI augments manifest"
    /// semantic.
    #[test]
    fn cli_or_with_manifest_strip_settings() {
        // Manifest already set strip; CLI doesn't override to false.
        let mut linker = LinkingConfig::default();
        linker.strip = true;
        let opts = default_opts(); // strip_symbols defaults to false
        apply_strip_options_to_linker_config(&opts, &mut linker);
        assert!(
            linker.strip,
            "manifest strip=true must persist when CLI doesn't override"
        );

        // Manifest didn't set strip; CLI doesn't either — both stay false.
        let mut linker = LinkingConfig::default();
        let opts = default_opts();
        apply_strip_options_to_linker_config(&opts, &mut linker);
        assert!(
            !linker.strip,
            "neither CLI nor manifest set strip — must remain false"
        );
    }
}

#[cfg(test)]
mod target_triple_wiring_tests {
    use super::*;
    use crate::options::CompilerOptions;
    use verum_codegen::link::Platform;
    use verum_common::Text;

    /// Pin: a CLI `--target` for a NON-host platform sets BOTH
    /// `LinkingConfig.target_triple` and `no_libc_config.platform` —
    /// driven through the exact wiring function `phase_generate_native`
    /// calls, not by constructing `NoLibcConfig::for_platform` in
    /// isolation (T0123's own acceptance text: an isolated constructor
    /// test "cannot detect an override that is never reached").
    ///
    /// Covers all three desktop platforms so the result cannot be a
    /// coincidental match with whatever OS is running this test.
    #[test]
    fn cli_target_triple_couples_no_libc_platform() {
        let cases: &[(&str, Platform)] = &[
            ("x86_64-unknown-linux-gnu", Platform::Linux),
            ("aarch64-apple-darwin", Platform::MacOS),
            ("x86_64-pc-windows-msvc", Platform::Windows),
            ("riscv64-unknown-elf", Platform::Embedded),
            ("armv7-none-eabi", Platform::Embedded),
        ];
        for (triple, expected_platform) in cases {
            // Start from the host-derived default — the exact starting
            // point `load_linker_config` returns when no Verum.toml is
            // present, which is the common CLI-only cross-build case.
            let mut linker = LinkingConfig::default();
            let mut opts = CompilerOptions::default();
            opts.target_triple = Some(Text::from(*triple));

            apply_target_triple_to_linker_config(&opts, &mut linker).unwrap();

            assert_eq!(
                linker.target_triple.as_ref().map(|t| t.as_str()),
                Some(*triple),
                "target_triple must be set to the requested triple {triple}"
            );
            let no_libc = linker
                .no_libc_config
                .as_ref()
                .expect("no_libc_config must remain Some after wiring");
            assert_eq!(
                no_libc.platform, *expected_platform,
                "no_libc_config.platform for {triple} must be {expected_platform:?}, \
                 not a host-derived value"
            );
        }
    }

    /// Pin: absent `--target`, wiring is a total no-op — the CLI
    /// control the team asked for. Proves the fix cannot regress a
    /// same-host / no-flag build.
    #[test]
    fn no_cli_target_triple_is_inert() {
        let baseline = LinkingConfig::default();
        let mut linker = LinkingConfig::default();
        let opts = CompilerOptions::default();
        assert!(
            opts.target_triple.is_none(),
            "precondition: default CompilerOptions has no --target"
        );

        apply_target_triple_to_linker_config(&opts, &mut linker).unwrap();

        assert_eq!(
            linker.target_triple.as_ref().map(|t| t.as_str()),
            baseline.target_triple.as_ref().map(|t| t.as_str()),
            "target_triple must be untouched when --target is absent"
        );
        assert_eq!(
            linker.no_libc_config.as_ref().map(|c| c.platform),
            baseline.no_libc_config.as_ref().map(|c| c.platform),
            "no_libc_config must be untouched when --target is absent"
        );
    }

    /// Pin: a CLI `--target` overrides a manifest-derived config that
    /// was already coupled to a DIFFERENT platform — CLI wins, matching
    /// how `link_executable` and the Metal-framework gate already treat
    /// `options.target_triple` as authoritative over `[linker].target`.
    #[test]
    fn cli_target_triple_overrides_manifest_derived_config() {
        use verum_codegen::link::NoLibcConfig;

        // Simulate what `ProjectConfig::to_linking_config` would have
        // produced from a manifest `[linker].target = "aarch64-apple-darwin"`.
        let mut linker = LinkingConfig::default();
        linker.target_triple = Some(Text::from("aarch64-apple-darwin"));
        linker.no_libc_config = Some(NoLibcConfig::for_platform(Platform::MacOS));

        let mut opts = CompilerOptions::default();
        opts.target_triple = Some(Text::from("x86_64-unknown-linux-gnu"));

        apply_target_triple_to_linker_config(&opts, &mut linker).unwrap();

        assert_eq!(
            linker.target_triple.as_ref().map(|t| t.as_str()),
            Some("x86_64-unknown-linux-gnu"),
            "CLI --target must override a manifest-derived target_triple"
        );
        assert_eq!(
            linker.no_libc_config.as_ref().map(|c| c.platform),
            Some(Platform::Linux),
            "CLI --target must override a manifest-derived no_libc_config platform"
        );
    }
}
