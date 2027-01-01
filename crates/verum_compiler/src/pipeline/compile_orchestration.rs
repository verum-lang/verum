//! Multi-file compilation orchestration.
//!
//! Extracted from `pipeline.rs` (#106 Phase 14). Houses the four
//! public entry points that drive compilation across discovered
//! source files:
//!
//!  * `compile_string` — single-source convenience for testing
//!  and simple use cases.
//!  * `compile_multi_pass` — three-pass architecture
//!  (parse → analyze → verify) over a Map of pre-parsed
//!  sources, with rayon-parallel per-module type checking
//!  and verification.
//!  * `compile_project` — discovers + parses + multi-passes
//!  all .vr files in the project tree.
//!  * `check_project` — type-check-only project flow that
//!  returns a CheckResult with diagnostics + statistics
//!  (used by IDEs, CI/CD, dev workflows).

use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use anyhow::{Context as AnyhowContext, Result};
use tracing::{debug, info, warn};

use verum_ast::{Module, decl::ItemKind};
use verum_common::{List, Map, Shared, Text};
use verum_diagnostics::DiagnosticBuilder;
use verum_fast_parser::VerumParser;
use verum_lexer::Lexer;
use verum_types::TypeChecker;

use crate::archive_ctx_loader::CheckedOperations;
use crate::hash::compute_item_hashes_from_module;
use crate::phases::type_error_to_diagnostic;

use super::{
    CheckResult, CompilationMode, CompilationPipeline, CompilerPass,
};

/// A successful project check returns stamped copies for this lowering only.
/// Never publish them in the session's parsed-source cache or use the entry
/// checker's span tables on a sibling. The same path and file ID can name
/// another revision by the time a consumer requests the body.
#[derive(Default)]
pub(super) struct CheckedSiblings {
    bodies: Map<Text, (Arc<Module>, Module)>,
    operations: CheckedOperations,
}

impl CheckedSiblings {
    pub(super) fn take(&mut self, owner: &Text, parsed: &Arc<Module>) -> Result<Module> {
        let Some((original, checked)) = self.bodies.remove(owner) else {
            anyhow::bail!("missing checked sibling for {owner}");
        };
        anyhow::ensure!(
            Arc::ptr_eq(&original, parsed),
            "source changed after checking sibling {owner}"
        );
        Ok(checked)
    }

    pub(super) fn finish(self) -> Result<CheckedOperations> {
        anyhow::ensure!(self.bodies.is_empty(), "checked sibling missing from codegen inputs");
        Ok(self.operations)
    }
}

impl<'s> CompilationPipeline<'s> {
    /// Compile a string of source code (simple API)
    ///
    /// This is a convenience method for testing and simple use cases.
    /// It compiles the given source code as a single module.
    pub fn compile_string(&mut self, source: &str) -> Result<()> {
        if self.mode == CompilationMode::Interpret {
            self.session.begin_execution();
        }
        let start = Instant::now();

        info!("Compiling source string ({} bytes)", source.len());

        // Parse first, then load only the reachable stdlib slice
        // (T0827 — same shape as run_full_compilation).
        let temp_path = PathBuf::from("<string>");
        let file_id = self
            .session
            .load_source_string(source, temp_path.clone())
            .context("Failed to load source string")?;

        // Parse
        let mut module = self.phase_parse(file_id)?;

        let reachable = if std::env::var("VERUM_FULL_STDLIB").is_ok() {
            None
        } else {
            crate::stdlib_reachability::compute_reachable_stdlib_modules(&module)
        };
        self.load_stdlib_modules_scoped(reachable.as_ref())?;

        // Type check
        self.check_single_entry(&module, None)?;
        self.apply_resolved_call_targets(&mut module);

        // Dependency analysis (validates against target constraints)
        self.phase_dependency_analysis(&module)?;

        // Verify refinements if enabled
        if self.session.options().verify_mode.use_smt() {
            self.phase_verify(&module)?;
        }

        // CBGR analysis
        self.phase_cbgr_analysis(&module)?;

        // The interpreter validates immediately before lowering. Other
        // in-memory modes still owe the caller a complete source verdict.
        if self.mode != CompilationMode::Interpret {
            self.validate_execution_inputs(&module)?;
        }
        match self.mode {
            CompilationMode::Interpret => {
                let siblings = self.check_loaded_project_siblings(&module)?;
                self.phase_interpret(&module, List::new(), siblings)?;
            }
            CompilationMode::Check => {
                info!("Check-only mode: skipping interpretation");
            }
            CompilationMode::Jit | CompilationMode::Aot => {
                info!("VBC → LLVM compilation: use run_vbc_jit/run_vbc_aot methods");
            }
            CompilationMode::MlirJit | CompilationMode::MlirAot => {
                info!("MLIR compilation: use run_mlir_jit/run_mlir_aot methods");
            }
        }

        let elapsed = start.elapsed();
        info!("Compilation completed in {:.2}s", elapsed.as_secs_f64());

        Ok(())
    }

    /// Compile an in-memory source string to a runnable `VbcModule` through the
    /// FULL frontend — including `phase_type_check`'s stdlib type setup and type
    /// inference — but WITHOUT executing it.
    ///
    /// This is the compiler the embedded scripting engine (`core.script`) uses:
    /// routing scripts through `phase_type_check` (the same path `verum run`
    /// takes) is what gives them array-literal-as-`List` typing, closure
    /// parameter / deref inference (`|acc, x| acc + *x`), and generic stdlib
    /// construction (`Map.new()`) — none of which the codegen-only
    /// `single_module::compile_module_with_stdlib` path can resolve.
    pub fn compile_string_to_vbc(
        &mut self,
        source: &str,
    ) -> Result<std::sync::Arc<verum_vbc::module::VbcModule>> {
        // Frontend (mirrors `run_interpreter`'s essential pre-execution
        // phases). STDLIB-LOAD-COST (T0827): parse FIRST — the parse
        // needs no stdlib — so the mount closure is known and the
        // stdlib load materialises only the reachable slice instead
        // of all ~2300 modules. Same shape as run_full_compilation.
        // VERUM_TRACE_PHASES=1: per-phase wall-clock breakdown on
        // stderr — the cold-start budget instrument (perf-parity bar).
        let timing = std::env::var("VERUM_TRACE_PHASES").is_ok();
        macro_rules! lap {
            ($t:ident, $label:expr) => {
                if timing {
                    eprintln!("[phase] {:<28} {:>8.1}ms", $label, $t.elapsed().as_secs_f64() * 1e3);
                }
                #[allow(unused_assignments)]
                let $t = std::time::Instant::now();
                let _ = &$t;
            };
        }
        let t = std::time::Instant::now();
        let temp_path = PathBuf::from("<script>");
        let file_id = self
            .session
            .load_source_string(source, temp_path.clone())
            .context("Failed to load script source")?;
        let mut module = self.phase_parse(file_id)?;
        lap!(t, "parse");
        let reachable = if std::env::var("VERUM_FULL_STDLIB").is_ok() {
            None
        } else {
            crate::stdlib_reachability::compute_reachable_stdlib_modules(&module)
        };
        lap!(t, "stdlib reachability");
        self.load_stdlib_modules_scoped(reachable.as_ref())?;
        lap!(t, "stdlib load (scoped)");
        if std::env::var("VERUM_FULL_STDLIB").is_err() {
            self.clear_non_compilable_stdlib_modules(Some(&module));
        }
        self.phase_safety_gate(&module)?;
        lap!(t, "safety gate");
        let siblings = self.check_codegen_unit(&mut module)?;
        lap!(t, "type check");
        self.phase_cbgr_analysis(&module)?;
        lap!(t, "cbgr analysis");

        // Codegen: AST → VBC with the embedded stdlib archive linked.
        self.validate_execution_inputs(&module)?;
        let vbc = self.compile_ast_to_vbc(&module, siblings)?;
        lap!(t, "codegen + archive link");
        self.session.record_compiled_vbc(vbc.clone());
        Ok(vbc)
    }

    /// Infer the type of `probe_expr` in the context of `source` (used by the
    /// interactive REPL's `:type` command) using the full scoped stdlib +
    /// `TypeChecker` frontend without generating bytecode.
    pub fn infer_script_expr_type(
        &mut self,
        source: &str,
        probe_expr: verum_ast::Expr,
    ) -> Result<verum_common::Text> {
        let temp_path = PathBuf::from("<repl>");
        let file_id = self
            .session
            .load_source_string(source, temp_path)
            .context("Failed to load REPL source")?;
        let module = self.phase_parse(file_id)?;
        let reachable = if std::env::var("VERUM_FULL_STDLIB").is_ok() {
            None
        } else {
            crate::stdlib_reachability::compute_reachable_stdlib_modules(&module)
        };
        self.load_stdlib_modules_scoped(reachable.as_ref())?;
        if std::env::var("VERUM_FULL_STDLIB").is_err() {
            self.clear_non_compilable_stdlib_modules(Some(&module));
        }
        self.phase_safety_gate(&module)?;
        self.repl_type_probe = Some(probe_expr);
        self.repl_type_probe_result = None;
        self.check_single_entry(&module, None)?;
        self.repl_type_probe_result
            .take()
            .ok_or_else(|| anyhow::anyhow!("type inference did not produce a result"))
    }

    // compile_core + parse_stdlib_module_files + register_stdlib_types_globally
    // + compile_core_module_from_ast + is_forward_reference_to_later_module
    // + merge_stdlib_vbc_modules + build_stdlib_archive extracted to
    // crate::pipeline::stdlib_bootstrap (#106 Phase 8 — pipeline.rs split).

    /// Run multi-pass compilation on multiple source files.
    ///
    /// This is the main entry point for the multi-pass architecture.
    /// It processes all source files through three distinct passes.
    pub fn compile_multi_pass(&mut self, sources: &Map<Text, Text>) -> Result<()> {
        let start = Instant::now();

        info!(
            "Starting multi-pass compilation for {} source(s)",
            sources.len()
        );

        // PHASE 0: stdlib Compilation & Preparation (runs once, cached)
        self.phase0_stdlib_preparation()?;

        // PASS 1: Parse and Register
        self.current_pass = CompilerPass::Pass1Registration;
        info!("Pass 1: Registration phase");

        for (path, source) in sources.iter() {
            debug!("  Registering meta declarations from: {}", path.as_str());
            let module = self.parse_and_register(path, source)?;
            self.check_documentation(&module)?;
            self.modules.insert(path.clone(), Arc::new(module));
        }
        self.session.abort_if_errors()?;

        // Check for circular dependencies
        if let Err(e) = self.meta_registry.check_circular_dependencies() {
            return Err(anyhow::anyhow!("Circular dependency detected: {}", e));
        }

        info!(
            "  Registered {} meta functions and {} macros",
            self.meta_registry.all_meta_functions().len(),
            self.meta_registry.all_macros().len()
        );

        // PASS 1.5: Register modules in session registry for cross-file resolution.
        // This builds export tables and allows types to be resolved across files.
        //
        // #109 lazy stdlib monomorphization — compute the transitive
        // closure of stdlib modules referenced by ANY user source's
        // mount tree (plus the implicit prelude) and pass it to the
        // filtered registration helper. Stdlib modules outside the
        // closure skip ModuleInfo creation; the lazy resolver picks
        // them up if a downstream phase walks into them. Opt-out via
        // `VERUM_FULL_STDLIB=1`.
        info!("Pass 1.5: Module registration for cross-file resolution");
        let user_paths_vec: Vec<Text> = sources.keys().cloned().collect();
        let reachable = self.compute_user_reachable_stdlib(&user_paths_vec);
        self.register_modules_for_cross_file_resolution_filtered(reachable.as_ref())?;

        // PASS 2: Staged Compilation with Caching
        // Uses StagedPipeline for N-level metaprogramming with fine-grained caching.
        // Falls back to simple expand_module() on errors for robustness.
        // N-level staging: meta(N) generates meta(N-1) code with dependency tracking.
        self.current_pass = CompilerPass::Pass2Expansion;
        info!("Pass 2: Staged compilation with caching");

        // Collect module paths — filtered through the reachability
        // closure so Pass 2 / 2.5 / 2.75 / 3 / 4 all skip stdlib
        // modules outside the user's mount tree. User modules (paths
        // not under `core.*`) are always retained.
        let module_paths: List<Text> = if let Some(ref reachable_set) = reachable {
            self.modules
                .keys()
                .filter(|p| {
                    let s = p.as_str();
                    let is_stdlib = s == "core" || s.starts_with("core.");
                    !is_stdlib || reachable_set.contains(s)
                })
                .cloned()
                .collect()
        } else {
            self.modules.keys().cloned().collect()
        };
        if let Some(ref reachable_set) = reachable {
            let total = self.modules.len();
            let kept = module_paths.len();
            info!(
                "  Pass 2 working set: {} modules retained from {} loaded ({} pruned by #109 reachability)",
                kept,
                total,
                total - kept,
            );
            // Drop unused borrow to silence the linter — the filter set
            // is consumed by the closure above; we only need the count.
            let _ = reachable_set;
        }
        let mut total_cache_hits = 0u64;
        let mut total_meta_executions = 0u64;

        for path in &module_paths {
            debug!("  Staged compilation for: {}", path.as_str());

            if let Some(module_rc) = self.modules.get(path).cloned() {
                let module = (*module_rc).clone();

                // Reset staged pipeline for this module (keeps config, clears state)
                self.staged_pipeline.reset();

                // Import meta functions from main registry into staged pipeline
                self.staged_pipeline
                    .import_from_registry(&self.meta_registry, &module);

                // Execute staged compilation
                match self.staged_pipeline.compile(module) {
                    Ok(result) => {
                        // Emit diagnostics from staged compilation
                        for diag in result.diagnostics.iter() {
                            self.session.emit_diagnostic(diag.clone());
                        }

                        // Accumulate statistics
                        let stats = &result.stats;
                        total_cache_hits += stats.cache_hits.values().copied().sum::<u32>() as u64;
                        total_meta_executions += stats.total_meta_executions as u64;

                        debug!(
                            "    Staged compilation: {} stages, {} meta executions, {} cache hits",
                            stats.stages_processed,
                            stats.total_meta_executions,
                            stats.cache_hits.values().copied().sum::<u32>()
                        );

                        // Update module with expanded version (runtime_code from staged result)
                        self.modules
                            .insert(path.clone(), Arc::new(result.runtime_code));
                    }
                    Err(e) => {
                        // Fallback to simple expansion on staged compilation error
                        warn!(
                            "  Staged compilation failed for {}, falling back to simple expansion: {}",
                            path.as_str(),
                            e
                        );

                        // Clone module again for fallback (original was consumed)
                        if let Some(module_rc) = self.modules.get(path) {
                            let mut fallback_module = (**module_rc).clone();
                            if let Err(expand_err) = self.expand_module(path, &mut fallback_module)
                            {
                                warn!("  Fallback expansion also failed: {}", expand_err);
                                return Err(expand_err);
                            }
                            self.modules.insert(path.clone(), Arc::new(fallback_module));
                        }
                    }
                }
            }
        }

        info!(
            "  Staged compilation complete: {} modules, {} cache hits, {} meta executions",
            module_paths.len(),
            total_cache_hits,
            total_meta_executions
        );

        // PASS 2.5: Compute Item Hashes for Incremental Compilation
        // This enables fine-grained change detection (signature vs body changes).
        // Incremental: item-level hashes distinguish signature vs body changes.
        for path in &module_paths {
            if let Some(module_rc) = self.modules.get(path) {
                let hashes = compute_item_hashes_from_module(module_rc.as_ref());
                let file_path = PathBuf::from(path.as_str());
                self.incremental_compiler
                    .update_item_hashes(file_path, hashes);
            }
        }
        debug!(
            "  Computed item hashes for {} modules (incremental: {} cached)",
            module_paths.len(),
            self.incremental_compiler.stats().item_hashes_cached
        );

        // PASS 2.75: Compute Fine-Grained Incremental Sets
        // This determines which modules need full recompilation vs. verification-only.
        // - Signature changes → full recompilation of dependents
        // - Body-only changes → verification-only of dependents (skip type checking)
        // Signature changes trigger full recompilation; body-only changes allow skip.
        let file_paths: Vec<PathBuf> = module_paths
            .iter()
            .map(|p| PathBuf::from(p.as_str()))
            .collect();

        // Compute which modules need full recompilation vs. verification-only
        let (full_recompile_set, verify_only_set) = self
            .incremental_compiler
            .compute_incremental_sets_fine_grained(&file_paths, |path| {
                // Find the module for this path and compute its hashes
                let path_text = Text::from(path.to_string_lossy().to_string());
                self.modules
                    .get(&path_text)
                    .map(|module_rc| compute_item_hashes_from_module(module_rc.as_ref()))
            });

        // Convert back to Text paths for lookup
        let full_recompile: HashSet<Text> = full_recompile_set
            .iter()
            .map(|p| Text::from(p.to_string_lossy().to_string()))
            .collect();
        let verify_only: HashSet<Text> = verify_only_set
            .iter()
            .map(|p| Text::from(p.to_string_lossy().to_string()))
            .collect();

        if !verify_only.is_empty() {
            info!(
                "  Incremental: {} modules for full analysis, {} modules for verification-only",
                full_recompile.len(),
                verify_only.len()
            );
            debug!(
                "  Verification-only modules: {:?}",
                verify_only.iter().map(|t| t.as_str()).collect::<Vec<_>>()
            );
        }

        // PASS 3: Semantic Analysis (parallel, #101)
        //

        // Skip analysis for verification-only modules (they reuse cached
        // type check results). This is the key optimization: when only the
        // implementation of a dependency changed (not its signature), we
        // don't need to re-type-check dependent modules.
        //

        // Parallelism rationale: each call to `analyze_module` constructs
        // its own `TypeChecker` and never writes back to `Compiler` state
        // — every "mutation" routes through `Session::emit_diagnostic`
        // (lock-free SegQueue post-#105) or `Session::abort_if_errors`
        // (atomic counter). The shared `module_registry` and
        // `lazy_resolver` are `Arc<{RwLock,Mutex}<…>>`, so inter-thread
        // access is the lock primitives' problem, not ours. Reads of
        // `self.modules` / `self.collected_contexts` are pure HashMap /
        // List iteration with no concurrent writers in this phase.
        //

        // Opt-out: `VERUM_NO_PARALLEL_ANALYZE=1` falls back to the
        // sequential loop. Useful for debugging non-deterministic
        // diagnostic ordering or pinning down a parallel-only regression.
        self.current_pass = CompilerPass::Pass3Analysis;
        info!("Pass 3: Analysis phase");

        let parallel_analyze = std::env::var("VERUM_NO_PARALLEL_ANALYZE").is_err();

        // Pre-collect (path, module) pairs in topological order so we
        // can hand the parallel iterator a self-contained work list and
        // keep the hot-path closure free of HashMap lookups.
        self.mounted_proof_types.clear();
        let verify = self.session.options().verify_mode.use_smt();
        let mut analysis_workset: List<_> = module_paths.iter().filter_map(|path| {
            let module = self.modules.get(path)?;
            // A cached body can still refer to a different external record.
            // Refresh the bindings of verify-only theorem files before Pass 4.
            if verify_only.contains(path) && !(verify && module.items.iter().any(|item| {
                matches!(item.kind, ItemKind::Theorem(_) | ItemKind::Lemma(_) | ItemKind::Corollary(_))
            })) {
                return None;
            }
            Some((path, Arc::clone(module), super::MountedProofTypes::new()))
        }).collect();

        // Workers own disjoint output slots. Publish only after the entire
        // analysis pass succeeds, regardless of the parallel schedule.
        let analyze = |(path, module, bindings): &mut (&Text, Arc<Module>, super::MountedProofTypes)| -> Result<()> {
            debug!("  Analyzing: {}", path.as_str());
            *bindings = self.analyze_module(path, module)?;
            Ok(())
        };
        if parallel_analyze && analysis_workset.len() > 1 {
            use rayon::prelude::*;
            analysis_workset.as_mut_slice().par_iter_mut().try_for_each(analyze)?;
        } else {
            analysis_workset.iter_mut().try_for_each(analyze)?;
        }
        for (_, module, bindings) in analysis_workset {
            if !bindings.is_empty() {
                self.mounted_proof_types.insert(module.file_id, bindings);
            }
        }

        // Phase 4: Refinement verification (if enabled)
        // IMPORTANT: Run verification for BOTH full recompile AND verification-only modules.
        // Even if types didn't change, implementation changes may violate contracts.
        if self.session.options().verify_mode.use_smt() {
            // Combine full recompile and verify-only sets for verification
            let modules_to_verify: HashSet<&Text> = module_paths
                .iter()
                .filter(|p| full_recompile.contains(*p) || verify_only.contains(*p))
                .collect();

            if !modules_to_verify.is_empty() {
                info!(
                    "Pass 4: Verification phase ({} modules, {} verify-only)",
                    modules_to_verify.len(),
                    verify_only.len()
                );
            }

            // Parallel per-module verification (#100). `phase_verify`
            // is `&self` post-#100 audit and constructs its SMT
            // contexts (Z3 + CVC5) per call, so each rayon worker
            // owns its solver state. Inner per-function loop is also
            // parallel; the two layers compose into work-stealing
            // across both axes when project has multiple modules.
            let verify_workset: Vec<(Text, Arc<Module>)> = module_paths
                .iter()
                .filter(|path| modules_to_verify.contains(*path))
                .filter_map(|path| {
                    self.modules
                        .get(path)
                        .map(|module_rc| (path.clone(), Arc::clone(module_rc)))
                })
                .collect();

            let parallel_verify_outer = std::env::var("VERUM_NO_PARALLEL_VERIFY").is_err();

            if parallel_verify_outer && verify_workset.len() > 1 {
                use rayon::prelude::*;
                debug!(
                    "  Verifying {} modules in parallel (rayon outer)",
                    verify_workset.len()
                );
                verify_workset
                    .par_iter()
                    .try_for_each(|(path, module)| -> Result<()> {
                        debug!("  Verifying: {}", path.as_str());
                        self.phase_verify(module)
                    })?;
            } else {
                for (path, module) in &verify_workset {
                    debug!("  Verifying: {}", path.as_str());
                    self.phase_verify(module)?;
                }
            }
        }

        let elapsed = start.elapsed();
        info!(
            "Multi-pass compilation completed in {:.2}s",
            elapsed.as_secs_f64()
        );

        Ok(())
    }

    /// Compile a multi-file project by discovering all .vr files.
    ///
    /// This method uses the ModuleLoader to:
    /// 1. Discover all .vr files in the project directory
    /// 2. Load and parse each module
    /// 3. Register modules in the session's ModuleRegistry
    /// 4. Run multi-pass compilation
    ///
    /// Discovers .vr files following module-file mapping (foo.vr = module foo,
    /// foo/mod.vr = directory module). Registers in session's ModuleRegistry,
    /// then runs multi-pass compilation.
    ///
    /// Note: For deep recursion scenarios, ensure RUST_MIN_STACK is set
    /// appropriately (e.g., 16MB) in the build/test environment.
    pub fn compile_project(&mut self) -> Result<()> {
        let start = Instant::now();

        info!("Discovering project files...");
        let project_files = self.session.discover_project_files()?;

        if project_files.is_empty() {
            warn!("No .vr files found in project directory");
            return Ok(());
        }

        // STDLIB-LOAD-COST (T0827): prescan the user files with the
        // fast parser to learn the mount closure BEFORE the stdlib
        // load, so only the reachable slice materialises. The files
        // are parsed again below through the full pipeline — the fast
        // prescan is milliseconds against the hundreds of registrations
        // it prevents. Any unreadable/unparseable file yields None
        // (full registration): a broken closure must widen, not
        // narrow (unparseable-module-ships-as-silent-zero).
        let prescan_scope = prescan_stdlib_scope(&project_files);
        self.load_stdlib_modules_scoped(prescan_scope.as_ref())?;

        info!("Found {} .vr file(s)", project_files.len());

        // Load and parse all modules using ModuleLoader.
        //

        // File I/O is naturally parallel: each `read_to_string` is an
        // independent syscall, and OS schedulers exploit kernel-level
        // parallelism (epoll, io_uring) to overlap multiple reads
        // even on a single CPU. rayon's `par_iter` work-stealing
        // composes with the OS's read-ahead so wall-clock scales with
        // the slower of (cores, disk-throughput).
        //

        // Opt-out via `VERUM_NO_PARALLEL_READ=1` for diagnostic
        // ordering reproducibility in CI / regression triage.
        let parallel_read = std::env::var("VERUM_NO_PARALLEL_READ").is_err();
        let root_path = self.module_loader.root_path().to_path_buf();

        let to_module_entry = |file_path: &PathBuf| -> Result<(Text, Text)> {
            debug!("Loading module: {}", file_path.display());
            let source_text = std::fs::read_to_string(file_path)
                .with_context(|| format!("Failed to read file: {}", file_path.display()))?;

            let mut module_path_str = file_path
                .strip_prefix(&root_path)
                .unwrap_or(file_path)
                .with_extension("")
                .to_string_lossy()
                .replace(std::path::MAIN_SEPARATOR, ".");

            // Handle "mod" files — they represent their parent directory.
            // e.g., "domain.mod" -> "domain", "services.mod" -> "services"
            if module_path_str.ends_with(".mod") {
                module_path_str = module_path_str.trim_end_matches(".mod").to_string();
            } else if module_path_str == "mod" {
                module_path_str = String::new();
            }

            Ok((Text::from(module_path_str), Text::from(source_text)))
        };

        let entries: Vec<(Text, Text)> = if parallel_read && project_files.len() > 1 {
            use rayon::prelude::*;
            project_files
                .par_iter()
                .map(to_module_entry)
                .collect::<Result<Vec<_>>>()?
        } else {
            project_files
                .iter()
                .map(to_module_entry)
                .collect::<Result<Vec<_>>>()?
        };

        let mut sources = Map::new();
        for (k, v) in entries {
            sources.insert(k, v);
        }

        // Run multi-pass compilation on all discovered modules
        self.compile_multi_pass(&sources)?;

        let elapsed = start.elapsed();
        info!(
            "Project compilation completed in {:.2}s",
            elapsed.as_secs_f64()
        );

        Ok(())
    }

    /// Type-check a multi-file project without code generation.
    ///
    /// This method discovers all .vr files in the project directory and runs
    /// multi-pass type checking without generating any code. It's useful for:
    /// - IDE integration (quick feedback)
    /// - CI/CD pipelines (validation only)
    /// - Development workflows (check before run)
    ///
    /// Returns a CheckResult with diagnostics and statistics.
    ///
    /// Runs check-only mode: discovers modules, parses, type checks, but does
    /// not generate code. Returns diagnostics and statistics.
    ///
    /// Note: For deep recursion scenarios (type inference, import resolution,
    /// module dependency analysis), ensure RUST_MIN_STACK is set appropriately
    /// (e.g., 16MB) in the build/test environment.
    pub fn check_project(&mut self) -> Result<CheckResult> {
        let start = Instant::now();
        let mut phase = start;

        info!("Starting project-wide type checking...");

        // 1. Discover all .vr files in the project
        info!("Discovering project files...");
        let project_files = self.session.discover_project_files()?;

        if project_files.is_empty() {
            warn!("No .vr files found in project directory");
            return Ok(CheckResult::success(0, 0, start.elapsed()));
        }

        // STDLIB-LOAD-COST (T0827): collect external sources + project files first so
        // warm persistent CLI CheckCache hits (T5637 / M4C) can return before paying
        // stdlib prescan and archive loading costs.
        let external_sources = self.external_cog_sources()?;
        let mut prescan_files = project_files.clone();
        prescan_files.extend(external_sources.iter().map(|(_, path)| path.clone()));
        self.session.finish_phase("Project discovery", &mut phase);

        // The project root is the directory holding `verum.toml`, which
        // is what the module-path derivation measures paths against. The
        // loader's root may already point INTO `src/`, so walk up from a
        // discovered file until the manifest is found and fall back to
        // the loader's root when there is none.
        let manifest_dir: Option<PathBuf> = project_files.first().and_then(|f| {
            let mut dir = f.parent();
            while let Some(d) = dir {
                if Self::project_manifest_path(d).is_some() {
                    return Some(d.to_path_buf());
                }
                dir = d.parent();
            }
            None
        });
        let project_root: PathBuf = manifest_dir
            .clone()
            .unwrap_or_else(|| self.module_loader.root_path().to_path_buf());
        let cache_root: PathBuf = manifest_dir
            .clone()
            .or_else(|| {
                project_files
                    .first()
                    .and_then(|f| f.parent().map(|p| p.to_path_buf()))
            })
            .unwrap_or_else(|| project_root.clone());
        let manifest_path = manifest_dir
            .as_deref()
            .and_then(Self::project_manifest_path);
        let project_prefix = Self::project_prefix_for(&project_root);
        let project_root = project_root.as_path();

        // 2. Load all source files
        let mut sources = Map::new();
        // E_MODULE_PATH_COLLISION detector: track which file produced each
        // module path. Two filesystem rules (file-form `foo.vr` vs
        // directory-form `foo/mod.vr`) can both reach the same module
        // path; the silent-overwrite at `sources.insert(...)` would let
        // the second file win without warning, leaving the first file's
        // declarations unreachable.
        let mut path_to_source: std::collections::BTreeMap<String, PathBuf> =
            std::collections::BTreeMap::new();
        let mut collisions = List::new();

        for file_path in &project_files {
            debug!("Loading module: {}", file_path.display());

            // The module path this file DECLARES, derived the one way
            // (T0891/T0882/T0884). This pass used to derive it from the
            // file path alone — `src/lib.vr` became `lib` — while the
            // run path derived `demo.lib` from the cog name. So under
            // `verum check` a `mount demo.lib.{…}` resolved against a
            // registry that had never heard that name: every call into a
            // sibling stayed untyped, and the consequences surfaced as
            // unrelated-looking diagnostics — a complete match reported
            // non-exhaustive, a field reported missing on the wrong
            // type, a result rendered through a stdlib namesake's
            // return type.
            let module_path_str = Self::project_module_path_for(
                project_root,
                &project_prefix,
                file_path,
            );

            if let Some(prev) = path_to_source.get(&module_path_str) {
                collisions.push(Self::project_path_collision(&module_path_str, prev, file_path));
                continue;
            }
            let source_text = std::fs::read_to_string(file_path)
                .with_context(|| format!("Failed to read file: {}", file_path.display()))?;
            path_to_source.insert(module_path_str.clone(), file_path.clone());

            sources.insert(Text::from(module_path_str), Text::from(source_text));
        }

        // These sources take every project checking pass as well: parsing,
        // declaration validation, meta registration and body checking. Their
        // paths come from the resolver, never from the consumer's cwd.
        for (module_path, file_path) in external_sources {
            if let Some(previous) = path_to_source.get(module_path.as_str()) {
                anyhow::bail!(
                    "E_MODULE_PATH_COLLISION: module '{}' resolves to {} and {}",
                    module_path,
                    previous.display(),
                    file_path.display()
                );
            }
            let source = std::fs::read_to_string(&file_path).with_context(|| {
                format!(
                    "Cannot read external module '{}' at {}",
                    module_path,
                    file_path.display()
                )
            })?;
            path_to_source.insert(module_path.to_string(), file_path);
            sources.insert(module_path, source.into());
        }

        // M4C / T5637: Persistent CLI CheckCache — probe BEFORE loading stdlib.
        // Only probe when the session has no pre-existing errors and no module path
        // collisions. Note that `initial_error_count` / `initial_warning_count` for
        // user-project accounting MUST still be captured AFTER `load_stdlib_modules_scoped`
        // so source-only stdlib bootstrap diagnostics are never misattributed to user code.
        let pre_probe_error_count = self.session.error_count();
        let pre_probe_warning_count = self.session.warning_count();
        let check_cache_key = if self.mode == CompilationMode::Check
            && collisions.is_empty()
            && pre_probe_error_count == 0
        {
            super::check_cache::compute_check_cache_key(
                &sources,
                &path_to_source,
                self.session,
                &self.build_mode,
                manifest_path.as_deref(),
            )
        } else {
            None
        };
        if let Some(ref key) = check_cache_key
            && let Some(cached) = super::check_cache::load_check_cache(&cache_root, key)
        {
            for warning in cached.warnings {
                self.session.emit_diagnostic(warning);
            }
            let new_warnings = self.session.warning_count() - pre_probe_warning_count;
            let elapsed = start.elapsed();
            info!(
                "Type checking cache hit: {} file(s), {} type(s) in {:.2}ms",
                cached.files_checked,
                cached.types_inferred,
                elapsed.as_secs_f64() * 1e3
            );
            return Ok(CheckResult {
                files_checked: cached.files_checked,
                types_inferred: cached.types_inferred,
                warnings: new_warnings,
                errors: 0,
                user_errors: 0,
                elapsed,
            });
        }

        let prescan_scope = prescan_stdlib_scope(&prescan_files);
        self.load_stdlib_modules_scoped(prescan_scope.as_ref())?;
        self.session.finish_phase("Stdlib Loading", &mut phase);

        // Track the initial diagnostic count AFTER stdlib loading so user
        // error/warning counts exclude stdlib bootstrap diagnostics.
        let initial_error_count = self.session.error_count();
        let initial_warning_count = self.session.warning_count();
        let initial_diag_len = self.session.diagnostics().len();

        // Discovery runs before the stdlib baseline. Charge its errors to
        // the project and keep checking the remaining declarations and bodies.
        self.session.emit_diagnostics(collisions);

        info!("Found {} .vr file(s) to check", project_files.len());

        // 3. PHASE 0: stdlib Compilation & Preparation
        // CRITICAL: Skip stdlib compilation for check-only mode.
        // Type checking doesn't need compiled stdlib - it only needs type signatures
        // which are available from the AST and built-in type definitions.
        // This avoids expensive subprocess calls and Cargo compilation.
        if self.mode != CompilationMode::Check {
            if let Err(e) = self.phase0_stdlib_preparation() {
                debug!(
                    "Skipping stdlib preparation (not required for this mode): {}",
                    e
                );
            }
        } else {
            debug!(
                "Phase 0: Skipped for check-only mode (type signatures available from built-ins)"
            );
        }

        self.session.finish_phase("Source loading", &mut phase);

        // 4. PASS 1: Parse and Register
        self.current_pass = CompilerPass::Pass1Registration;
        info!("Pass 1: Registration phase");

        let mut context_inputs = List::new();
        let parsed = sources.iter().try_for_each(|(path, source)| -> Result<()> {
            debug!("  Registering meta declarations from: {}", path.as_str());

            // Load source as a string (files are already loaded in sources map)
            let virtual_path = path_to_source.get(path.as_str())
                .expect("every source has its physical path").clone();
            let file_id = self
                .session
                .load_source_string(source.as_str(), virtual_path.clone())?;

            // Parse the module
            let lexer = Lexer::new(source.as_str(), file_id);
            let parser = VerumParser::new();
            let module_result = parser.parse_module(lexer, file_id);

            // T1025: drain the attribute-validation warnings the parse just
            // produced. Without this the validator runs and its answer is
            // discarded — the same silence one layer in, and harder to see
            // because the code now LOOKS wired. Drained before the match so a
            // module that failed to parse still reports what it saw.
            for warning in parser.take_attr_warnings() {
                let message = match &warning.hint {
                    Some(hint) => format!("{} — {}", warning.message, hint),
                    None => warning.message.as_str().to_string(),
                };
                let diag = DiagnosticBuilder::warning()
                    .code(warning.code.as_str())
                    .message(message)
                    .span(crate::phases::ast_span_to_diagnostic_span(
                        warning.span,
                        Some(self.session),
                    ))
                    .build();
                self.session.emit_diagnostic(diag);
            }

            match module_result {
                Ok(mut module) => {
                    // Apply @cfg conditional compilation filtering
                    let cfg_evaluator = self.session.cfg_evaluator();
                    crate::owned_source_semantics::prepare_source_module(&mut module, cfg_evaluator, self.session.language_features().meta.derive)?;

                    // Declaration-level checks — see `on_module_parsed`
                    // for why they live behind one carrier. This loop
                    // parses with its own `VerumParser` rather than
                    // through `phase_parse`, which is how it came to
                    // miss the architectural phase entirely (T0834).
                    self.on_module_parsed(&module)?;

                    // Implicit prelude — user compiles only; stdlib
                    // bootstrap defines the prelude itself.
                    if matches!(self.build_mode, crate::pipeline::BuildMode::Normal) {
                        crate::pipeline::inject_implicit_prelude_mount(&mut module);
                    }

                    // Register meta functions and macros
                    for item in &module.items {
                        match &item.kind {
                            ItemKind::Function(func) if func.is_meta => {
                                // Register meta function
                                if let Err(e) = self
                                    .meta_registry
                                    .register_meta_function(&Text::from(path.as_str()), func)
                                {
                                    let diag = DiagnosticBuilder::error()
                                        .message(format!("Failed to register meta function: {}", e))
                                        .build();
                                    self.session.emit_diagnostic(diag);
                                }
                            }
                            ItemKind::Meta(_meta_decl) => {
                                // Register macro
                                debug!("  Found macro declaration (registration pending)");
                            }
                            _ => {
                                // Other items don't need registration
                            }
                        }
                    }

                    // Header validation at every
                    // user-source parse_module site. The
                    // virtual_path is a PathBuf reflecting the
                    // logical source path; pass it through to the
                    // validator so dangling forward-decls and
                    // inline-vs-filesystem overlaps surface here too.
                    let header_warnings =
                        verum_modules::loader::validate_module_headers_against_filesystem(
                            &virtual_path,
                            &module,
                        );
                    for warning in header_warnings {
                        let diag = DiagnosticBuilder::warning()
                            .code(warning.code())
                            .message(warning.message())
                            .build();
                        self.session.emit_diagnostic(diag);
                    }

                    if self.mode == CompilationMode::Check {
                        context_inputs.push(path);
                    }
                    self.modules.insert(path.clone(), Arc::new(module));
                }
                Err(errors) => {
                    // Emit parse errors as diagnostics but continue with other modules
                    for error in errors {
                        let diag = DiagnosticBuilder::error()
                            .message(format!("Parse error: {}", error))
                            .build();
                        self.session.emit_diagnostic(diag);
                    }
                    debug!("  Skipping module {} due to parse errors", path.as_str());
                }
            }
            Ok(())
        });

        info!(
            "  Registered {} meta functions and {} macros",
            self.meta_registry.all_meta_functions().len(),
            self.meta_registry.all_macros().len()
        );

        // 4.5 PASS 1.5: Register modules for cross-file resolution
        // This builds export tables and extracts contexts/protocols for cross-file resolution
        // Build export tables (public items) and extract contexts/protocols
        // for cross-file resolution. Enables `using [Context]` across file boundaries.
        info!("Pass 1.5: Module registration for cross-file resolution");
        let registration = self.register_modules_for_cross_file_resolution();

        // Phase 4c needs the complete mount registry and the same source
        // identity as type checking, even for files without a module header.
        // Diagnose each successfully parsed check input exactly once, before
        // propagating a failure in another file or in registration. Build
        // runs this phase separately in its own validation pipeline.
        for path in context_inputs {
            if let Some(module) = self.modules.get(path) {
                self.check_context_for_owner(module, path.as_str());
            }
        }
        parsed?;
        if let Err(e) = self.meta_registry.check_circular_dependencies() {
            return Err(anyhow::anyhow!("Circular dependency detected: {}", e));
        }
        registration?;

        self.session.finish_phase("Parsing and registration", &mut phase);

        // 5. PASS 2: Staged Compilation with Caching
        // Uses StagedPipeline for N-level metaprogramming with fine-grained caching.
        // Falls back to simple expand_module() on errors for robustness.
        // N-level staging: meta(N) generates meta(N-1) code with dependency tracking.
        self.current_pass = CompilerPass::Pass2Expansion;
        info!("Pass 2: Staged compilation with caching");

        // Each discovered source, including installed cog sources, owns a body to check.
        // The spelling of its module name has no bearing on that obligation.
        let mut total_cache_hits = 0u64;
        let mut total_meta_executions = 0u64;

        for path in sources.keys() {
            debug!("  Staged compilation for: {}", path.as_str());

            if let Some(module_rc) = self.modules.get(path).cloned() {
                let module = (*module_rc).clone();

                // Reset staged pipeline for this module (keeps config, clears state)
                self.staged_pipeline.reset();

                // Import meta functions from main registry into staged pipeline
                self.staged_pipeline
                    .import_from_registry(&self.meta_registry, &module);

                // Execute staged compilation
                match self.staged_pipeline.compile(module) {
                    Ok(result) => {
                        // Emit diagnostics from staged compilation
                        for diag in result.diagnostics.iter() {
                            self.session.emit_diagnostic(diag.clone());
                        }

                        // Accumulate statistics
                        let stats = &result.stats;
                        total_cache_hits += stats.cache_hits.values().copied().sum::<u32>() as u64;
                        total_meta_executions += stats.total_meta_executions as u64;

                        debug!(
                            "    Staged compilation: {} stages, {} meta executions, {} cache hits",
                            stats.stages_processed,
                            stats.total_meta_executions,
                            stats.cache_hits.values().copied().sum::<u32>()
                        );

                        // Update module with expanded version (runtime_code from staged result)
                        self.modules
                            .insert(path.clone(), Arc::new(result.runtime_code));
                    }
                    Err(e) => {
                        // Fallback to simple expansion on staged compilation error
                        warn!(
                            "  Staged compilation failed for {}, falling back to simple expansion: {}",
                            path.as_str(),
                            e
                        );

                        // Clone module again for fallback (original was consumed)
                        if let Some(module_rc) = self.modules.get(path) {
                            let mut fallback_module = (**module_rc).clone();
                            if let Err(expand_err) = self.expand_module(path, &mut fallback_module)
                            {
                                warn!("  Fallback expansion also failed: {}", expand_err);
                                return Err(expand_err);
                            }
                            self.modules.insert(path.clone(), Arc::new(fallback_module));
                        }
                    }
                }
            }
        }

        info!(
            "  Staged compilation complete: {} modules, {} cache hits, {} meta executions",
            sources.len(),
            total_cache_hits,
            total_meta_executions
        );

        // PASS 2.5: Compute Item Hashes for Incremental Compilation
        // This enables fine-grained change detection (signature vs body changes).
        // Incremental: item-level hashes distinguish signature vs body changes.
        for (path, module_rc) in &self.modules {
            let hashes = compute_item_hashes_from_module(module_rc.as_ref());
            let file_path = PathBuf::from(path.as_str());
            self.incremental_compiler.update_item_hashes(file_path, hashes);
        }
        debug!(
            "  Computed item hashes for {} modules (incremental: {} cached)",
            self.modules.len(),
            self.incremental_compiler.stats().item_hashes_cached
        );

        self.session.finish_phase("Staged compilation", &mut phase);

        // 6. PASS 3: Type Checking with Import Resolution
        self.current_pass = CompilerPass::Pass3Analysis;
        info!("Pass 3: Type checking phase");

        // Track total types inferred across all modules
        let mut total_types_inferred = 0;

        // Create shared inherent_methods map for order-independent method resolution
        // This enables methods registered in one module's implement blocks to be
        // visible to all other modules, regardless of compilation order.
        // Order-independent method resolution: methods in implement blocks are shared
        // across all modules regardless of compilation order.
        let shared_inherent_methods = Shared::new(parking_lot::RwLock::new(Map::new()));

        // All module checkers inspect the same immutable release metadata.
        // Prepare declaration ownership and lookup indexes once for this check.
        let library = self.stdlib_metadata.get().map(|metadata| {
            verum_types::CoreMetadataSnapshot::prepare_from_index(
                metadata.clone(), &verum_types::AnalysisControl::default(),
            )
        }).transpose()?;

        // Sort for deterministic iteration (self.modules is a HashMap).
        // Shallower (fewer-dot) module keys come first so top-level stdlib
        // functions beat nested-module helpers when short names collide.
        let mut stdlib_entries: Vec<_> = self
            .modules
            .iter()
            .filter(|(path, _)| !sources.contains_key(*path))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        stdlib_entries.sort_by(|(a, _), (b, _)| {
            let depth_a = a.as_str().matches('.').count();
            let depth_b = b.as_str().matches('.').count();
            depth_a
                .cmp(&depth_b)
                .then_with(|| a.as_str().cmp(b.as_str()))
        });

        for path in sources.keys() {
            debug!("  Type checking: {}", path.as_str());
            // Clone Arc (cheap) to release borrow before calling mutable method
            let module_rc = self.modules.get(path).map(Arc::clone);
            if let Some(module) = module_rc {
                // Create type checker with shared inherent_methods for cross-module visibility
                let mut checker = TypeChecker::with_shared_methods(shared_inherent_methods.clone());

                let registry = self.configure_checker_inputs(&mut checker);

                // Register built-in types and functions
                checker.register_builtins();

                // MODULE-IDENTITY-1 (T0236): install this module's path
                // as the checker's CURRENT module identity (single
                // authority) — the item-check loop re-resolves
                // `ItemKind::Mount` items against
                // `self.current_module_path`, and leaving the default
                // `cog` there makes relative (`super.`/`self.`) mounts
                // mint a SECOND import-source spelling for the same
                // target module, tripping the false `E602: ambiguous
                // name`.  See the twin comment in
                // `phases_orchestration.rs::phase_type_check`.
                if !path.as_str().is_empty() {
                    checker.set_current_module_path(path.as_str());
                }

                if let Some(library) = &library {
                    checker.set_core_snapshot(library);
                }
                self.register_checker_declarations(&mut checker, &module)?;

                // Multi-pass type checking:
                // Pass 0: Process imports to register imported types and functions
                // This must happen before type declarations to handle cross-file types
                // Cross-module name resolution: process imports before type declarations.
                //
                // **Recursive walk.**  Earlier this pass iterated only the
                // top level of `module.items`, so any `mount X.Y.Z`
                // declaration that the parser placed INSIDE a nested
                // `ItemKind::Module(...)` body — which happens whenever
                // the user file's own `module foo;` declaration produces
                // a wrapper that absorbs subsequent items — was silently
                // skipped, and the imported names never landed in the
                // checker's environment.  The recursive walk fixes this
                // class of multi-file-only "type not found" failures
                // without changing single-file semantics.
                fn process_imports_recursive(
                    checker: &mut TypeChecker,
                    items: &[verum_ast::Item],
                    current_module_path: &str,
                    registry: &verum_common::Shared<
                        parking_lot::RwLock<verum_modules::ModuleRegistry>,
                    >,
                    session: &crate::session::Session,
                ) {
                    for item in items {
                        match &item.kind {
                            verum_ast::ItemKind::Mount(import) => {
                                // Cloned PER MOUNT, not once for the walk.
                                // A single snapshot taken before the walk
                                // also breaks the deadlock, and silently
                                // costs freshness: a module registered by an
                                // earlier mount would be invisible to a later
                                // one, turning a hang into a sporadic E401
                                // that depends on the ORDER of mount lines.
                                // The sibling repair in
                                // `phases_orchestration.rs` says the same in
                                // its own comment — "so a module registered
                                // by an earlier mount is visible to a later
                                // one".
                                let registry_snapshot = registry.read().clone();
                                if let Err(type_error) = checker.process_import(
                                    import,
                                    current_module_path,
                                    &registry_snapshot,
                                ) {
                                    let diag = type_error_to_diagnostic(&type_error, Some(session));
                                    session.emit_diagnostic(diag);
                                }
                            }
                            verum_ast::ItemKind::Module(m) => {
                                if let verum_common::Maybe::Some(inner_items) = &m.items {
                                    // Recurse into nested module bodies so
                                    // mounts inside a wrapping `module foo {
                                    // ... }` block are processed too.  The
                                    // nested module's own canonical path is
                                    // `current.<name>` but for IMPORT
                                    // purposes (resolving `super` / `self`)
                                    // we keep the OUTER current_module_path
                                    // so relative imports stay anchored to
                                    // the file's identity.
                                    process_imports_recursive(
                                        checker,
                                        inner_items.as_slice(),
                                        current_module_path,
                                        registry,
                                        session,
                                    );
                                }
                            }
                            _ => {}
                        }
                    }
                }
                // The read guard must NOT live across this call. Written as
                // `&registry.read()` the temporary guard survives to the end
                // of the statement — that is, for the whole recursive import
                // walk — and deep inside it `import_item_from_module_body`
                // takes `session_registry.write()` to record a lazily loaded
                // module (modules.rs:3258). Same lock, one thread, reader
                // still held: `wait_for_readers` never returns.
                //
                // Measured on the registry corpus: `verum check` ran 25
                // minutes for 8.9 s of CPU at 0% and 828 MB resident, and
                // `sample` put all 4 428 samples in
                // `RawRwLock::lock_exclusive_slow -> wait_for_readers`.
                // The guard has been in argument position since 2026-05-08
                // (a66e1a369); it only became reachable once the lazy load
                // started firing inside this walk, which is why a hang shows
                // up on a large project and never on a small one.
                //
                // A snapshot costs one clone per module and releases the
                // reader immediately.
                process_imports_recursive(
                    &mut checker,
                    module.items.as_slice(),
                    path.as_str(),
                    &registry,
                    self.session,
                );

                checker.prepare_checked_count_file(&module);

                // Pass 0: Pre-register all inline modules
                // This enables cross-module imports even when modules are declared after
                // the modules that import from them.
                // Pre-register inline modules for order-independent cross-module imports.
                for item in &module.items {
                    if let verum_ast::ItemKind::Module(module_decl) = &item.kind {
                        checker.pre_register_module_public(module_decl, "cog");
                    }
                }

                // ═══════════════════════════════════════════════════════════════
                // PRE-PASS: Register stdlib module declarations into type checker.
                // Without this, the TypeChecker only has built-in primitives and
                // cannot resolve stdlib types referenced in user code.
                // ═══════════════════════════════════════════════════════════════
                // Preserve the user-file module path so we can restore it after
                // stdlib registration transiently rebinds it per-module.
                let saved_module_path = checker.current_module_path().clone();

                if !stdlib_entries.is_empty() {
                    if self.stdlib_metadata.is_none() {
                        checker.prepare_source_library_types(&stdlib_entries);

                        // S1: Register stdlib function signatures
                        for (module_path, stdlib_mod) in &stdlib_entries {
                            checker.set_current_module_path(module_path.clone());
                            // ALIAS-VS-MARKER scope (#41).
                            checker.set_alias_scope_from_items(&stdlib_mod.items);
                            for item in &stdlib_mod.items {
                                if let verum_ast::ItemKind::Function(func) = &item.kind {
                                    if !checker.is_function_preregistered(func.name.name.as_str()) {
                                        let _ = checker.register_function_signature(func);
                                    }
                                }
                            }
                        }
                        // S2: Register stdlib protocols
                        for (module_path, stdlib_mod) in &stdlib_entries {
                            checker.set_current_module_path(module_path.clone());
                            // ALIAS-VS-MARKER scope (#41).
                            checker.set_alias_scope_from_items(&stdlib_mod.items);
                            for item in &stdlib_mod.items {
                                if let verum_ast::ItemKind::Protocol(protocol_decl) = &item.kind {
                                    let _ = checker.register_protocol(protocol_decl);
                                }
                            }
                        }
                    }

                    // S3: ALWAYS register stdlib impl blocks (module-scoped so
                    // method signatures reference the *declaring* module's
                    // same-named types).
                    checker.prepare_source_library_implementations(&stdlib_entries);
                }

                // Restore the user-file module path so subsequent passes
                // (user type / impl / function registration) run in the right
                // resolution scope.
                checker.set_current_module_path(saved_module_path);

                // Signal transition to user code phase
                checker.set_user_code_phase();

                // Pass 1: Declare every local name before resolving any body.
                // A variant may carry a sibling record declared later in this
                // source module, just as on the standalone checker path.
                // Body registration stays strict for genuinely absent names.
                let mut declaration_errors = List::new();
                checker.register_all_type_names(&module.items);
                // ALIAS-VS-MARKER scope (#41).
                checker.set_alias_scope_from_items(&module.items);
                for item in &module.items {
                    if let verum_ast::ItemKind::Type(type_decl) = &item.kind {
                        if let Err(e) = checker.register_type_declaration(type_decl) {
                            let diag = type_error_to_diagnostic(&e, Some(self.session));
                            self.session.emit_diagnostic(diag);
                            declaration_errors.push(e);
                        }
                    }
                }

                // Pass 2: Register protocol declarations
                for item in &module.items {
                    if let verum_ast::ItemKind::Protocol(protocol_decl) = &item.kind {
                        if let Err(e) = checker.register_protocol(protocol_decl) {
                            let diag = type_error_to_diagnostic(&e, Some(self.session));
                            self.session.emit_diagnostic(diag);
                            declaration_errors.push(e);
                        }
                    }
                }

                // Pass 3: Register protocol implementations
                for item in &module.items {
                    if let verum_ast::ItemKind::Impl(impl_decl) = &item.kind {
                        if let Err(e) = checker.register_impl_block(impl_decl) {
                            let diag = type_error_to_diagnostic(&e, Some(self.session));
                            self.session.emit_diagnostic(diag);
                            declaration_errors.push(e);
                        }
                    }
                }

                // Pass 4: Register function signatures (enables forward references)
                let signature_errors = checker.register_module_functions(&module);
                for error in &signature_errors {
                    let diag = type_error_to_diagnostic(error, Some(self.session));
                    self.session.emit_diagnostic(diag);
                }

                declaration_errors.extend(signature_errors);

                // Pass 4.5: Register extern function signatures (FFI)
                for item in &module.items {
                    if let verum_ast::ItemKind::ExternBlock(extern_block) = &item.kind {
                        for func in &extern_block.functions {
                            if let Err(e) = checker.register_function_signature(func) {
                                let diag = type_error_to_diagnostic(&e, Some(self.session));
                                self.session.emit_diagnostic(diag);
                                declaration_errors.push(e);
                            }
                        }
                    }
                }

                // Pass 4.6: Pre-register const and static declarations (enables forward references)
                // Constants and statics defined after functions should still be visible in function bodies.
                checker.pre_register_module_storage(&module);

                // Enable lenient context validation for files with @test annotations.
                let has_test_annotation = module
                    .items
                    .iter()
                    .any(|item| item.attributes.iter().any(|attr| attr.is_named("test")))
                    || module
                        .items
                        .first()
                        .and_then(|item| self.session.get_source(item.span.file_id))
                        .map(|sf| {
                            sf.source.as_str().lines().take(10).any(|line| {
                                let trimmed = line.trim();
                                trimmed.starts_with("// @test:") || trimmed.starts_with("// @test ")
                            })
                        })
                        .unwrap_or(false);
                if has_test_annotation {
                    checker.context_resolver_mut().set_lenient_contexts(true);
                }

                // Pass 5: Type check all items
                for item in &module.items {
                    if let Some(type_error) = checker.body_diagnostic(item, &declaration_errors) {
                        let diag = type_error_to_diagnostic(&type_error, Some(self.session));
                        self.session.emit_diagnostic(diag);
                    }
                }

                // Recoverable body errors and direct warnings share an ordered stream.
                self.emit_checker_diagnostics(&mut checker);
                self.emit_deferred_type_errors(&mut checker);

                // Accumulate metrics
                let metrics = checker.metrics();
                total_types_inferred += metrics.synth_count + metrics.check_count;

                debug!(
                    "  Completed {} ({} synth, {} check, {} unify)",
                    path.as_str(),
                    metrics.synth_count,
                    metrics.check_count,
                    metrics.unify_count
                );
            }
        }

        self.session.finish_phase("Project type checking", &mut phase);
        let elapsed = start.elapsed();

        // Calculate diagnostics
        let final_error_count = self.session.error_count();
        let final_warning_count = self.session.warning_count();
        let new_errors = final_error_count - initial_error_count;
        let new_warnings = final_warning_count - initial_warning_count;

        // user_errors counts only errors from project files, not from
        // stdlib. Stdlib errors are tracked SEPARATELY in
        // `self.stdlib_errors` (a Vec local to the pipeline) and
        // intentionally never enter the session's diagnostic pool —
        // see `phase0_stdlib::run_phase0_stdlib_for_module` and the
        // `phases/phase0_stdlib.rs` paths that push to
        // `self.stdlib_errors` without calling `emit_diagnostic`.
        //

        // So `final_error_count - initial_error_count` already counts
        // ONLY user-file errors (the session sees just those). The
        // previous hardcoded `user_errors: 0` was a bug that silently
        // swallowed every user diagnostic: `check.rs:66` reads
        // `result.user_errors` to gate diagnostic display, so even
        // when `result.errors > 0`, the detailed error text never
        // reached the terminal because user_errors was 0.
        let user_errors = new_errors;

        // Create result
        let result = CheckResult {
            files_checked: sources.len(),
            types_inferred: total_types_inferred,
            warnings: new_warnings,
            errors: new_errors,
            user_errors,
            elapsed,
        };

        info!(
            "Type checking completed: {} file(s), {} type(s) in {:.2}s",
            result.files_checked,
            result.types_inferred,
            elapsed.as_secs_f64()
        );

        if result.errors > 0 {
            warn!("Type checking found {} error(s)", result.errors);
        } else {
            info!("Type checking succeeded with no errors");
            // M4C / T5637: Persist clean outcome (including any emitted warnings)
            // for subsequent warm `verum check` invocations. Errors are never cached.
            if let Some(key) = check_cache_key && result.user_errors == 0 {
                let warnings: Vec<verum_diagnostics::Diagnostic> = self
                    .session
                    .diagnostics()
                    .into_iter()
                    .skip(initial_diag_len)
                    .filter(|d| !d.is_error())
                    .collect();
                let entry = super::check_cache::CachedCheckEntry::new(
                    key,
                    result.files_checked,
                    result.types_inferred,
                    warnings,
                );
                super::check_cache::store_check_cache(&cache_root, &entry);
            }
        }

        Ok(result)
    }

    /// Retain diagnostics from both entry and siblings, even if the entry
    /// fails. Publish nothing until all the original source checks succeed.
    pub(super) fn check_codegen_unit(&mut self, module: &mut Module) -> Result<CheckedSiblings> {
        let checked = self.collect_codegen_unit(module);
        self.finish_unit_check(checked)
    }

    pub(super) fn collect_codegen_unit(&mut self, module: &mut Module) -> Result<CheckedSiblings> {
        let entry = self.phase_type_check(module, None);
        let siblings = self.collect_sibling_types(module);
        entry?;
        let mut siblings = siblings?;
        if !self.session.has_errors() {
            self.apply_resolved_call_targets(module);
            if let Some(types) = &self.type_registry {
                siblings.operations.record(module, |span| types.lookup_operation_type(span));
            }
        }
        Ok(siblings)
    }

    /// Finalize the unit once, even in runtime-only mode or when discovery
    /// left no siblings. Render accumulated diagnostics without hiding a
    /// hard failure behind the generic error count.
    pub(super) fn check_loaded_project_siblings(&mut self, entry: &Module) -> Result<CheckedSiblings> {
        let siblings = self.collect_sibling_types(entry);
        self.finish_unit_check(siblings)
    }

    fn finish_unit_check(&self, siblings: Result<CheckedSiblings>) -> Result<CheckedSiblings> {
        let diagnostics = self.session.abort_if_errors();
        let siblings = siblings?;
        diagnostics?;
        Ok(siblings)
    }

    /// Single-pass sibling typecheck for `run` / `run_interpreter` (T5583 / M3B-1).
    ///
    /// Replaces the duplicate throwaway `ensure_project_type_checked()` pre-pass
    /// (which re-discovered, re-parsed, re-projected stdlib, and re-checked every
    /// file including the entry module). Reads the already-parsed ASTs in
    /// `self.project_modules` and the already-populated `self.session.module_registry()`
    /// WITHOUT mutating `self.modules`, `self.project_modules`, the module registry,
    /// or any VBC function table — preserving T1119 soundness and preventing the
    /// cross-module sentinel `FunctionId` collision.
    ///
    /// Note: intentionally NOT named `phase_*` (see
    /// `scripts/ci/check_entry_points_agree_on_their_phases.py`).
    fn collect_sibling_types(&mut self, entry: &Module) -> Result<CheckedSiblings> {
        let mut checked = CheckedSiblings::default();
        if self.project_modules.is_empty() {
            return Ok(checked);
        }

        let mut siblings: Vec<(Text, Arc<Module>)> = self
            .project_modules
            .iter()
            .filter(|(_, m)| m.file_id != entry.file_id)
            .map(|(k, v)| (k.clone(), Arc::clone(v)))
            .collect();
        if siblings.is_empty() {
            return Ok(checked);
        }
        siblings.sort_by(|(a, _), (b, _)| a.as_str().cmp(b.as_str()));

        // Collect cross-file context declarations visible across entry and siblings
        // without mutating `self.collected_contexts`.
        let mut extra_contexts: Vec<Text> = Vec::new();
        for item in entry
            .items
            .iter()
            .chain(siblings.iter().flat_map(|(_, m)| m.items.iter()))
        {
            match &item.kind {
                ItemKind::Context(ctx) => extra_contexts.push(Text::from(ctx.name.name.as_str())),
                ItemKind::ContextGroup(grp) => {
                    extra_contexts.push(Text::from(grp.name.name.as_str()))
                }
                _ => {}
            }
        }

        let shared_inherent_methods = Shared::new(parking_lot::RwLock::new(Map::new()));
        let library = self
            .stdlib_metadata
            .get()
            .map(|metadata| {
                verum_types::CoreMetadataSnapshot::prepare_from_index(
                    metadata.clone(),
                    &verum_types::AnalysisControl::default(),
                )
            })
            .transpose()?;

        let mut stdlib_entries: Vec<(Text, Arc<Module>)> = self
            .modules
            .iter()
            .filter(|(path, _)| !self.project_modules.contains_key(*path))
            .map(|(k, v)| (k.clone(), Arc::clone(v)))
            .collect();
        stdlib_entries.sort_by(|(a, _), (b, _)| {
            let depth_a = a.as_str().matches('.').count();
            let depth_b = b.as_str().matches('.').count();
            depth_a
                .cmp(&depth_b)
                .then_with(|| a.as_str().cmp(b.as_str()))
        });

        // A single session, one embedded archive and a uniform declaration
        // prefix. Eligibility is checked per sibling so mixed projects still
        // reuse the prelude on eligible files without bypassing explicit mounts.
        let share_prelude_session = self.mode == CompilationMode::Interpret
            && siblings.len() > 1
            && self.stdlib_metadata.is_embedded()
            && self.stdlib_source_root().is_none();
        let session_registry = self.session.module_registry();
        let target_config = self.session.cfg_evaluator().config().clone();
        let protocols_cfg = &self.session.language_features().protocols;
        let coherence_mode = verum_types::protocol::CoherenceMode::from_manifest_str(
            protocols_cfg.coherence.as_str(),
        );
        let hkt_enabled = protocols_cfg.higher_kinded_protocols;
        let gat_enabled = protocols_cfg.generic_associated_types;
        let mut prelude: Option<verum_types::SiblingPrelude> = None;
        let mut prelude_hits = 0usize;
        let mut first_err: Option<anyhow::Error> = None;
        for (path, module) in &siblings {
            if let Err(err) = self.on_module_parsed(module)
                && first_err.is_none()
            {
                first_err = Some(err);
            }
            // A sibling's safety diagnostics belong to the project batch.
            self.collect_safety_diagnostics(module);
            self.validate_context_for_owner(module, path.as_str());

            let eligible = share_prelude_session
                && first_err.is_none()
                && !self.session.has_errors()
                && verum_types::SiblingPrelude::eligible(path.as_str(), module);

            // Fast-path: fork directly from the captured prelude without
            // allocating, configuring, and discarding a throwaway TypeChecker.
            let (mut checker, registry, reused) = if eligible
                && let Some(library) = &library
                && let Some(fork) = prelude.as_ref().and_then(|s| {
                    s.fork_direct(
                        path.as_str(),
                        module,
                        &session_registry,
                        Some(&self.lazy_resolver),
                        &shared_inherent_methods,
                        library,
                        &target_config,
                        hkt_enabled,
                        gat_enabled,
                        coherence_mode,
                    )
                })
            {
                prelude_hits += 1;
                (fork, session_registry.clone(), true)
            } else {
                let mut checker =
                    Box::new(TypeChecker::with_shared_methods(shared_inherent_methods.clone()));
                let registry = self.configure_checker_inputs(&mut checker);
                for ctx_name in &extra_contexts {
                    checker.register_protocol_as_context(ctx_name.clone());
                }
                checker.register_builtins();
                if !path.as_str().is_empty() {
                    checker.set_current_module_path(path.as_str());
                }
                if let Some(library) = &library {
                    checker.set_core_snapshot(library);
                }
                (checker, registry, false)
            };
            let has_proof_items = module.items.iter().any(|item| {
                matches!(
                    &item.kind,
                    verum_ast::ItemKind::Theorem(_)
                        | verum_ast::ItemKind::Lemma(_)
                        | verum_ast::ItemKind::Corollary(_)
                        | verum_ast::ItemKind::Axiom(_)
                        | verum_ast::ItemKind::Tactic(_)
                )
            });
            if has_proof_items {
                checker.enable_dependent_types();
                #[cfg(feature = "smt-verification")]
                checker.set_dependent_checker(Box::new(
                    verum_smt::dependent_backend::SmtDependentTypeChecker::new(),
                ));
            }
            fn process_sibling_imports(
                checker: &mut TypeChecker,
                items: &[verum_ast::Item],
                current_module_path: &str,
                registry: &verum_common::Shared<
                    parking_lot::RwLock<verum_modules::ModuleRegistry>,
                >,
                session: &crate::session::Session,
            ) -> bool {
                let mut complete = true;
                for item in items {
                    match &item.kind {
                        verum_ast::ItemKind::Mount(import) => {
                            let registry_snapshot = registry.read().clone();
                            if let Err(type_error) = checker.process_import(
                                import,
                                current_module_path,
                                &registry_snapshot,
                            ) {
                                complete = false;
                                let diag = type_error_to_diagnostic(&type_error, Some(session));
                                session.emit_diagnostic(diag);
                            }
                        }
                        verum_ast::ItemKind::Module(m) => {
                            if let verum_common::Maybe::Some(inner_items) = &m.items {
                                complete &= process_sibling_imports(
                                    checker,
                                    inner_items.as_slice(),
                                    current_module_path,
                                    registry,
                                    session,
                                );
                            }
                        }
                        _ => {}
                    }
                }
                complete
            }
            if !reused {
                let before = (eligible && prelude.is_none()).then(|| registry.read().clone());
                self.register_checker_declarations(&mut checker, module)?;
                let complete = process_sibling_imports(
                    &mut checker,
                    module.items.as_slice(),
                    path.as_str(),
                    &registry,
                    self.session,
                );
                if complete && !self.session.has_errors() && let Some(before) = before
                {
                    prelude = verum_types::SiblingPrelude::capture(&checker, module, &before);
                }
            }
            checker.prepare_checked_count_file(module);
            for item in &module.items {
                if let verum_ast::ItemKind::Module(module_decl) = &item.kind {
                    checker.pre_register_module_public(module_decl, "cog");
                }
            }

            let saved_module_path = checker.current_module_path().clone();
            if !stdlib_entries.is_empty() {
                if self.stdlib_metadata.is_none() {
                    checker.prepare_source_library_types(&stdlib_entries);
                    for (module_path, stdlib_mod) in &stdlib_entries {
                        checker.set_current_module_path(module_path.clone());
                        checker.set_alias_scope_from_items(&stdlib_mod.items);
                        for item in &stdlib_mod.items {
                            if let verum_ast::ItemKind::Function(func) = &item.kind
                                && !checker.is_function_preregistered(func.name.name.as_str())
                            {
                                let _ = checker.register_function_signature(func);
                            }
                        }
                    }
                    for (module_path, stdlib_mod) in &stdlib_entries {
                        checker.set_current_module_path(module_path.clone());
                        checker.set_alias_scope_from_items(&stdlib_mod.items);
                        for item in &stdlib_mod.items {
                            if let verum_ast::ItemKind::Protocol(protocol_decl) = &item.kind {
                                let _ = checker.register_protocol(protocol_decl);
                            }
                        }
                    }
                }
                checker.prepare_source_library_implementations(&stdlib_entries);
            }
            checker.set_current_module_path(saved_module_path);
            checker.set_user_code_phase();

            let mut declaration_errors = List::new();
            checker.register_all_type_names(&module.items);
            checker.set_alias_scope_from_items(&module.items);
            for item in &module.items {
                if let verum_ast::ItemKind::Type(type_decl) = &item.kind
                    && let Err(e) = checker.register_type_declaration(type_decl)
                {
                    let diag = type_error_to_diagnostic(&e, Some(self.session));
                    self.session.emit_diagnostic(diag);
                    declaration_errors.push(e);
                }
            }
            for item in &module.items {
                if let verum_ast::ItemKind::Protocol(protocol_decl) = &item.kind
                    && let Err(e) = checker.register_protocol(protocol_decl)
                {
                    let diag = type_error_to_diagnostic(&e, Some(self.session));
                    self.session.emit_diagnostic(diag);
                    declaration_errors.push(e);
                }
            }
            for item in &module.items {
                if let verum_ast::ItemKind::Impl(impl_decl) = &item.kind
                    && let Err(e) = checker.register_impl_block(impl_decl)
                {
                    let diag = type_error_to_diagnostic(&e, Some(self.session));
                    self.session.emit_diagnostic(diag);
                    declaration_errors.push(e);
                }
            }
            let signature_errors = checker.register_module_functions(module);
            for error in &signature_errors {
                let diag = type_error_to_diagnostic(error, Some(self.session));
                self.session.emit_diagnostic(diag);
            }
            declaration_errors.extend(signature_errors);
            for item in &module.items {
                if let verum_ast::ItemKind::ExternBlock(extern_block) = &item.kind {
                    for func in &extern_block.functions {
                        if let Err(e) = checker.register_function_signature(func) {
                            let diag = type_error_to_diagnostic(&e, Some(self.session));
                            self.session.emit_diagnostic(diag);
                            declaration_errors.push(e);
                        }
                    }
                }
            }
            checker.pre_register_module_storage(module);

            let has_test_annotation = module
                .items
                .iter()
                .any(|item| item.attributes.iter().any(|attr| attr.is_named("test")))
                || module
                    .items
                    .first()
                    .and_then(|item| self.session.get_source(item.span.file_id))
                    .map(|sf| {
                        sf.source.as_str().lines().take(10).any(|line| {
                            let trimmed = line.trim();
                            trimmed.starts_with("// @test:") || trimmed.starts_with("// @test ")
                        })
                    })
                    .unwrap_or(false);
            if has_test_annotation {
                checker.context_resolver_mut().set_lenient_contexts(true);
            }

            for item in &module.items {
                if let Some(type_error) = checker.body_diagnostic(item, &declaration_errors) {
                    let diag = type_error_to_diagnostic(&type_error, Some(self.session));
                    self.session.emit_diagnostic(diag);
                }
            }
            self.emit_checker_diagnostics(&mut checker);
            self.emit_deferred_type_errors(&mut checker);
            if first_err.is_none() && !self.session.has_errors() {
                // This checker still owns the table for exactly this AST.
                // Keep the copy local until every sibling has succeeded.
                let mut body = module.as_ref().clone();
                checker.commit_resolved_call_targets(&mut body);
                checked.operations.record(&body, |span| checker.checked_operation_type(span));
                checked.bodies.insert(path.clone(), (Arc::clone(module), body));
            }
        }

        if std::env::var_os("VERUM_TRACE_PHASES").is_some() {
            eprintln!(
                "[run_interpreter] sibling prelude hits {prelude_hits}/{} eligible={share_prelude_session} captured={}",
                siblings.len(), prelude.is_some(),
            );
        }
        if let Some(err) = first_err {
            return Err(err);
        }
        Ok(checked)
    }
}

/// T0827 — the mount-closure prescan: fast-parse each user file and
/// union the per-module stdlib reachability closures. `None` (= load
/// everything) when the env opt-out is set, any file fails to read or
/// parse, or any per-module closure is unavailable — a broken closure
/// must WIDEN the load, never narrow it.
fn prescan_stdlib_scope(
    project_files: &[PathBuf],
) -> Option<std::collections::HashSet<String>> {
    if std::env::var("VERUM_FULL_STDLIB").is_ok()
        || std::env::var("VERUM_NO_STDLIB_SCOPE").is_ok()
    {
        return None;
    }
    let parse_one = |path: &PathBuf| -> Option<Module> {
        let source = std::fs::read_to_string(path).ok()?;
        let mut module = verum_fast_parser::FastParser::new()
            .parse_module_str(&source, verum_ast::FileId::new(0))
            .ok()?;
        // The implicit prelude mount is injected before the real
        // parse below — mirror it here so the closure includes what
        // the prelude pulls in.
        crate::pipeline::inject_implicit_prelude_mount(&mut module);
        Some(module)
    };
    let modules: Vec<Module> = if project_files.len() >= 4 {
        use rayon::prelude::*;
        project_files
            .par_iter()
            .map(parse_one)
            .collect::<Option<Vec<_>>>()?
    } else {
        project_files
            .iter()
            .map(parse_one)
            .collect::<Option<Vec<_>>>()?
    };
    crate::stdlib_reachability::compute_reachable_stdlib_modules_batch(modules.iter())
}
