//! Phase orchestration cluster (safety gate → typecheck → verify
//! → context/send_sync/cbgr/ffi).
//!
//! Extracted from `pipeline.rs` (#106 Phase 23). Houses eight
//! phase orchestrator wrappers that drive the per-module
//! compilation lifecycle. Each wrapper either delegates to a
//! dedicated phase crate (`crate::phases::*`) or composes the
//! sub-pass set itself.
//!
//! Surface:
//!
//!  * `phase_safety_gate` — Phase 2.9 `[safety]` feature gates
//!  (unsafe blocks, `@ffi`, extern fn).
//!  * `phase_stdlib_lints` — pure-AST stdlib hazard linter
//!  (W05xx warning class).
//!  * `phase_type_check` — Phase 3 type checking
//!  (the largest single method at ~792 LOC; orchestrates
//!  every sub-pass from name registration through method
//!  dispatch).
//!  * `phase_dependency_analysis` — Phase 3.5 target-profile
//!  enforcement (no_std / no_alloc / embedded / cbgr_static_only).
//!  * `phase_verify` — Phase 4 refinement + theorem
//!  verification (Z3 + CVC5 portfolio).
//!  * `phase_context_validation` — Phase 4c context-system
//!  validation (negative constraints, provision checks).
//!  * `phase_send_sync_validation` — Phase 4d Send/Sync
//!  compile-time enforcement.
//!  * `phase_ffi_validation` — Phase 5b FFI boundary
//!  validation.

use std::time::Instant;

use anyhow::Result;
#[cfg(feature = "smt-verification")]
use colored::Colorize;
use tracing::{debug, info, warn};

use verum_ast::Module;
#[cfg(feature = "smt-verification")]
use verum_common::List;
use verum_diagnostics::{DiagnosticBuilder, Severity};
#[cfg(feature = "smt-verification")]
use verum_smt::{Context as SmtContext, CostTracker};
use verum_types::TypeChecker;

use crate::archive_ctx_loader::loadcost;
use crate::phases::type_error_to_diagnostic;

use super::CompilationPipeline;

enum ContextWarnings {
    Trace,
    Session,
}

/// Attribute consecutive preparation steps without reading the clock or
/// touching the thread-local trace buffer when load tracing is disabled.
/// Start a fresh sequence after independently timed declaration registration.
fn preparation_steps() -> impl FnMut(&'static str) {
    let mut previous = loadcost::enabled().then(Instant::now);
    move |stage| {
        if let Some(start) = &mut previous {
            loadcost::record(stage, start.elapsed());
            // Keep trace bookkeeping out of the next measured step.
            *start = Instant::now();
        }
    }
}

impl<'s> CompilationPipeline<'s> {
    /// Source registration records both successful and failed lookups. Install
    /// the session's registry before the first declaration can be elaborated,
    /// including declarations reached through builtins and archive aliases.
    pub(super) fn configure_checker_inputs(
        &self,
        checker: &mut TypeChecker,
    ) -> crate::owned_source_semantics::SourceRegistry {
        let registry = self.session.module_registry();
        checker.set_cfg_target(self.session.cfg_evaluator().config().clone());
        checker.set_module_registry(registry.clone());
        checker.set_lazy_resolver(self.lazy_resolver.clone());

        // The manifest governs registration, including the first declaration
        // reached via a builtin. Use the same policy for check and build.
        let protocols = &self.session.language_features().protocols;
        checker.set_protocol_coherence_mode(
            verum_types::protocol::CoherenceMode::from_manifest_str(protocols.coherence.as_str()),
        );
        checker.set_higher_kinded_protocols_enabled(protocols.higher_kinded_protocols);
        checker.set_generic_associated_types_enabled(protocols.generic_associated_types);

        // A signature loaded through a type alias can already refer to a
        // context. Declare names before elaborating any of those signatures.
        for name in &self.collected_contexts {
            checker.register_protocol_as_context(name.clone());
        }
        if let Some(metadata) = self.stdlib_metadata.get() {
            for name in metadata.context_decl_nodes().keys().chain(metadata.context_declarations()) {
                checker.register_protocol_as_context(name.clone());
            }
        }
        registry
    }

    /// Keep the file, project check and multi-file compile paths in step.
    /// The caller has installed the registry, builtins and metadata snapshot.
    pub(super) fn register_checker_declarations(
        &self,
        checker: &mut TypeChecker,
        module: &Module,
    ) -> Result<()> {
        let Some(metadata) = self.stdlib_metadata.get() else {
            return Ok(());
        };
        // Include constructors in value position and lazy receiver lookup.
        loadcost::timed("tc_stdlib_types_for_module", || {
            checker.register_stdlib_types_for_module(module)
        });
        loadcost::timed("tc_blanket_impls", || {
            self.seed_typechecker_protocols(checker)
        })?;
        loadcost::timed("tc_stdlib_context_headers", || {
            for (name, decl) in metadata.context_decl_nodes() {
                checker.register_archived_context(name.clone(), decl.clone());
            }
        });
        Ok(())
    }

    /// Declaration well-formedness is independent of the verification mode
    /// and safety policy. Validate entry and sibling modules before checking
    /// their bodies. Inline modules do not get a separate pipeline invocation.
    pub(super) fn diagnose_attribute_targets(&self, module: &Module) -> usize {
        use verum_ast::ItemKind;

        // Keep source order with one iterator per level of module nesting.
        let mut parents = verum_common::List::new();
        let mut items = module.items.iter();
        let mut rejected = 0usize;
        loop {
            let Some(item) = items.next() else {
                let Some(parent) = parents.pop() else { break };
                items = parent;
                continue;
            };
            let function = match &item.kind {
                ItemKind::Module(child) => {
                    if let Some(nested) = &child.items {
                        parents.push(items);
                        items = nested.iter();
                    }
                    continue;
                }
                ItemKind::Function(function) => function,
                _ => continue,
            };
            // The parser attaches function attributes to FunctionDecl.
            for attr in &function.attributes {
                if attr.name.as_str() != "repr" {
                    continue;
                }
                rejected += 1;
                self.session.emit_diagnostic(
                    verum_diagnostics::DiagnosticBuilder::error()
                        .message("`@repr` controls type layout and cannot be applied to a function")
                        .span(crate::phases::ast_span_to_diagnostic_span(
                            attr.span,
                            Some(self.session),
                        ))
                        .help("Move `@repr` to the type declaration or remove it")
                        .build(),
                );
            }
        }
        rejected
    }

    pub(super) fn validate_safety_gate_local(
        session: &crate::Session,
        module: &Module,
    ) -> (verum_common::List<verum_diagnostics::Diagnostic>, usize) {
        let features = session.language_features();
        // The policy owns the permissive fast path. Duplicating only some of
        // its flags here previously bypassed elevated MLS and strict FFI.
        let policy = crate::phases::safety_gate::SafetyPolicy::from_features(&features.safety);
        let diags = crate::phases::safety_gate::check_safety_at(
            std::slice::from_ref(module),
            policy,
            Some(session),
        );
        let errors = diags.iter().filter(|diagnostic| diagnostic.is_error()).count();
        (diags, errors)
    }

    pub(super) fn collect_safety_diagnostics(&self, module: &Module) -> usize {
        let (diags, errors) = Self::validate_safety_gate_local(self.session, module);
        self.session.emit_diagnostics(diags);
        errors
    }

    pub(super) fn phase_safety_gate(&self, module: &Module) -> Result<()> {
        if self.collect_safety_diagnostics(module) > 0 {
            // Use the common diagnostic gate so early refusals retain their
            // actual reason and source information in every entry point.
            return self.diagnostic_gate().map_err(|error| error.context("safety gate rejected source"));
        }
        Ok(())
    }

    /// Stdlib-hazard lint pass.
    ///
    /// Pure AST walk; runs before type checking so the user sees
    /// W05xx warnings even when the module has type errors that
    /// would stop the pipeline at `phase_type_check`. Findings
    /// are emitted as warning-level diagnostics and never fail
    /// the build (the lint's `default_level()` is `Warn`); CI
    /// teams that want stricter enforcement set `-Dmap_get_hazard`
    /// in their lint configuration.
    pub(super) fn phase_stdlib_lints(&self, module: &Module) {
        use crate::lint::{StdlibLintFinding, walk_module_for_stdlib_hazards};
        let findings: Vec<StdlibLintFinding> = walk_module_for_stdlib_hazards(module);
        for finding in findings {
            let summary_text = finding.lint.summary();
            let diag = verum_diagnostics::DiagnosticBuilder::warning()
                .code(finding.lint.warning_code())
                .message(format!("{} (`{}`)", summary_text, finding.lint.name()))
                .span(crate::phases::ast_span_to_diagnostic_span(
                    finding.span,
                    None,
                ))
                .help(
                    "Prefer `get_optional(key)` for presence semantics or \
                     `get_or(key, default)` for an explicit fallback.",
                )
                .build();
            self.session.emit_diagnostic(diag);
        }
    }

    /// Phase 3: Type checking.
    ///
    /// Resolution side-table from inference is drained into
    /// `self.resolved_call_targets` for the caller to apply via
    /// `apply_resolved_call_targets(&mut module)` once it has
    /// mutable access to the AST (#91/#95 fast path — codegen reads
    /// `Expr::resolved_call_target` to skip the legacy 7-step
    /// name-resolution cascade).  Splitting into "type-check (&Mod)"
    /// + "apply (&mut Mod)" keeps the immutable-AST contract every
    /// other phase relies on while still routing the typechecker's
    /// resolutions to the AST without &mut plumbing through eight
    /// upstream phases.
    pub(super) fn check_single_entry(&mut self, module: &Module, core_owner: Option<&str>) -> Result<()> {
        self.phase_type_check(module, core_owner)?;
        self.session.abort_if_errors()
    }

    /// Collect diagnostics. The owner of the check unit reports them once,
    /// after the last independent module, before using any resolution data.
    pub(super) fn phase_type_check(&mut self, module: &Module, core_owner: Option<&str>) -> Result<()> {
        self.checked_project_entry = None;
        #[cfg(feature = "smt-verification")]
        self.mounted_proof_types.clear();
        debug!("Type checking module");

        // Direct AST clients may bypass parsing. Expansion may also introduce
        // declarations after the source module passed on_module_parsed.
        let rejected = self.diagnose_attribute_targets(module);
        anyhow::ensure!(rejected == 0, "{rejected} invalid attribute target(s)");

        // Safety-gate pre-pass. Still invoked here (in addition to the
        // callsites in run_interpreter / run_native_compilation) so any
        // pipeline entry point that jumps directly to type_check keeps
        // the gate active. Idempotent — running twice costs one extra
        // walk on the fast path (no violations).
        if self.collect_safety_diagnostics(module) > 0 {
            // The owner will reject this unit at its diagnostic boundary.
            return Ok(());
        }

        // Stdlib-hazard lint pass — AST-only, emits W05xx
        // warnings. Runs before type checking so users see the
        // hazards even when the module has unrelated type errors.
        self.phase_stdlib_lints(module);

        let start = Instant::now();

        // Mode selection:
        // - NormalBuild (stdlib_metadata = Some): Use pre-compiled stdlib types
        // - StdlibBootstrap (stdlib_metadata = None): Use builtins only
        let mut step = preparation_steps();
        let mut checker = match self.stdlib_metadata.get() {
            None if core_owner.is_some() => self.bootstrap_semantics().configured_checker(),
            Some(metadata) => {
                debug!(
                    "Phase 3: Using stdlib metadata index for type checking ({} types, loaded_shards={})",
                    metadata.type_count(),
                    metadata.loaded_shard_count()
                );
                TypeChecker::new_with_core_index(std::sync::Arc::clone(metadata))
            }
            None => {
                // Compiling stdlib itself - use minimal context
                TypeChecker::with_minimal_context()
            }
        };
        step("tc_new_with_core");

        let registry = self.configure_checker_inputs(&mut checker);
        step("tc_configure_inputs");

        // Computational properties for the whole module, seeded BEFORE
        // passes 0-4 — those register function signatures, and
        // registering a signature infers its body's properties. A fact
        // recorded after that is recorded too late (T0982, T0985).
        checker.seed_module_properties(&module.items);
        step("tc_module_properties");

        // Register built-in types and functions
        // NOTE: In NormalBuild mode, these may already be loaded from stdlib metadata,
        // but register_builtins() is idempotent and ensures core intrinsics are available.
        checker.register_builtins();
        step("tc_register_builtins");

        // Post-cycle-break (2026-04-24): `RefinementChecker` no longer
        // auto-constructs a Z3 backend. Install the concrete bridge from
        // `verum_smt` so refinement subsumption keeps working.
        #[cfg(feature = "smt-verification")]
        {
            checker.set_smt_backend(Box::new(
                verum_smt::refinement_backend::LazyRefinementZ3Backend::new(),
            ));
            step("tc_smt_backend");
        }

        // Enable lenient contexts if the module has meta functions with using clauses.
        // Meta contexts (MetaTypes, MetaRuntime, etc.) are handled at the meta evaluation
        // level, not at the runtime context level. Without lenient mode, @const blocks
        // that call meta functions with contexts would fail type checking.
        let has_meta_contexts = module.items.iter().any(|item| {
            if let verum_ast::ItemKind::Function(func) = &item.kind {
                func.is_meta && !func.contexts.is_empty()
            } else {
                false
            }
        });
        if has_meta_contexts {
            checker.set_lenient_contexts(true);
        }

        // ==============================================================
        // Dependent type pipeline activation (Phase A.5 — surgical)
        // ==============================================================
        //

        // Historical note: before this hook was added, the entire SMT-
        // based dependent type verification path in `verum_types` and
        // `verum_smt/src/dependent.rs` was dormant code — fully
        // implemented (~3700 LoC in verum_smt alone plus the full
        // `UniverseContext` solver at `verum_types/src/context.rs:681`)
        // but never switched on from the main compiler pipeline. It only
        // ran in isolated unit tests that called `enable_dependent_types`
        // explicitly. Production builds therefore silently bypassed it.
        //

        // This activation is deliberately **opportunistic**:
        //

        //  - If the module contains ANY declaration that uses dependent-
        //  type machinery (theorem / lemma / axiom / corollary /
        //  tactic items, or refinement predicates on function
        //  parameters / return types), we enable the checker's
        //  dependent type subsystem so Pi, Sigma, Eq and universe
        //  constraints are verified through SMT.
        //

        //  - Modules that do NOT use any of the above pay zero cost —
        //  the subsystem remains disabled and compilation is
        //  bit-identical to the pre-activation behaviour.
        //

        // This preserves backward compatibility with every existing
        // `.vr` source file while making dependent types available to
        // theorem-bearing modules without requiring any user flag.
        //

        // Detection criteria (keep in sync with proof_erasure in
        // `crates/verum_vbc/src/codegen/mod.rs:3232-3250`):
        //

        //  - `ItemKind::Theorem | Lemma | Corollary | Axiom | Tactic`
        //  always require dependent type checking (proof goals are
        //  type-level propositions).
        //

        // A future refinement may also scan for explicit Pi / Sigma /
        // refinement types in function signatures and enable the
        // subsystem only when needed; for now, "any proof item present"
        // is the conservative, opt-in trigger.
        //

        // Related: `crates/verum_types/src/infer.rs:3135`
        // (`enable_dependent_types`), `:3118` (`verify_dependent_type`),
        // `:4097` (`verify_dependent_type_constraint`), call sites at
        // `:19754, :20229, :20263, :20328`.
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
            debug!("Phase 3: Enabling dependent type checking (proof items detected)");
            // Post-cycle-break (2026-04-24): `enable_dependent_types()`
            // no longer auto-constructs a verifier. Inject the SMT-backed
            // implementation directly from `verum_smt`.
            checker.enable_dependent_types();
            #[cfg(feature = "smt-verification")]
            checker.set_dependent_checker(Box::new(
                verum_smt::dependent_backend::SmtDependentTypeChecker::new(),
            ));
        }

        step("tc_meta_and_proof_modes");
        if let Some(owner) = core_owner {
            // The selected source registry already contains the entry. Reuse
            // ordinary stdlib admission, retaining the checker for later phases.
            self.check_protocol_coherence(module, owner)?;
            self.check_profile_boundaries(module)?;
            step("tc_source_boundaries");
            let body_start = Instant::now();
            if let Err(diagnostics) = crate::owned_source_semantics::check_source_types(
                &mut checker, owner, module, &registry,
                |error| type_error_to_diagnostic(error, Some(self.session)),
            ) {
                self.session.emit_diagnostics(diagnostics);
                self.session.abort_if_errors()?;
                anyhow::bail!("source admission failed for {owner}");
            }
            return self.finish_entry_types(module, checker, owner.to_owned(), start, body_start);
        }
        self.register_checker_declarations(&mut checker, module)?;
        let mut step = preparation_steps();

        // Compute the current module path for resolving relative imports (self, super)
        // For single-file checking, we need to find the project's src root by looking
        // upward from the file location. The src root is typically:
        // - A directory named "src" that contains .vr files
        // - Or a directory containing Verum.toml
        // - Or the parent of "core/" for stdlib files
        // Resolve the input and source file in the same filesystem namespace.
        // In-memory entries still have a logical pathname when materialisation is absent.
        let source = self.session.get_source(module.file_id);
        let configured_input = &self.session.options().input;
        let inline = self.session.is_inline_source(module.file_id);
        let input = if inline || configured_input.as_os_str().is_empty() {
            source.as_ref().and_then(|source| source.path.as_deref())
                .unwrap_or_else(|| std::path::Path::new("."))
        } else {
            configured_input.as_path()
        };
        let prepared = self.session.script_project_for(module.file_id);
        let project_root = match prepared {
            Some(project) => project.location.identity.clone(),
            None if inline => input.to_owned(),
            None if configured_input.as_os_str().is_empty() => {
                crate::session::Session::entry_path_identity(input)?
            }
            None => input.canonicalize().or_else(|_| std::path::absolute(input))?,
        };
        let src_root = if inline {
            // Keep the label's stem for a headerless module without consulting its directory.
            project_root.parent().unwrap_or(project_root.as_path()).to_owned()
        } else if prepared.is_none() && project_root.is_dir() {
            let src_dir = project_root.join("src");
            if src_dir.exists() && src_dir.is_dir() {
                src_dir
            } else {
                project_root.clone()
            }
        } else {
            // Single file: walk up the directory tree to find src root
            // The src root is typically a directory named "src" or a directory
            // that contains Verum.toml (project root's src subdirectory)
            let mut current = project_root.parent().map(|p| p.to_path_buf());
            let mut found_src = None;

            while let Some(dir) = current {
                // Check if this directory is named "src"
                if dir.file_name().map(|n| n == "src").unwrap_or(false) {
                    found_src = Some(dir.clone());
                    break;
                }
                // Check if parent has a Verum.toml (meaning this is inside a project)
                if let Some(parent) = dir.parent() {
                    let is_package = match prepared {
                        Some(project) => project.location.lookup_boundary() == Some(parent),
                        None => Self::project_manifest_path(parent).is_some(),
                    };
                    if is_package {
                        // Special case: if the parent directory is named "core", this
                        // is a stdlib file. Use core/'s parent as the src_root so that
                        // file_path_to_module_path produces paths like "core.async".
                        if parent.file_name().map(|n| n == "core").unwrap_or(false) {
                            if let Some(grandparent) = parent.parent() {
                                found_src = Some(grandparent.to_path_buf());
                                break;
                            }
                        }
                        // Match the loader's ownership boundary for a standalone entry.
                        // Otherwise an unrelated ancestor can give the file a synthetic
                        // module path such as specs.core.math.entry, shadowing core mounts.
                        if !project_root
                            .parent()
                            .is_some_and(|directory| Self::owns_source_dir(parent, directory))
                        {
                            break;
                        }
                        // This directory (or "src" subdirectory) is the source root
                        let src_dir = parent.join("src");
                        if src_dir.exists() && src_dir.is_dir() {
                            found_src = Some(src_dir);
                        } else {
                            found_src = Some(dir.clone());
                        }
                        break;
                    }
                }
                current = dir.parent().map(|p| p.to_path_buf());
            }

            found_src.unwrap_or_else(|| {
                // Fallback: use the file's parent directory
                project_root
                    .parent()
                    .map(|p| p.to_path_buf())
                    .unwrap_or(project_root.clone())
            })
        };

        step("tc_source_root");
        // The entry is intentionally absent from the sibling compilation queue.
        // Its own lexical declarations and mounts still belong to the registry
        // used for type checking, under the same owner as in check_project.
        let mut current_module_path_str = String::new();
        if let Some(source) = source
            && let Some(file_path) = &source.path
        {
            let entry = match prepared {
                Some(project) => project.location.identity.clone(),
                None if inline || configured_input.as_os_str().is_empty() => project_root.clone(),
                None => file_path.canonicalize().or_else(|_| std::path::absolute(file_path))?,
            };
            current_module_path_str = if let Some(owner) = self.entry_owner_for_path(module, &entry) {
                owner.to_string()
            } else if let Some(explicit) = verum_vbc::codegen::VbcCodegen::resolve_full_module_path(module, "") {
                explicit
            } else {
                verum_modules::ModulePath::for_source_file(&src_root, "", &entry).to_string()
            };
            let path = verum_modules::ModulePath::from_str(&current_module_path_str);
            // Declaration authority cannot let a differently named file replace
            // an already loaded source unit under the same explicit owner.
            if let Some(existing) = registry.read().get_by_path(&current_module_path_str) {
                let same_unit = matches!(
                    (self.source_unit_identity(&existing.ast), self.source_unit_identity(module)),
                    (Some(previous), Some(current)) if previous == current
                );
                anyhow::ensure!(
                    same_unit && self.same_source_snapshot(existing.file_id, module.file_id),
                    "conflicting source parts for owner {current_module_path_str}"
                );
            }
            step("tc_entry_identity");
            let id = registry.read().allocate_id();
            let exports = verum_modules::extract_exports_from_module(module, id, &path)?;
            step("tc_entry_exports");
            let mut info = verum_modules::ModuleInfo::new(
                id, path, module.clone(), module.file_id, source.source.clone(),
            );
            info.exports = exports;
            registry.write().register(info);
        }

        // MODULE-IDENTITY-1 (T0236): install the computed module path as
        // the checker's CURRENT module identity, not just a local passed
        // to `process_import` below.  The checker field is the single
        // authority every later pass reads — in particular the main
        // check loop re-processes `ItemKind::Mount` items through
        // `check_import`, which resolves relative (`super.`/`self.`)
        // mount paths against `self.current_module_path`.  When the
        // field stayed at the default `cog` while Pass 0 used the real
        // path (e.g. `core.math.simple`), the SAME mount minted TWO
        // import-source spellings for the same target file
        // (`cog.core.math.tensor` from Pass 0 vs `cog.tensor` from the
        // check loop), and the ambiguity check reported a false
        // `E602: ambiguous name` on every name a stdlib file imports
        // relatively — making 27 theorem-bearing core/ files
        // unverifiable standalone.  One identity ⇒ both passes mint the
        // same source string ⇒ the existing exact-string dedup
        // collapses them.  Pinned by
        // `verum_compiler/tests/mount_ambiguity_code_tests.rs`.
        if !current_module_path_str.is_empty() {
            checker.set_current_module_path(current_module_path_str.as_str());
        }
        step("tc_entry_registry");

        // Load imported modules into the registry for single-file checking.
        // This ensures that imported types, functions, and contexts are available
        // for type checking. Without this, imports like `import super.contexts.{Database}`
        // would fail because the imported module wouldn't be in the registry.
        debug!(
            "Single-file type check: src_root={:?}, current_module_path={}",
            src_root, current_module_path_str
        );
        let mut loaded_paths = std::collections::HashSet::new();
        if let Err(e) = self.load_imported_modules(
            module,
            &current_module_path_str,
            &src_root,
            &mut loaded_paths,
        ) {
            // The registry may suffice for recovery. The missing tail of
            // the import search rules out replay on a later invocation.
            self.session.replay_inputs().mark_incomplete();
            warn!("Error loading imported modules: {}", e);
        }
        debug!(
            "Loaded {} imported modules, collected {} contexts",
            loaded_paths.len(),
            self.collected_contexts.len()
        );
        step("tc_load_imported_modules");

        // Re-register cross-file contexts after loading imported modules
        // (new contexts may have been discovered)
        for context_name in &self.collected_contexts {
            checker.register_protocol_as_context(context_name.clone());
        }
        step("tc_imported_contexts");

        checker.prepare_checked_count_file(module);
        step("tc_checked_count_file");

        // Shared declaration preparation retains the compiler's existing inline
        // root and stdlib pass boundary; imports finish before local signatures.
        let t_passes = std::time::Instant::now();
        for error in checker.prepare_module_imports(module, "cog") {
            let diag = type_error_to_diagnostic(&error, Some(self.session));
            self.session.emit_diagnostic(diag);
        }

        // ═══════════════════════════════════════════════════════════════════
        // PRE-PASS: Register stdlib module declarations into the type checker.
        // This processes all parsed stdlib modules through the same multi-pass
        // registration that user modules get, making stdlib types, protocols,
        // and implement block methods (List.push, Maybe.unwrap, etc.) available
        // for type checking user code.
        //

        // This is stdlib-agnostic: the compiler knows nothing about which types
        // or methods exist — it simply processes whatever .vr files were loaded.
        // ═══════════════════════════════════════════════════════════════════
        // Collect all stdlib modules (clone Arc handles to avoid borrow conflict).
        //

        // CRITICAL: Sort by key to ensure deterministic iteration order. self.modules is a
        // HashMap, so its natural iteration order is non-deterministic. When two modules
        // expose functions with the same short name (e.g. `core.base.memory::drop<T>` vs
        // `core.base.iterator.Transducer::drop<A>` (nested module)), non-deterministic
        // ordering lets different signatures "win" the top-level binding on different
        // runs, causing flaky L2 test failures.
        //

        // Shallower (fewer-dot) module keys are prioritized so top-level stdlib functions
        // beat nested-module helpers when short names collide.
        let mut stdlib_entries: Vec<_> = self
            .modules
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        stdlib_entries.sort_by(|(a, _), (b, _)| {
            let depth_a = a.as_str().matches('.').count();
            let depth_b = b.as_str().matches('.').count();
            depth_a
                .cmp(&depth_b)
                .then_with(|| a.as_str().cmp(b.as_str()))
        });

        // Preserve the user-file module path so we can restore it after
        // stdlib registration transiently rebinds it per-module.
        let saved_module_path = checker.current_module_path().clone();

        if !stdlib_entries.is_empty() {
            if self.stdlib_metadata.is_none() {
                debug!(
                    "Registering {} stdlib modules into type checker (bootstrap mode)",
                    stdlib_entries.len()
                );

                checker.prepare_source_library_types(&stdlib_entries);

                // Pass S1: Register stdlib function signatures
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

                // Pass S2: Register stdlib protocols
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

            // Pass S3: ALWAYS register stdlib impl blocks (module-scoped).
            debug!(
                "Registering stdlib impl blocks ({} modules)",
                stdlib_entries.len()
            );
            checker.prepare_source_library_implementations(&stdlib_entries);

            // Collect any unresolved placeholder names from stdlib so we can
            // exclude them from user-module placeholder verification
            let stdlib_placeholder_errors = checker.verify_no_placeholders();
            for err in &stdlib_placeholder_errors {
                debug!("Stdlib placeholder (expected): {:?}", err);
            }

            debug!("Stdlib registration complete");
        }

        // Restore the user-file module path so subsequent passes run in
        // the right resolution scope.
        checker.set_current_module_path(saved_module_path);

        // Signal transition to user code phase: variant short-name protection is relaxed
        // so user-defined types can shadow stdlib unit variants (e.g., Status.Pending).
        checker.set_user_code_phase();

        let mut declaration_errors = checker.prepare_module_types(module);
        for error in &declaration_errors {
            let diag = type_error_to_diagnostic(error, Some(self.session));
            self.session.emit_diagnostic(diag);
        }

        // Pass 3.5: Coherence checking (orphan rule, overlap detection)
        // Protocol coherence: at most one `implement Protocol for Type` per concrete
        // type in the entire dependency graph (orphan rule + overlap prevention).
        self.check_protocol_coherence(module, checker.current_module_path().as_str())?;

        // Pass 3.6: Profile boundary enforcement
        // Profile boundaries: Application modules cannot depend on Systems-profile code.
        self.check_profile_boundaries(module)?;

        let signature_errors = checker.prepare_module_values(module);
        for error in &signature_errors {
            let diag = type_error_to_diagnostic(error, Some(self.session));
            self.session.emit_diagnostic(diag);
        }

        declaration_errors.extend(signature_errors);

        // Enable lenient context validation for files with @test annotations.
        // VCS test files use `using [Database]`, `using [Logger]`, etc. but don't
        // define these contexts — they expect a test harness to provide them at runtime.
        // In lenient mode, undefined contexts are silently accepted.
        //

        // Detection: Check source for `// @test:` comment header (VCS convention)
        // or `@test` AST attribute on any item.
        let has_test_annotation = {
            let has_ast_attr = module
                .items
                .iter()
                .any(|item| item.attributes.iter().any(|attr| attr.is_named("test")));
            let has_comment_annotation = module
                .items
                .first()
                .and_then(|item| self.session.get_source(item.span.file_id))
                .map(|sf| {
                    // Check if the first few lines contain `// @test:` header
                    sf.source.as_str().lines().take(10).any(|line| {
                        let trimmed = line.trim();
                        trimmed.starts_with("// @test:") || trimmed.starts_with("// @test ")
                    })
                })
                .unwrap_or(false);
            has_ast_attr || has_comment_annotation
        };
        // OPT-OUT: `// @contexts: strict` in the header.
        //
        // The leniency above is blanket — it accepts EVERY undefined
        // context in any file carrying a `@test:` header. That is right
        // for the many specs that write `using [Database]` and expect a
        // harness to provide it, and it makes one property untestable
        // by the suite: that an undefined context IS rejected. Measured
        // 2026-09-03, a spec asserting `error<E605>` on `using
        // [!Databse]` checked cleanly for exactly this reason — the
        // suite disabled the check the spec existed to test, and the
        // failure read as "the defect is fixed".
        //
        // So a spec may say it wants the real rules. Nothing else
        // changes: a file without the line keeps the mode it had.
        let wants_strict_contexts = module
            .items
            .first()
            .and_then(|item| self.session.get_source(item.span.file_id))
            .map(|sf| {
                sf.source.as_str().lines().take(15).any(|line| {
                    let t = line.trim();
                    t.starts_with("// @contexts:") && t.contains("strict")
                })
            })
            .unwrap_or(false);
        if has_test_annotation && !wants_strict_contexts {
            checker.context_resolver_mut().set_lenient_contexts(true);
        }

        // Source location never relaxes type or context validation. Dependencies
        // must be resolved before checking bodies, including standard-library bodies.

        loadcost::record("tc_passes_0_to_4", t_passes.elapsed());
        let t_bodies = std::time::Instant::now();
        // Pass 5: Type check all items (function bodies, impl blocks, etc.)
        for item in &module.items {
            if let Some(type_error) = checker.body_diagnostic(item, &declaration_errors) {
                let diag = type_error_to_diagnostic(&type_error, Some(self.session));
                self.session.emit_diagnostic(diag);
            }
        }

        // Optional REPL `:type` expression probe evaluated in the fully
        // populated module + stdlib type environment.
        if let Some(probe_expr) = self.repl_type_probe.take() {
            match checker.synth_expr(&probe_expr) {
                Ok(result) => {
                    let resolved = checker.substitute_placeholders(&result.ty);
                    self.repl_type_probe_result = Some(format!("{}", resolved).into());
                }
                Err(type_error) => {
                    let diag = type_error_to_diagnostic(&type_error, Some(self.session));
                    self.session.emit_diagnostic(diag);
                }
            }
        }

        self.finish_entry_types(module, checker, current_module_path_str, start, t_bodies)
    }

    fn finish_entry_types(
        &mut self,
        module: &Module,
        mut checker: TypeChecker,
        current_module_path_str: String,
        start: Instant,
        t_bodies: Instant,
    ) -> Result<()> {
        self.emit_checker_diagnostics(&mut checker);

        // Drain deferred verification goals from the type-checker.
        // These are Type::Eq failures that the cubical bridge couldn't
        // resolve and universe constraints the local solver left
        // undecided. Store them on the pipeline for the
        // DependentVerifier phase (Phase 4.4) to consume.
        let deferred_goals = std::mem::take(&mut checker.deferred_verification_goals);
        if !deferred_goals.is_empty() {
            tracing::debug!(
                "Type checker deferred {} verification goal(s) for orchestrator",
                deferred_goals.len()
            );
        }
        self.deferred_verification_goals = deferred_goals;

        loadcost::record("tc_pass5_bodies", t_bodies.elapsed());
        let elapsed = start.elapsed();
        loadcost::report("phase_type_check", elapsed);
        if self.session.options().profile_verification {
            self.session.record_phase_metrics("Entry type checking", elapsed, 0);
        }
        let metrics = checker.metrics();

        info!(
            "Type checking completed in {:.2}ms ({} synth, {} check, {} unify)",
            elapsed.as_millis(),
            metrics.synth_count,
            metrics.check_count,
            metrics.unify_count
        );

        if self.session.options().verbose >= 2 {
            debug!("{}", metrics.report());
        }

        // Export type metadata for separate compilation (.vtyp file)
        if self.session.options().emit_types {
            let inherent = checker.get_inherent_methods();
            let methods_guard = inherent.read();
            let mut exporter = verum_types::type_exporter::TypeExporter::new(&methods_guard);
            let module_path = self
                .session
                .options()
                .input
                .file_stem()
                .map(|s| s.to_string_lossy().to_string())
                .unwrap_or_else(|| "module".to_string());
            let exports = exporter.export_module(module, &module_path)?;
            let data = verum_types::type_exporter::serialize_module_exports(exports)?;
            let vtyp_path = self.session.options().input.with_extension("vtyp");
            std::fs::write(&vtyp_path, &data).map_err(|error| {
                anyhow::anyhow!("cannot write type metadata {}: {error}", vtyp_path.display())
            })?;
            info!("Exported type metadata: {} ({} bytes)", vtyp_path.display(), data.len());
            drop(methods_guard);
        }

        // Drain coherence violations downgraded to warnings under
        // `[protocols].coherence = "lenient"`. Strict / unchecked
        // modes leave this empty. Surfacing as Warning-severity
        // diagnostics keeps the user informed without blocking the
        // build — closes the inert-defense pattern around the
        // manifest field by making lenient mode observable.
        for warning in checker.drain_protocol_coherence_warnings() {
            let diag = DiagnosticBuilder::new(Severity::Warning)
                .message(format!("[protocols].coherence=lenient: {}", warning))
                .build();
            self.session.emit_diagnostic(diag);
        }

        // #91/#95 — drain the typechecker-resolved call-target
        // side-table into the pipeline so the caller (which owns
        // `&mut Module`) can stamp the AST via
        // `apply_resolved_call_targets`.  Codegen's
        // `compile_method_call` fast path then picks up
        // `Expr::resolved_call_target` and skips the legacy 7-step
        // cascade in `try_resolve_static_method`.  Empty when no
        // resolution sites have been instrumented yet — codegen
        // falls through to the cascade which is the existing
        // happy-path behaviour.
        // A top-level script keeps its anonymous __verum_script_main wrapper.
        if !current_module_path_str.is_empty() && !module.is_script() {
            self.checked_project_entry = Some((module.file_id, current_module_path_str.into()));
        }
        self.resolved_call_targets = checker.take_resolved_call_targets();
        self.deref_adjustments = checker.take_deref_adjustments();

        // MOUNT-BINDING-CARRY-1 (T0148): the identity half of the same
        // transfer. `resolve_function_via_metadata_reexports` establishes
        // WHICH function a mounted name denotes and used to keep only its
        // TYPE; codegen, which has no CoreMetadata handle and no re-export
        // table in the archive, then guessed the callee from the mount PATH
        // and could not reach a re-exported name — `mount core.prelude.*`
        // served 14 of its 20 math functions from SQLite's SQL builtins.
        self.resolved_mount_bindings = checker.take_resolved_mount_bindings();

        // Store the type registry for later use by codegen
        // This enables closure parameter type inference without explicit annotations
        self.type_registry = Some(checker.take_type_registry());

        self.emit_deferred_type_errors(&mut checker);

        #[cfg(feature = "smt-verification")]
        if !self.session.has_errors() && checker.has_dependent_types() {
            self.mounted_proof_types.insert(module.file_id, checker.mounted_proof_types(module));
        }

        Ok(())
    }

    /// Preserve the ordering of direct warnings and source-backed errors.
    pub(super) fn emit_checker_diagnostics(&self, checker: &mut TypeChecker) {
        let render = |error: &verum_types::TypeError| type_error_to_diagnostic(error, Some(self.session));
        for diagnostic in checker.render_diagnostics(render) {
            self.session.emit_diagnostic(diagnostic);
        }
        checker.clear_diagnostics();
    }

    /// Deferred source registration and refinement failures retain their original
    /// spans. Publish them before reporting either a module or a project clean.
    pub(super) fn emit_deferred_type_errors(&self, checker: &mut TypeChecker) {
        for error in checker.take_deferred_errors() {
            let diagnostic = type_error_to_diagnostic(&error, Some(self.session));
            self.session.emit_diagnostic(diagnostic);
        }
    }

    /// #91/#95 — apply the typechecker's resolved-call-target
    /// side-table (drained from `TypeChecker` at the end of
    /// `phase_type_check` into `self.resolved_call_targets`) to the
    /// supplied AST module.  Stamps `Expr::resolved_call_target` for
    /// every `MethodCall` whose span is in the table.  Idempotent;
    /// no-op when the side-table is empty.
    ///
    /// Call this AFTER `phase_type_check` but BEFORE the codegen
    /// phase so the codegen's `compile_method_call` fast path picks
    /// up the resolutions.
    pub(super) fn apply_resolved_call_targets(&self, module: &mut Module) {
        if std::env::var_os("VERUM_TRACE_PROTOSTAMP").is_some() {
            eprintln!(
                "[protostamp] apply: {} stamped spans",
                self.resolved_call_targets.len()
            );
            for (span, target) in self.resolved_call_targets.iter().take(8) {
                eprintln!("[protostamp]   span={:?} -> {:?}", span, target);
            }
        }
        if let Some(registry) = &self.type_registry {
            registry.apply_checked_source_facts(module, &self.resolved_call_targets, &self.deref_adjustments);
        } else {
            verum_types::apply_resolved_call_targets(module, &self.resolved_call_targets, &self.deref_adjustments);
        }
    }

    /// Phase 3b: Dependency analysis for embedded constraints
    ///
    /// This phase validates that items are compatible with the target profile's
    /// constraints (no_alloc, no_std, embedded, cbgr_static_only, no_gpu).
    ///
    /// It runs after type checking to ensure all types are resolved before
    /// analyzing their dependency requirements.
    ///
    /// Validates items against target profile constraints (no_alloc, no_std, etc.).
    pub(super) fn phase_dependency_analysis(&self, module: &Module) -> Result<()> {
        use crate::phases::dependency_analysis::DependencyAnalyzer;

        // Get target profile from compiler options
        let profile = self.session.options().to_target_profile();

        // Skip analysis if no constraints are active
        if !profile.no_alloc
            && !profile.no_std
            && !profile.embedded
            && !profile.cbgr_static_only
            && !profile.no_gpu
        {
            debug!("Dependency analysis skipped: no target constraints active");
            return Ok(());
        }

        debug!(
            "Running dependency analysis (profile: {}, no_alloc={}, no_std={}, embedded={})",
            profile.name, profile.no_alloc, profile.no_std, profile.embedded
        );

        let start = Instant::now();
        let mut analyzer = DependencyAnalyzer::new(profile);

        // Analyze all items in the module
        let errors = analyzer.analyze_module(module);

        let elapsed = start.elapsed();

        if !errors.is_empty() {
            // Convert TargetErrors to diagnostics
            let span_converter = |span: verum_ast::Span| -> verum_diagnostics::Span {
                self.session.convert_span(span)
            };

            for error in &errors {
                let diag = error.to_diagnostic(span_converter);
                self.session.emit_diagnostic(diag);
            }

            info!(
                "Dependency analysis completed in {:.2}ms: {} error(s)",
                elapsed.as_millis(),
                errors.len()
            );

            // Record phase metrics before aborting
            self.session
                .record_phase_metrics("Dependency Analysis", elapsed, module.items.len());

            // Abort compilation on target constraint violations
            self.session.abort_if_errors()?;
        } else {
            info!(
                "Dependency analysis completed in {:.2}ms: all items compatible with target",
                elapsed.as_millis()
            );
        }

        // Record phase metrics
        self.session
            .record_phase_metrics("Dependency Analysis", elapsed, module.items.len());

        Ok(())
    }

    /// Phase 4: Refinement verification
    #[cfg(not(feature = "smt-verification"))]
    pub(super) fn phase_verify(&self, _module: &Module) -> Result<()> {
        Ok(())
    }

    /// Phase 4: Refinement verification
    #[cfg(feature = "smt-verification")]
    pub(super) fn phase_verify(&self, module: &Module) -> Result<()> {
        let _bc = verum_error::breadcrumb::enter("compiler.phase.verify", "");
        debug!("Running refinement verification");

        let start = Instant::now();
        let _smt_ctx = SmtContext::new();

        // Framework-hygiene preamble (#190): R1+R2+R3 discipline
        // for @framework / @enact annotations. Runs once per module
        // before the per-function refinement loop. R1/R2 produce
        // Warnings (recorded but non-blocking); R3 produces an
        // Error and short-circuits the verify phase.
        {
            let mut hygiene_pass = verum_verification::HygieneRecheckPass::new();
            let mut ctx = verum_verification::VerificationContext::new();
            use verum_verification::VerificationPass;
            let _ = hygiene_pass.run(module, &mut ctx);
            for d in hygiene_pass.diagnostics() {
                let builder = match d.severity {
                    verum_verification::HygieneSeverity::Error => {
                        verum_diagnostics::DiagnosticBuilder::error()
                    }
                    verum_verification::HygieneSeverity::Warning => {
                        verum_diagnostics::DiagnosticBuilder::warning()
                    }
                    verum_verification::HygieneSeverity::Info => {
                        verum_diagnostics::DiagnosticBuilder::warning()
                    }
                };
                let diag = builder
                    .message(format!(
                        "framework-hygiene {}: {}",
                        d.rule,
                        d.message.as_str()
                    ))
                    .build();
                self.session.emit_diagnostic(diag);
            }
            if hygiene_pass.error_count() > 0 {
                debug!(
                    "Framework-hygiene errored ({} R3 violations); \
                     skipping refinement verification",
                    hygiene_pass.error_count()
                );
                return Ok(());
            }
        }

        // Extract functions that need verification (those with refinement types)
        let functions_to_verify: List<_> = module
            .items
            .iter()
            .filter_map(|item| {
                if let verum_ast::ItemKind::Function(func) = &item.kind {
                    // Check if function has refinement types in params or return type
                    let has_refinements = func.params.iter().any(|p| {
                        if let verum_ast::decl::FunctionParamKind::Regular { ty, .. } = &p.kind {
                            self.has_refinement_type(ty)
                        } else {
                            false
                        }
                    }) || func
                        .return_type
                        .as_ref()
                        .map(|t| self.has_refinement_type(t))
                        .unwrap_or(false);

                    if has_refinements { Some(func) } else { None }
                } else {
                    None
                }
            })
            .collect();

        let num_to_verify = functions_to_verify.len();

        // NOTE (T0105): no early return when zero functions carry
        // refinement types — Phase 4b (theorem/lemma/corollary proofs)
        // and Phase 4c (implement-site axiom discharge) below must run
        // regardless. The old `return Ok(())` here silently skipped
        // ALL theorem verification in any module without a
        // refinement-typed function — the common case for proof-only
        // files — so invalid proofs passed every tier of the pipeline.
        if num_to_verify == 0 {
            debug!("No functions with refinement types found");
        } else {
            info!(
                "Verifying {} function(s) with refinement types",
                num_to_verify
            );
        }

        // ───────────────────────────────────────────────────────────
        // Parallel per-function verification (#100, Z3 + CVC5).
        //

        // Both backends are constructed per call inside
        // `verify_function_refinements` (`SmtContext::with_config(…)`
        // + `SmtRefinementVerifier::with_mode(…)`), so each rayon
        // worker gets its own thread-confined Z3 / CVC5 context. The
        // shared session-level `routing_stats` is `Arc<RoutingStats>`
        // with internally-atomic counters, safe to fan out.
        //

        // Counters and `CostTracker` are accumulated under a single
        // Mutex held only across the per-record append (microsecond-
        // scale) — ~zero contention versus the millisecond/second
        // SMT calls each worker spends.
        //

        // Opt-out: `VERUM_NO_PARALLEL_VERIFY=1` falls back to the
        // sequential loop. Useful for debugging non-deterministic
        // diagnostic ordering or pinning down a parallel-only
        // regression. Closure-cache and routing-stats are unaffected
        // — both are designed for concurrent access.
        // ───────────────────────────────────────────────────────────
        let timeout_ms = self.session.options().smt_timeout_secs * 1000;
        let timeout_secs = self.session.options().smt_timeout_secs;
        let parallel_verify = std::env::var("VERUM_NO_PARALLEL_VERIFY").is_err();

        // Refinement alias map for the whole module (T0680): the
        // return-refinement query needs alias-wrapped parameter
        // predicates (`x: P` with `type P is Int{> 0}`) as hypotheses,
        // exactly like the verify path. Built once, shared read-only
        // across the rayon workers.
        let refinement_alias_map =
            crate::phases::proof_verification::build_refinement_alias_map(module);

        let work: Vec<&verum_ast::decl::FunctionDecl> =
            functions_to_verify.iter().copied().collect();

        let aggregate = std::sync::Mutex::new((
            0usize, // num_verified
            0usize, // num_failed
            0usize, // num_timeout
            CostTracker::new(),
        ));

        let verify_one = |func: &verum_ast::decl::FunctionDecl| {
            debug!("Verifying function: {}", func.name.name);

            let verify_start = Instant::now();

            // K-rule preamble (#187): walk the function's refinement
            // types and run the kernel rules (currently
            // K-Refine-omega) BEFORE invoking SMT. K-rule failures
            // are hard formation errors per the trusted-base contract;
            // short-circuiting saves the SMT round and surfaces a
            // sharper diagnostic.
            let kernel_outcomes = verum_verification::KernelRecheck::recheck_function(func);
            let mut kernel_failure: Option<(verum_common::Text, String)> = None;
            for (label, outcome) in kernel_outcomes.iter() {
                if let Err(err) = outcome {
                    kernel_failure = Some((label.clone(), format!("{}", err)));
                    break;
                }
            }
            if let Some((label, msg)) = kernel_failure {
                let diag = verum_diagnostics::DiagnosticBuilder::error()
                    .message(format!(
                        "kernel-recheck failed for '{}': {} — {}",
                        func.name.name.as_str(),
                        label.as_str(),
                        msg,
                    ))
                    .build();
                self.session.emit_diagnostic(diag);
                let mut g = aggregate.lock().unwrap();
                g.1 += 1;
                return;
            }

            // Perform actual SMT-based refinement verification.
            let verification_result =
                self.verify_function_refinements(func, timeout_ms, &refinement_alias_map);
            let verify_elapsed = verify_start.elapsed();
            let func_name_text: verum_common::Text = func.name.as_str().to_string().into();

            match verification_result {
                Ok(true) => {
                    debug!(
                        "Verified function '{}' in {:.2}ms",
                        func.name.name,
                        verify_elapsed.as_millis()
                    );
                    let mut g = aggregate.lock().unwrap();
                    g.0 += 1;
                    g.3.record(verum_smt::VerificationCost::new(
                        func_name_text,
                        verify_elapsed,
                        true,
                    ));
                }
                Ok(false) => {
                    let mut g = aggregate.lock().unwrap();
                    g.1 += 1;
                    g.3.record(verum_smt::VerificationCost::new(
                        func_name_text,
                        verify_elapsed,
                        false,
                    ));
                }
                Err(e) => {
                    if verify_elapsed.as_secs() > timeout_secs {
                        warn!("Verification timeout for function: {}", func.name.name);
                        let diag = DiagnosticBuilder::new(Severity::Warning)
                            .message(format!(
                                "Verification timeout for function '{}' ({}s > {}s). Falling back to runtime checks.",
                                func.name.name,
                                verify_elapsed.as_secs(),
                                timeout_secs
                            ))
                            .build();
                        self.session.emit_diagnostic(diag);
                        let mut g = aggregate.lock().unwrap();
                        g.2 += 1;
                        g.3.record(verum_smt::VerificationCost::new(
                            func_name_text,
                            verify_elapsed,
                            false,
                        ));
                    } else {
                        warn!(
                            "Verification error for function '{}': {}",
                            func.name.name, e
                        );
                        let diag = DiagnosticBuilder::new(Severity::Error)
                            .message(format!(
                                "Verification error for function '{}': {}",
                                func.name.name, e
                            ))
                            .build();
                        self.session.emit_diagnostic(diag);
                        let mut g = aggregate.lock().unwrap();
                        g.1 += 1;
                        g.3.record(verum_smt::VerificationCost::new(
                            func_name_text,
                            verify_elapsed,
                            false,
                        ));
                    }
                }
            }
        };

        if parallel_verify && work.len() > 1 {
            use rayon::prelude::*;
            debug!(
                "  Verifying {} functions in parallel",
                work.len()
            );
            work.par_iter().copied().for_each(verify_one);
        } else {
            for func in &work {
                verify_one(func);
            }
        }

        let (num_verified, num_failed, num_timeout, cost_tracker) = aggregate.into_inner().unwrap();

        // Phase 4b: Verify theorem/lemma/axiom proofs via SMT
        self.verify_theorem_proofs(module)?;

        // Phase 4c: model-theoretic discharge of protocol axioms at
        // `implement` sites. For every `implement P for T { … }` block in
        // this module, collect P's axioms, Self-substitute into T's
        // concrete items, and discharge via explicit proof clauses or
        // auto_prove. Failures are emitted as warnings by default;
        // callers can elevate to errors via session options once their
        // stdlib surface is fully covered by explicit proofs or
        // SMT-closable obligations.
        self.verify_impl_axioms_for_module(module)?;

        let elapsed = start.elapsed();

        info!(
            "Verification complete: {} verified, {} timeout, {} failed in {:.2}s",
            num_verified,
            num_timeout,
            num_failed,
            elapsed.as_secs_f64()
        );

        if self.session.options().show_verification_costs {
            let report = cost_tracker.report();
            println!("{}", "\nVerification Cost Report:".bold());
            println!("{}", report);
        }

        // Bounds elimination analysis (verum_verification integration)
        // This identifies array accesses that can be proven safe at compile time
        if self.session.options().enable_bounds_elimination {
            self.run_bounds_elimination_analysis(module)?;
        }

        // Auto-route proof certificates when manifest enables them (#285).
        // For each verified theorem/lemma/corollary, emit a stub
        // certificate file in the manifest-selected format. The
        // stub carries the theorem statement with `Admitted.` /
        // `sorry` placeholder body — full proof-term reconstruction
        // is tracked as #285-Followup.
        if self.session.options().emit_proof_certificate {
            self.emit_theorem_certificates(module)?;
        }

        Ok(())
    }

    /// Emit proof-certificate files for every verified theorem-like
    /// item in the module (#285). Format and output directory come
    /// from `CompilerOptions.proof_certificate_format` /
    /// `proof_certificate_path`; defaults are Lean format and
    /// `target/audit-reports/proof-certificates/` directory.
    #[cfg(feature = "smt-verification")]
    fn emit_theorem_certificates(&self, module: &Module) -> Result<()> {
        use verum_smt::certificates::{CertificateFormat, CertificateGenerator, Theorem};

        let opts = self.session.options();
        let format_str = opts
            .proof_certificate_format
            .as_ref()
            .map(|t| t.as_str().to_ascii_lowercase())
            .unwrap_or_else(|| "lean".to_string());
        let format = match format_str.as_str() {
            "coq" => CertificateFormat::Coq,
            "lean" => CertificateFormat::Lean,
            "dedukti" => CertificateFormat::Dedukti,
            "metamath" => CertificateFormat::Metamath,
            "opentheory" => CertificateFormat::OpenTheory,
            "json" => CertificateFormat::Json,
            other => {
                warn!(
                    "[proof-certificate] unknown format {:?} — falling back to lean",
                    other
                );
                CertificateFormat::Lean
            }
        };

        let output_dir = match &opts.proof_certificate_path {
            Some(p) => p.clone(),
            None => {
                let project_root = opts
                    .input
                    .parent()
                    .map(|p| p.to_path_buf())
                    .unwrap_or_else(|| std::path::PathBuf::from("."));
                project_root
                    .join("target")
                    .join("audit-reports")
                    .join("proof-certificates")
            }
        };
        if let Err(e) = std::fs::create_dir_all(&output_dir) {
            warn!(
                "[proof-certificate] could not create {}: {} — \
                 skipping certificate emission",
                output_dir.display(),
                e
            );
            return Ok(());
        }

        let generator = CertificateGenerator::new(format);
        let mut emitted = 0u32;

        for item in &module.items {
            let thm = match &item.kind {
                verum_ast::ItemKind::Theorem(t) => t,
                verum_ast::ItemKind::Lemma(t) => t,
                verum_ast::ItemKind::Corollary(t) => t,
                _ => continue,
            };
            let name: verum_common::Text = thm.name.name.clone();
            let statement: verum_common::Text = format!("{:?}", thm.proposition).into();
            let theorem = Theorem::new(name.clone(), statement);
            match generator.generate_stub(theorem) {
                Ok(cert) => {
                    let mut filename = name.as_str().to_string();
                    filename.push_str(format.extension());
                    let path = output_dir.join(filename);
                    if let Err(e) = std::fs::write(&path, cert.content.as_str()) {
                        warn!(
                            "[proof-certificate] failed to write {}: {}",
                            path.display(),
                            e
                        );
                    } else {
                        emitted += 1;
                        debug!(
                            "[proof-certificate] wrote {} ({})",
                            path.display(),
                            format.name()
                        );
                    }
                }
                Err(e) => {
                    warn!(
                        "[proof-certificate] generator rejected theorem {:?}: {}",
                        name.as_str(),
                        e
                    );
                }
            }
        }

        if emitted > 0 {
            info!(
                "[proof-certificate] wrote {} {} certificate(s) to {}",
                emitted,
                format.name(),
                output_dir.display()
            );
        }
        Ok(())
    }

    // verify_impl_axioms_for_module + find_protocol_decl extracted to
    // crate::pipeline::impl_axioms (#106 Phase 3 — pipeline.rs split).
    //

    // verify_theorem_proofs extracted to crate::pipeline::theorem_proofs
    // (#106 Phase 2 — pipeline.rs split).
    //

    // run_bounds_elimination_analysis + analyze_function_bounds_checks
    // + count_index_accesses + count_index_in_expr extracted to
    // crate::pipeline::bounds_stats (#106 Phase 1 — pipeline.rs split).
    //

    // verify_function_refinements + verify_return_refinement_smt +
    // verify_return_expr_smt + extract_return_values +
    // syntactic_check_refinement + extract_pattern_name +
    // has_refinement_type + SmtCheckResult extracted to
    // crate::pipeline::refinement_verify (#106 Phase 4 — pipeline.rs split).

    // check_profile_boundaries + extract_module_profile +
    // extract_profile_name + import_to_module_path +
    // get_module_profile_from_registry + type_to_text extracted to
    // crate::pipeline::profile_boundaries (#106 Phase 7).
    //

    // check_protocol_coherence + register_module_coherence_items
    // extracted to crate::pipeline::coherence (#106 Phase 6).
    //

    // extract_cfg_predicates / cfg_expr_to_predicate / expr_to_ident_string /
    // expr_to_string_literal extracted (and were previously duplicated) to
    // crate::cfg_eval — single source of truth (#106 Phase 5).

    // ==================== Phase 7: VBC Execution (Two-Tier Model v2.1) ====================
    //

    // This section handles the final execution step for VBC modules:
    // - Tier 0 (Interpreter): Direct VBC interpretation via `phase_interpret()`
    // - Tier 1 (AOT): VBC → LLVM IR → Native via `run_native_compilation()`
    //  VBC → MLIR → GPU binaries via `run_mlir_aot()` (for @device(GPU))
    //

    // Architecture:
    // ```
    // Monomorphized VBC Module
    //  │
    //  ├─── Tier 0 ──► verum_vbc::interpreter::Interpreter
    //  │ • ~1ms startup, ~20ns/call
    //  │ • Full CBGR safety checks
    //  │ • Used for: dev, REPL, debugging
    //  │
    //  └─── Tier 1 ──► CPU: VbcToLlvmLowering → LLVM IR → Native
    //  GPU: VbcToMlirGpuLowering → MLIR → PTX/HSACO
    //  • ~1s startup, ~1ns/call
    //  • Proven-safe checks eliminated (0ns)
    //  • Used for: production builds
    // ```
    //

    // Performance Characteristics:
    // | Tier | Startup | Runtime | Check Elimination |
    // |-------------|---------|------------|-------------------|
    // | Interpreter | ~1ms | ~20ns/call | None (full CBGR) |
    // | AOT (CPU) | ~1s | ~1ns/call | 50-90% typical |
    //

    // Two-tier execution: Interpreter (fast startup, full CBGR) and AOT (LLVM, 50-90% check elimination).

    /// Phase 4c: Context System Validation
    ///
    /// Build, run and bake retain their existing warning trace. Checks use
    /// the session as their sole sink, including for cached project results.
    pub(super) fn validate_context_local(
        session: &crate::Session,
        module: &Module,
        owner: &str,
        metadata: Option<&super::StdlibMetadataState>,
    ) -> Vec<verum_diagnostics::Diagnostic> {
        Self::context_diagnostics(session, module, owner, metadata, None, ContextWarnings::Trace)
    }

    pub(super) fn check_context_for_owner(&self, module: &Module, owner: &str) {
        self.emit_context_diagnostics(module, owner, ContextWarnings::Session);
    }

    fn emit_context_diagnostics(&self, module: &Module, owner: &str, output: ContextWarnings) {
        // Headerless files also have a canonical identity after type checking.
        // Project registration can run this phase earlier, without targets.
        let checked = self.checked_project_entry.as_ref()
            .filter(|(file, _)| *file == module.file_id);
        for diagnostic in Self::context_diagnostics(
            self.session,
            module,
            checked.map_or(owner, |(_, name)| name.as_str()),
            Some(&self.stdlib_metadata),
            checked.and(self.type_registry.as_ref()),
            output,
        ) {
            self.session.emit_diagnostic(diagnostic);
        }
    }

    fn context_diagnostics(
        session: &crate::Session,
        module: &Module,
        owner: &str,
        metadata: Option<&super::StdlibMetadataState>,
        targets: Option<&verum_types::TypeRegistry>,
        output: ContextWarnings,
    ) -> Vec<verum_diagnostics::Diagnostic> {
        use crate::phases::context_validation::ContextValidationPhase;

        let mut emitted = Vec::new();
        // Gate on the unified language-feature flag.
        // `[context] enabled = false` disables the whole DI/context
        // system, so there's nothing to validate.
        if !session.language_features().context_system_on() {
            return emitted;
        }

        let t0 = Instant::now();
        // [context].unresolved_policy: "error" (default) → emit
        // errors; "warn" → downgrade to warnings; "allow" → suppress.
        let policy = session
            .language_features()
            .context
            .unresolved_policy
            .as_str()
            .to_string();

        let phase = ContextValidationPhase::new().with_mounts(
            module, owner, &session.module_registry().read(), |source, name| {
                let Some(index) = metadata.and_then(|state| state.get()) else { return false };
                let leaf = verum_common::Text::from(name);
                let key = verum_common::qualified_name::qualify_module_name(source, name);
                if index.context_declaring_modules().get(&leaf).is_some_and(|module| module == source)
                    && index.context_decl_nodes().get(&leaf).is_some_and(|decl| decl.visibility == verum_ast::Visibility::Public)
                {
                    return true;
                }
                index.type_is_public(&key) == Some(true)
                    && (index.declared_context_owners().contains(&key)
                        || matches!(index.get_type(&key).and_then(|d| d.source_declaration.as_ref()).map(|d| &d.body),
                            Some(verum_ast::TypeDeclBody::Protocol(p)) if p.is_context))
            },
        );
        match phase.validate_module(module, targets) {
            Ok(warnings) => {
                let elapsed = t0.elapsed();
                if !warnings.is_empty() && policy != "allow" {
                    info!(
                        "Context validation: {} warnings ({:.2}ms)",
                        warnings.len(),
                        elapsed.as_secs_f64() * 1000.0
                    );
                    if matches!(output, ContextWarnings::Session) {
                        emitted.extend(warnings);
                        return emitted;
                    }
                    for w in warnings.iter() {
                        // Several impls can have a method called "forward".
                        // Keep its source location even in a parallel bake.
                        if let Some(location) = w.primary_span().filter(|s| !s.file.starts_with("<")) {
                            warn!("{location}: {}", w.message());
                        } else if !owner.is_empty() {
                            warn!("{owner}: {}", w.message());
                        } else {
                            warn!("{}", w.message());
                        }
                    }
                }
            }
            Err(errors) => {
                match policy.as_str() {
                    "allow" => {
                        // Silently suppress all context errors.
                    }
                    "warn" if matches!(output, ContextWarnings::Session) => {
                        emitted.extend(errors.into_iter().map(|error| error.into_warning()));
                    }
                    "warn" => {
                        for e in errors.iter() {
                            warn!("Context (downgraded to warning): {}", e.message());
                        }
                    }
                    _ => {
                        for e in errors.iter() {
                            emitted.push(e.clone());
                        }
                    }
                }
            }
        }
        emitted
    }

    pub(super) fn phase_context_validation(&self, module: &Module) {
        let owner = verum_vbc::codegen::VbcCodegen::resolve_full_module_path(module, "")
            .unwrap_or_default();
        self.validate_context_for_owner(module, &owner);
    }

    pub(super) fn validate_context_for_owner(&self, module: &Module, owner: &str) {
        self.emit_context_diagnostics(module, owner, ContextWarnings::Trace);
    }

    /// Phase 4d: Send/Sync compile-time enforcement
    ///
    /// Validates that types crossing thread boundaries (spawn, Channel.send, Shared)
    /// satisfy Send/Sync bounds. Emits warnings (not errors) for now.
    pub(super) fn validate_send_sync_local(module: &Module) {
        use crate::phases::send_sync_validation::SendSyncValidationPhase;

        let phase = SendSyncValidationPhase::new();
        let warnings = phase.validate_module(module);
        if !warnings.is_empty() {
            for w in warnings.iter() {
                warn!("Send/Sync: {}", w.message());
            }
        }
    }

    pub(super) fn phase_send_sync_validation(&self, module: &Module) {
        Self::validate_send_sync_local(module);
    }

    /// Phase 4b: FFI Boundary Validation
    ///
    /// `extern {}` layout warnings remain advisory. An uninhabited FFI
    /// parameter cannot be lowered in either declaration form.
    /// `ffi {}` blocks: strict errors (user-written contracts must be correct).
    pub(super) fn validate_ffi_local(module: &Module) -> Result<()> {
        use crate::phases::ffi_boundary::validate_module_ffi;
        let t0 = Instant::now();
        let result = validate_module_ffi(module, false);
        let elapsed = t0.elapsed();
        if result.functions_validated > 0 {
            info!(
                "FFI validation: {} extern blocks, {} ffi boundaries, {} functions ({:.2}ms, {} diagnostics)",
                result.extern_blocks_validated,
                result.ffi_boundaries_validated,
                result.functions_validated,
                elapsed.as_secs_f64() * 1000.0,
                result.diagnostics.len()
            );
        }
        // Warnings (from extern blocks)
        for diag in result
            .diagnostics
            .iter()
            .filter(|d| d.severity() != Severity::Error)
        {
            if let Some(location) = diag.primary_span() {
                warn!("{location}: {}", diag.message());
            } else {
                warn!("{}", diag.message());
            }
        }
        // All hard signature errors fail compilation.
        let errors: Vec<_> = result
            .diagnostics
            .iter()
            .filter(|d| d.severity() == Severity::Error)
            .collect();
        if !errors.is_empty() {
            let mut msg = format!("{} FFI type safety error(s):\n", errors.len());
            for err in &errors {
                msg.push_str(&format!("  - {}\n", err.short_summary()));
            }
            return Err(anyhow::anyhow!("{}", msg));
        }
        Ok(())
    }

    pub(super) fn phase_ffi_validation(&self, module: &Module) -> Result<()> {
        Self::validate_ffi_local(module)
    }
}
