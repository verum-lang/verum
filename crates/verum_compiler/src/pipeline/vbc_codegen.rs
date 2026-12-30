//! AST → VBC codegen orchestration + import resolution.
//!
//! Extracted from `pipeline.rs` (#106 Phase 10). Houses the core
//! "build the runtime VBC module from a typed AST" pipeline step,
//! plus the module-graph helpers it depends on:
//!
//!  * `compile_ast_to_vbc` — primary orchestrator: runs
//!  dependent-type verification, proof erasure, CBGR tier
//!  analysis, VBC codegen + monomorphisation, retains
//!  stdlib-imported modules for cross-module symbol lookups.
//!  * `collect_imported_stdlib_modules` — transitive `mount`
//!  closure walker that pulls every stdlib module reachable
//!  from the user module's import graph (the foundation of
//!  lazy stdlib loading).
//!  * `resolve_super_path` — `super.*` / `.X` mount-path
//!  resolution helper.
//!  * `clear_non_compilable_stdlib_modules` — selective module
//!  retention after type checking; drops prelude /
//!  protocol-definition modules that would introduce
//!  unresolvable cross-module method references at codegen,
//!  while keeping modules whose function bodies need to be
//!  compiled to VBC (collections, sync, text, io, mem, etc.).

use std::sync::Arc;

use anyhow::Result;
use tracing::debug;

use verum_ast::Module;
use verum_common::{List, Map, Maybe, Text};
use verum_vbc::codegen::{CodegenConfig, TierContext, VbcCodegen};
use verum_vbc::module::VbcModule;

use super::{CompilationPipeline, compile_orchestration::CheckedSiblings};

enum CodegenInputs<'a> {
    Project(CheckedSiblings),
    // Test units re-admit the unmodified composite source and siblings together.
    TestUnit(&'a Module),
}

struct CodegenSources {
    entry: Module,
    siblings: List<Arc<Module>>,
    owners: Map<verum_ast::FileId, Text>,
    operations: crate::archive_ctx_loader::CheckedOperations,
}

impl<'s> CompilationPipeline<'s> {
    /// Keep the checked declaration owner. Runtime-only compilation and cache
    /// replay skip type checking, so derive it from the requested source
    /// snapshot under exactly the same project boundary and header rules.
    pub(super) fn project_source_owner(&self, entry: &Module) -> Result<Maybe<Text>> {
        if let Some((file, owner)) = &self.checked_project_entry
            && *file == entry.file_id
        {
            return Ok(Some(owner.clone()));
        }
        if entry.is_script() {
            return Ok(None);
        }
        let Some(source) = self.session.get_source(entry.file_id) else {
            return Ok(None);
        };
        let Some(path) = &source.path else { return Ok(None); };
        let absolute = match self.session.script_project_for(entry.file_id) {
            Some(project) => project.location.identity.clone(),
            None => path.canonicalize().or_else(|_| std::path::absolute(path))?,
        };
        Ok(self.entry_owner_for_path(entry, &absolute)
            .or_else(|| VbcCodegen::resolve_full_module_path(entry, "").map(Text::from)))
    }

    pub(super) fn entry_owner_for_path(&self, entry: &Module, path: &std::path::Path) -> Maybe<Text> {
        let Some(project) = self.session.script_project_for(entry.file_id) else {
            return Self::source_owner_for_path(entry, path);
        };
        let path = &project.location.identity;
        if let Some(owner) = &project.owner {
            let fallback = Self::project_module_path_for(owner.root(), owner.prefix.as_str(), path);
            return Some(crate::owned_source_semantics::declared_owner(entry, &fallback));
        }
        // A loose mod.vr project has no manifest prefix. Resolve its primary
        // source the same way for type checking, runtime-only compilation
        // and replay. Only walk path components here, never scan the tree.
        if entry.is_script() || !project.has_siblings {
            return None;
        }
        let dir = path.parent()?;
        let root = dir.ancestors()
            .find(|p| p.file_name().is_some_and(|name| name == "src"))
            .unwrap_or(dir);
        let fallback = verum_modules::ModulePath::for_source_file(root, "", path).to_string();
        Some(crate::owned_source_semantics::declared_owner(entry, &fallback))
    }

    pub(super) fn source_owner_for_path(entry: &Module, path: &std::path::Path) -> Maybe<Text> {
        let dir = path.parent()?;
        let root = Self::nearest_manifest_root(dir).filter(|root| Self::owns_source_dir(root, dir))?;
        let fallback = Self::project_module_path_for(root, &Self::project_prefix_for(root), path);
        Some(crate::owned_source_semantics::declared_owner(entry, &fallback))
    }

    fn materialize_codegen_sources(
        &self,
        entry: &Module,
        mut inputs: CodegenInputs<'_>,
    ) -> Result<CodegenSources> {
        use crate::meta::const_lowering::ConstLowering;
        let target = self.session.cfg_evaluator().config().clone();
        let mut units = vec![(
            self.project_source_owner(entry)?
                .map(|owner| owner.to_string())
                .or_else(|| VbcCodegen::resolve_full_module_path(entry, ""))
                .unwrap_or_else(|| "main".into()),
            self.session.get_source(entry.file_id).map(|source| source.name.to_string()).unwrap_or_else(|| "entry source".into()),
            entry.clone(),
        )];
        // Checked siblings are collected in module-key order. Carry that order
        // into both declaration prepasses and body emission: the first claim
        // of a user type allocates its ID. Keep the entry first and sort only
        // borrowed map entries, never the modules or their source items.
        let mut siblings: List<_> = self.project_modules.iter()
            .filter(|(_, module)| module.file_id != entry.file_id)
            .collect();
        siblings.sort_unstable_by(|(a, _), (b, _)| a.as_str().cmp(b.as_str()));
        for (owner, module) in siblings {
            let body = match &mut inputs {
                CodegenInputs::Project(checked) => checked.take(owner, module)?,
                CodegenInputs::TestUnit(_) => module.as_ref().clone(),
            };
            let owner = crate::owned_source_semantics::declared_owner(module, owner.as_str());
            units.push((owner.to_string(), self.session.get_source(module.file_id)
                .map(|source| source.name.to_string()).unwrap_or_else(|| owner.to_string()), body));
        }
        let (original_entry, mut operations) = match inputs {
            CodegenInputs::Project(checked) => (None, checked.finish()?),
            CodegenInputs::TestUnit(parsed) => (Some(parsed), Default::default()),
        };
        let refs: Vec<_> = units.iter().map(|(owner, path, module)| (owner.as_str(), path.as_str(), module)).collect();
        let mut units = crate::owned_source_semantics::prepare_source_roster(&refs, &target, self.session.language_features().meta.derive)?;
        let staged = units.iter().any(|(_, _, module)| ConstLowering::required(module));
        // A composite entry can import executable siblings. Admit their original
        // bodies before publishing a test result, even without staged code.
        if staged || (original_entry.is_some() && units.len() > 1) {
            // Re-admission and constant lowering replace these checked trees.
            // Never transfer an operand decision to a generated replacement.
            operations = Default::default();
            // The parsed cache is the original source, before the typechecker
            // stamps resolved call targets. Never weaken the registry's exact
            // source comparison to authorize an annotated replacement.
            let originals: Vec<_> = units.iter().map(|(owner, path, module)| {
                let original = if module.file_id == entry.file_id && let Some(parsed) = original_entry {
                    parsed.clone()
                } else {
                    self.session.get_module(module.file_id)
                        .map(|source| source.as_ref().clone()).unwrap_or_else(|| module.clone())
                };
                (owner.clone(), path.clone(), original)
            }).collect();
            let source_refs: Vec<_> = originals.iter().map(|(owner, path, module)|
                (owner.as_str(), path.as_str(), module)).collect();
            let mut selected = crate::owned_source_semantics::prepare_source_roster(&source_refs, &target, self.session.language_features().meta.derive)?;
            let mut semantic = crate::phases::semantic_analysis::SemanticAnalysisPhase::new()
                .with_language_features(self.session.language_features()).with_target(target);
            if let Some(metadata) = self.stdlib_metadata.get() {
                semantic = semantic.with_core_metadata_index(Arc::clone(metadata));
            }
            semantic.admit_selected_sources(&mut selected, self.session)?;
            units = selected;
        }
        if staged {
            let mut lowering = ConstLowering::new(self.fresh_meta_ctx_with_version_stamp());
            for (owner, _, module) in &units { lowering.register(owner, module)?; }
            for (owner, _, module) in &mut units {
                lowering.lower(owner, module).map_err(|error| {
                    self.session.emit_diagnostic(verum_diagnostics::DiagnosticBuilder::error()
                        .message(error.to_string()).span(self.session.convert_span(error.span)).build());
                    anyhow::anyhow!(error)
                })?;
            }
        }
        let mut owners = Map::new();
        for (owner, _, module) in &units {
            anyhow::ensure!(
                owners.insert(module.file_id, owner.clone()).is_none(),
                "multiple source owners for file {:?}", module.file_id,
            );
        }
        let materialized = if let Some(index) = units.iter().position(|(_, _, module)| module.file_id == entry.file_id) {
            units.remove(index).2
        } else {
            let mut inactive = entry.clone();
            inactive.items.clear();
            inactive
        };
        let siblings = units.into_iter().map(|(_, _, module)| Arc::new(module)).collect();
        Ok(CodegenSources { entry: materialized, siblings, owners, operations })
    }

    /// Check and lower a compilation unit whose items may originate in
    /// multiple source files. Preserve the selected unit across elaboration.
    pub fn compile_test_unit_to_vbc(&mut self, parsed: Module) -> Result<Arc<VbcModule>> {
        let mut checked = parsed.clone();
        self.check_parsed_module(&mut checked)?;
        self.apply_resolved_call_targets(&mut checked);
        let CodegenSources { entry, siblings, owners, .. } =
            self.materialize_codegen_sources(&checked, CodegenInputs::TestUnit(&parsed))?;
        // A bootstrap core owns even the declarations named core.base.protocols.
        // Importing the host SDK first mixes unrelated file IDs and lexical mounts.
        let archive = match &self.build_mode {
            super::BuildMode::StdlibBootstrap { .. } => None,
            super::BuildMode::Normal => crate::archive_ctx_loader::embedded_runtime_cache(),
        };
        crate::single_module::compile_unit_with_stdlib(
            &entry, &siblings, &owners, CodegenConfig::new("test")
                .with_target(self.session.target_config().clone())
                .with_target_layout(self.session.declaration_layout()?), true, archive,
            |codegen| self.seed_codegen_sources(codegen, &entry, &siblings),
        ).map(Arc::new)
    }

    pub(super) fn compile_ast_to_vbc(
        &self,
        module: &Module,
        siblings: CheckedSiblings,
    ) -> Result<Arc<VbcModule>> {
        self.compile_vbc_with_layout(module, siblings, crate::Session::declaration_layout)
    }

    /// Immediate execution needs capabilities and the declaration layout.
    /// Select them together at the usual layout query, after source checks.
    pub(super) fn compile_interpreted_vbc(
        &self,
        module: &Module,
        siblings: CheckedSiblings,
    ) -> Result<Arc<VbcModule>> {
        self.compile_vbc_with_layout(module, siblings, |session| {
            #[cfg(feature = "aot")]
            {
                Ok(session.execution_target()?.map(|facts| facts.layout))
            }
            #[cfg(not(feature = "aot"))]
            session.declaration_layout()
        })
    }

    fn compile_vbc_with_layout(
        &self,
        module: &Module,
        siblings: CheckedSiblings,
        layout: fn(&crate::Session) -> Result<Maybe<verum_vbc::target_layout::TargetLayout>>,
    ) -> Result<Arc<VbcModule>> {
        // This path can be entered in runtime-only mode. A staged computation
        // still requires original-source admission before its body is erased.
        let CodegenSources { entry: materialized, siblings: sibling_modules, owners, operations } =
            self.materialize_codegen_sources(module, CodegenInputs::Project(siblings))?;
        let module = &materialized;
        // Phase 4.4: Dependent-type verification at module boundary.
        // The `DependentVerifier` orchestrator dispatches accumulated
        // goals (cubical equality, universe constraints, sheaf descent,
        // epistemic invariants) and checks instance coherence across
        // all `implement P for T` blocks in the module. This runs
        // *before* proof erasure so that theorems, axioms, and proof
        // bodies are still available for verification.
        //

        // The orchestrator is fire-and-report: it does not block
        // compilation on verification failure — diagnostics are
        // emitted, and the pipeline continues. This matches the
        // gradual-verification philosophy: `@verify(formal)` goals
        // that fail are reported but do not prevent `@verify(runtime)`
        // code from compiling.
        #[cfg(feature = "smt-verification")]
        {
            use verum_verification::dependent_verification::DependentVerifier;
            let mut verifier = DependentVerifier::new();

            // Instance coherence: scan implement blocks for
            // duplicate protocol implementations on the same type.
            for item in module.items.iter() {
                if let verum_ast::decl::ItemKind::Impl(impl_block) = &item.kind {
                    if let verum_ast::decl::ImplKind::Protocol {
                        protocol, for_type, ..
                    } = &impl_block.kind
                    {
                        let protocol_name = protocol
                            .segments
                            .iter()
                            .map(|s| match s {
                                verum_ast::ty::PathSegment::Name(id) => id.name.as_str(),
                                _ => "_",
                            })
                            .collect::<Vec<_>>()
                            .join(".");
                        let type_name = format!("{:?}", for_type.kind);
                        let location = format!("module:{}", item.span.start);

                        verifier.instance_registry_mut().register(
                            verum_types::instance_search::InstanceCandidate::new(
                                protocol_name,
                                type_name,
                            )
                            .at(location),
                        );
                    }
                }
            }

            // Feed deferred verification goals from the type-checker
            // into the orchestrator. These are Type::Eq failures that
            // the cubical bridge couldn't resolve and universe
            // constraints the local solver left undecided.
            for goal in self.deferred_verification_goals.iter() {
                match goal {
                    verum_types::infer::DeferredVerificationGoal::CubicalEquality {
                        lhs,
                        rhs,
                        ..
                    } => {
                        use verum_types::cubical_bridge::eq_to_cubical;
                        verifier.add_goal(
                            verum_verification::dependent_verification::DependentGoalKind::CubicalEquality {
                                lhs: eq_to_cubical(lhs),
                                rhs: eq_to_cubical(rhs),
                            },
                        );
                    }
                    verum_types::infer::DeferredVerificationGoal::UniverseConstraints {
                        constraints,
                    } => {
                        verifier.add_goal(
                            verum_verification::dependent_verification::DependentGoalKind::UniverseConstraints(
                                constraints.clone(),
                            ),
                        );
                    }
                }
            }

            let report = verifier.verify_all();
            if !report.is_all_good() {
                tracing::warn!(
                    "Dependent verification: {} verified, {} refuted, {} undetermined, coherence {}",
                    report.verified_count(),
                    report.refuted_count(),
                    report.undetermined_count(),
                    if report.coherence.is_coherent() {
                        "clean"
                    } else {
                        "violated"
                    },
                );
            }
        }

        // Phase 4.5: Proof erasure — strip all proof-level items (theorem,
        // lemma, corollary, axiom, tactic) before VBC codegen. This formally
        // enforces the VBC-first architecture invariant that runtime carries
        // zero proof-term overhead. The VBC codegen itself has a defensive
        // skip for the same item kinds, but doing it upstream keeps the
        // module in a canonical runtime-only form.
        //

        // Gated on [codegen].proof_erasure. When the flag is disabled,
        // proof terms survive into VBC and become runtime values — used
        // by research scenarios that inspect the proof witness at
        // runtime. Default: true (production path).
        let proof_erasure_on = self.session.language_features().codegen.proof_erasure;
        let erased_module = if proof_erasure_on {
            let (m, erasure_stats) =
                crate::phases::proof_erasure::erase_proofs_from_module(module.clone());
            if erasure_stats.total_erased() > 0 {
                tracing::debug!(
                    "Proof erasure: {} proof items stripped before VBC codegen",
                    erasure_stats.total_erased()
                );
            }
            m
        } else {
            tracing::debug!(
                "Proof erasure SKIPPED ([codegen] proof_erasure = false); \
                 proof terms will survive into VBC"
            );
            module.clone()
        };
        let module = &erased_module;

        // Get profile from session and configure VBC codegen accordingly
        let profile = self.session.options().profile;
        let config = CodegenConfig {
            module_name: "main".to_string(),
            debug_info: self.session.options().debug_info,
            // Was the literal `0`, alone among these fields in not
            // reading the session.  Codegen consults it: the two FFI
            // contract sites at `expressions.rs:7391` / `7425` emit
            // `requires` / `ensures` assertions under
            // `optimization_level() < 2`, commented "debug mode only".
            // With the literal they were emitted at every level, `-O2`
            // included — a release-elision that never elided because
            // the flag never arrived (T0751).
            optimization_level: self.session.options().optimization_level,
            // Default-off (matches CodegenConfig::default()) — the
            // structural validator currently rejects ~8000 dangling
            // `TypeId(515)` (= Maybe) references emitted by the
            // stdlib's pre-existing well-known-type emit gap (see
            // `codegen/mod.rs:480` comment block). With `validate:
            // true` here, every `verum run` aborts at codegen-finalize
            // before reaching the interpreter — silently breaking
            // hello-world and downstream weft probes. CI / release
            // paths still flip the gate on through
            // `CodegenConfig::with_validation()`. Keeping it off in
            // the user-facing pipeline is consistent with the existing
            // "Default lenient" architectural intent below for
            // `strict_codegen`.
            validate: false,
            source_map: false,
            // The SESSION's config, not the host's.  `Session::
            // build_target_config` is what resolves `--target`, the
            // manifest's `[profile.*].debug_assertions`, `--cfg`
            // features and custom flags; `TargetConfig::host()`
            // resolves none of them and was what stood here.
            //
            // This field is not decorative.  `CodegenContext.target_os`
            // is filled from it (`codegen/mod.rs:1971`) and its own
            // doc-comment calls it "the canonical input for
            // cross-compilation-correct code emission — every codegen
            // path that materialises a platform-divergent constant …
            // MUST consult this field rather than the host platform".
            // Filled from `host()`, it WAS the host platform, so the
            // rule could not be obeyed by obeying it.
            target_config: self.session.cfg_evaluator().config().clone(),
            target_layout: layout(self.session)?,
            // V-LLSI profile configuration
            is_interpretable: profile.is_vbc_interpretable(),
            is_systems_profile: profile == crate::profile_system::Profile::Systems,
            is_embedded: self.session.options().is_embedded(),
            // #110 strict-codegen plumbing: read from
            // `LintConfig.strict_codegen`. Default remains lenient
            // (the field defaults to false) so existing pipelines
            // are unaffected. CI / release / `--strict-codegen` CLI
            // flag flip it on — bug-class skips
            // (UndefinedFunction, WrongArgumentCount, TypeMismatch,
            // …) become hard errors. `Irreducible` skips
            // (UnsupportedExpr, NotImplemented, …) remain debug
            // traces regardless — those are interpreter limitations,
            // not codebase defects.
            strict_codegen: self.session.options().lint_config.strict_codegen,
            stage5_base: None,
        };

        let mut codegen = VbcCodegen::with_config(config);
        // initialize() starts a fresh declaration pool. It must precede all
        // imported functions, protocols, aliases and mount bindings.
        codegen.initialize();

        // #122 — bridge stdlib-prep registry into the user-side codegen.
        //
        // Pre-fix the user-side `VbcCodegen` started with an empty
        // `ctx.functions` HashMap. Stdlib functions registered in the
        // earlier `Phase0CoreCompiler::compile_core` pass (which uses
        // its own `VbcCodegen` instance, exports to
        // `pipeline.global_function_registry`) were invisible to user
        // code's compile_call lookups — every user call to a stdlib
        // intrinsic (`write_stderr`, `random_bytes`, `exit_process`,
        // etc.) surfaced as `[lenient] SKIP fn caller (bug-class):
        // undefined function: write_stderr`.
        //
        // The fix is to feed the global function registry the same
        // way stdlib_bootstrap.rs:919 does for cross-stdlib-module
        // compilation. After this call every symbol that any earlier
        // codegen instance registered (including `@intrinsic` extern
        // declarations and `mount X.Y as Z` aliases) is visible to
        // the user-side compile_item / compile_call path.
        if !self.global_function_registry.is_empty() {
            codegen.import_function_registry(&self.global_function_registry);
        }
        if !self.global_protocol_registry.is_empty() {
            codegen.import_protocols(&self.global_protocol_registry);
        }

        // MOUNT-BINDING-CARRY-1 (T0148) — AFTER `import_functions`, which
        // is what makes the seeded keys resolvable: a binding is installed
        // only when its qualified key names a function this codegen can
        // see. Without it the mount authority is empty for every
        // re-exported name and the call site falls back to bare-name
        // resolution, where (name, arity) first-wins handed `sqrt/1` to
        // core.database.sqlite.native.builtins.math_fns.
        if !self.resolved_mount_bindings.is_empty() {
            codegen.import_mount_bindings(&self.resolved_mount_bindings);
        }

        // The mandatory embedded archive load below seeds its aliases even
        // for an empty import set. Only a separately supplied index needs
        // an earlier pass, so its declarations win on name collisions.
        if !self.stdlib_metadata.is_embedded()
            && let Some(metadata) = self.stdlib_metadata.get()
        {
            seed_reexport_type_aliases_from_index(&mut codegen, metadata);
        }

        // Run CBGR tier analysis: escape analysis → tier determination
        // → RefChecked/RefUnsafe emission. Promotes non-escaping refs
        // from Tier 0 (~15ns) to Tier 1 (0ns).
        //

        // #118 — correctness fix + parallelisation.
        //

        // Pre-fix the merge loop iterated `0..func_tc.decision_count()`
        // and constructed `ExprId(i)` for `i in 0..N`, but
        // `from_analysis_result` populates decisions with span-encoded
        // `ExprId(start<<32|end)` keys. The `get_tier(ExprId(i))`
        // lookup always missed and the merge silently inserted only
        // `default_tier` (Tier0). CBGR tier promotion was therefore
        // NEVER applied to user code — every reference got Tier 0
        // CBGR overhead at runtime, defeating the language's headline
        // memory-safety/perf trade-off. Now we use the canonical
        // `iter_decisions()` API so real ExprId-keyed promotions reach
        // codegen. Per-function analyses also fan out via rayon —
        // each `TierAnalyzer` is independent, results merge into the
        // module-level `TierContext` under a single Mutex held only
        // for the per-function append (microsecond-scale).
        let tier_start = std::time::Instant::now();
        let tier_context = {
            use crate::phases::cfg_constructor::CfgConstructor;
            use verum_cbgr::tier_analysis::TierAnalyzer;
            let module_cfg = CfgConstructor::from_module(module);
            let parallel_tier = std::env::var("VERUM_NO_PARALLEL_TIER").is_err();

            let aggregate = std::sync::Mutex::new(TierContext::new());
            let analyse_one = |func_cfg: &crate::phases::cfg_constructor::FunctionCfg| {
                let analyzer = TierAnalyzer::with_config(
                    func_cfg.cfg.clone(),
                    verum_cbgr::tier_analysis::TierAnalysisConfig::minimal(),
                );
                let analysis_result = analyzer.analyze();
                let func_tc = TierContext::from_analysis_result(&analysis_result);
                let mut g = aggregate.lock().unwrap();
                g.merge_from(&func_tc);
            };

            if parallel_tier && module_cfg.functions.len() > 1 {
                use rayon::prelude::*;
                let cfgs: Vec<_> = module_cfg.functions.values().collect();
                cfgs.par_iter().for_each(|func_cfg| analyse_one(func_cfg));
            } else {
                for (_func_id, func_cfg) in module_cfg.functions.iter() {
                    analyse_one(func_cfg);
                }
            }

            let mut tc = aggregate.into_inner().unwrap();
            tc.enabled = true;
            tc
        };
        codegen.set_tier_context(tier_context);
        debug!(
            "tier analysis in compile_ast_to_vbc took {:.2}s",
            tier_start.elapsed().as_secs_f64()
        );

        // Single-path archive-driven epic (T2): the embedded
        // precompiled stdlib `VbcArchive` is the ONLY source of stdlib
        // types and function info.  Source-driven codegen of stdlib
        // is removed entirely — there are no alternative paths.
        //
        // Production builds embed the archive via `build.rs`.  If
        // it's absent (only happens during compiler bootstrap before
        // T3/T4 land), error out loudly: building user code without
        // a stdlib archive is a configuration error, not a fallback
        // we should silently paper over.
        let cache = crate::archive_ctx_loader::embedded_runtime_cache().ok_or_else(|| {
            anyhow::anyhow!(
                "no precompiled stdlib archive embedded in this verum binary — \
                 single-path archive-driven codegen requires `target/precompiled-stdlib/runtime.vbca`. \
                 Run `verum stdlib precompile` and rebuild verum to embed the archive."
            )
        })?;
        let archive = cache.archive();
        if std::env::var("VERUM_TRACE_CODEGEN_PATH").is_ok() {
            eprintln!(
                "[compile_ast_to_vbc] archive-driven: {} modules, {} KB",
                archive.module_count(),
                crate::embedded_stdlib_vbc::embedded_size_bytes() / 1024,
            );
        }

        // T1 archive → ctx, lazy mount-driven registration.  Walks the
        // user `Module`'s `mount` declarations + transitively-required
        // names, registers ONLY those FunctionInfo entries from the
        // archive.  For a hello.vr that mounts ~5 stdlib symbols, this
        // touches ~5 of the 7484 archive entries — typically <1ms.
        //
        // The full table is still built lazily on demand via
        // `apply_lazy`'s fallback path (codegen's
        // `find_function_by_suffix` redirect chain triggers
        // re-registration on miss).  Cost amortises across
        // compilations within the same process for REPL / watch /
        // test-runner workflows.
        let t_pop = std::time::Instant::now();
        // Split borrows so apply_lazy can REMAP each archive-local
        // FunctionId to a globally-unique slot.  Without this, two
        // archive modules with overlapping local ids (canonical
        // example: `core.text.Text.trim_end_matches` and
        // `core.shell.script.args` both at id=0 within their
        // respective module-local function tables) collapse onto a
        // single `ctx.functions` slot — `emit_missing_stub_descriptors`
        // then emits exactly one stub for id=0 with whichever name
        // wins the longest-dotted tiebreak, and Call(0) at runtime
        // dispatches every call site through that one name's
        // intercept (or, when no intercept matches, returns Unit).
        // Combined archive load: function table + type table in a
        // single walk, so each archive module is decoded exactly once
        // (apply_lazy + import_types_for_module previously decoded the
        // same module twice — measurable cold-start regression on
        // scripts with deep mount trees).  Function/id remap and
        // type-side first-wins discipline are layered inside.
        // T1126: the cog's other files travel in `project_modules`, not
        // as items of `module`, so they have to be handed over
        // explicitly — the name harvest that decides what is registered
        // from the archive is otherwise blind to every mount that lives
        // in a sibling file.
        let (fn_modules, type_modules) = cache.apply_with_operations(
            &mut codegen,
            module,
            &sibling_modules,
            &operations,
        )?;
        tracing::debug!(
            target: "compile_ast_to_vbc",
            "archive lazy apply (combined): {} fn-modules + {} type-modules in {:.2}ms",
            fn_modules,
            type_modules,
            t_pop.elapsed().as_secs_f64() * 1000.0,
        );
        tracing::debug!(
            target: "compile_ast_to_vbc",
            "archive lazy pre-population in {:.2}ms",
            t_pop.elapsed().as_secs_f64() * 1000.0,
        );
        if std::env::var("VERUM_TRACE_CODEGEN_PATH").is_ok() {
            eprintln!(
                "[compile_ast_to_vbc] T1 lazy apply: {:.2}ms",
                t_pop.elapsed().as_secs_f64() * 1000.0
            );
        }

        // Even an empty table selects checked lowering. A lost, ambiguous
        // or replaced site must never fall back to the untyped VM layout.
        codegen.set_checked_map_literals(operations.into_map_literals());

        // User module: protocols + declarations + bodies.  Stdlib
        // walking is gone entirely.
        let trace_path = std::env::var("VERUM_TRACE_CODEGEN_PATH").is_ok();
        let t_user = std::time::Instant::now();
        macro_rules! step_mark {
            ($s:expr) => {
                if trace_path {
                    eprintln!("[codegen-step] {} (t+{:.1}ms)", $s, t_user.elapsed().as_secs_f64() * 1000.0);
                }
            };
        }
        // Match each selected source protocol and its defaults against the imported
        // archive descriptor before a user implementation can select that head.
        self.seed_codegen_sources(&mut codegen, module, &sibling_modules)?;
        crate::single_module::emit_source_bodies(
            &mut codegen, module, &sibling_modules, &owners, true, Some(cache), |phase| { step_mark!(phase); },
        )?;
        step_mark!("compile_module_items DONE");
        if trace_path {
            eprintln!(
                "[compile_ast_to_vbc] user codegen: {:.2}ms",
                t_user.elapsed().as_secs_f64() * 1000.0
            );
        }
        // T0706 — supplemental archive merge from RESOLVED dispatch
        // names.  The pre-codegen harvest reads the raw AST, so a
        // method reachable only through a resolved receiver type
        // (alias canonicalisation `Byte`→`UInt8`, prim-mangle
        // `byte$to_hex`) never entered the keep set and its body was
        // absent at dispatch.  The emitted instruction stream is the
        // oracle; merge exactly what it names.  Runs BEFORE finalize
        // so supplemental bodies join the id remap like every other
        // merged body.
        {
            let extra = codegen.collect_post_codegen_dispatch_names();
            if !extra.is_empty() {
                let merged =
                    cache.apply_lazy_supplemental(&mut codegen, extra)?;
                if merged > 0 {
                    step_mark!("supplemental archive merge");
                }
            }
        }
        let t_fin = std::time::Instant::now();
        let mut vbc_module = codegen
            .finalize_module()
            .map_err(|e| anyhow::anyhow!("VBC codegen error (finalize): {}", e))?;
        if trace_path {
            eprintln!(
                "[compile_ast_to_vbc] finalize_module: {:.2}ms",
                t_fin.elapsed().as_secs_f64() * 1000.0
            );
        }

        vbc_module.source_dir = Some(self.session.execution_source_dir().to_string_lossy().into_owned());

        // T6604: derive verified, digest-bound TypedExecutionFacts (`VBTF v1`)
        // on the finalized executable assembly before dispatch synthesis.
        vbc_module.typed_facts =
            verum_vbc::typed_facts::TypedExecutionFacts::derive_for_module(&vbc_module);

        // T0103 LEG-2b: this is an EXECUTION assembly (the module the
        // interpreter runs and the AOT pipeline lowers) — materialize
        // registry-intrinsic wrapper bodies for band names the ranked
        // resolution in `build_module` could not bind (re-export
        // spellings of intrinsic fn-forms like
        // `core.base.primitives.eq`). Kept out of `build_module`
        // itself so archive-encoding paths never serialize
        // synthesized bodies.
        let wrapper_count = vbc_module.synthesize_intrinsic_band_wrappers();
        // T0106: precompute dyn-carrier protocol dispatch on this
        // execution assembly (same discipline — an execution module,
        // kept out of build_module so encoding paths never see it).
        let _ = vbc_module.resolve_protocol_dispatch();
        if wrapper_count > 0 {
            tracing::debug!(
                target: "compile_ast_to_vbc",
                "T0103: bound {} band reference(s) to synthesized intrinsic wrappers",
                wrapper_count
            );
        }

        // Phase 6d: optional linker-merge with the embedded
        // precompiled stdlib archive. Gated strictly on
        // `VERUM_LINKER_MERGE=1` for opt-in testing.
        //
        // Cross-compilation (`--target X`) MUST NOT auto-enable this leg
        // (T5599): `apply_lazy_with_types` + `apply_lazy_supplemental`
        // have already lazily merged the needed stdlib bodies into
        // `vbc_module`, and native LLVM lowering already branches on
        // `module.get_triple()`. Auto-running `VbcLinker::add_archive` +
        // `add_user_module` on top of an already-merged `vbc_module`
        // double-linked stdlib bodies (producing competing definitions
        // such as `core.base.result.Result.map_err`).
        let linker_merge = std::env::var("VERUM_LINKER_MERGE").is_ok();
        if linker_merge {
            if let Some(archive) = crate::embedded_stdlib_vbc::get_runtime_archive() {
                let target_triple = self
                    .session
                    .options()
                    .target_triple
                    .as_ref()
                    .map(|t| t.as_str().to_string())
                    .unwrap_or_else(|| std::env::consts::ARCH.to_string()
                        + "-"
                        + std::env::consts::OS);
                let mut linker = verum_vbc::linker::VbcLinker::new(&target_triple);
                if let Err(e) = linker.add_archive(archive) {
                    tracing::warn!(
                        target: "compile_ast_to_vbc",
                        "VERUM_LINKER_MERGE: archive merge failed ({}); falling back to source-driven codegen",
                        e
                    );
                } else if let Err(e) = linker.add_user_module(vbc_module.clone()) {
                    tracing::warn!(
                        target: "compile_ast_to_vbc",
                        "VERUM_LINKER_MERGE: user module merge failed ({}); falling back to source-driven codegen",
                        e
                    );
                } else {
                    let mut merged = linker.finalize();
                    tracing::info!(
                        target: "compile_ast_to_vbc",
                        "VERUM_LINKER_MERGE: merged {} stdlib modules + user module — {} functions, {} types",
                        archive.module_count(),
                        merged.functions.len(),
                        merged.types.len(),
                    );
                    // T0103 LEG-2b: the linker-merged module is a fresh
                    // assembly — recompute the band map on the final
                    // table, then synthesize intrinsic wrappers for the
                    // residue (same discipline as the source-driven
                    // path above).
                    let _ = merged.resolve_external_bands();
                    merged.typed_facts =
                        verum_vbc::typed_facts::TypedExecutionFacts::derive_for_module(&merged);
                    let _ = merged.synthesize_intrinsic_band_wrappers();
                    let _ = merged.resolve_protocol_dispatch();
                    trace_module_fingerprint(&merged, "merged");
                    return Ok(std::sync::Arc::new(merged));
                }
            }
        }

        trace_module_fingerprint(&vbc_module, "plain");
        Ok(std::sync::Arc::new(vbc_module))
    }


    /// Retain stdlib modules that contain compilable function bodies.
    ///
    /// After type-checking, we clear modules whose ASTs are no longer needed.
    /// Modules with function implementations (function bodies with statements)
    /// are retained so their bodies can be compiled to VBC → LLVM.
    /// Modules containing only type/protocol declarations are cleared — their
    /// type information was already extracted during type-checking.
    ///
    /// `user_module`, when provided, is scanned for `mount` statements and any
    /// stdlib modules matching the mount target (plus their submodules) are
    /// retained. Without this, user code that mounts a stdlib module outside
    /// the `ALWAYS_INCLUDE` allowlist (e.g. `mount core.term.layout.Rect`)
    /// would lose the impl-block ASTs before VBC codegen runs, the impl
    /// methods would never reach `compile_module_items_lenient`, and the
    /// LLVM backend would emit unresolved `Call`s that const-fold to bogus
    /// pointers — the bug tracked by `vcs/specs/L0-critical/vbc/aot_stdlib_return/`.
    pub(super) fn clear_non_compilable_stdlib_modules(&mut self, user_module: Option<&Module>) {
        // Only retain stdlib modules whose functions are actually compiled to
        // native code via VBC → LLVM. Most stdlib modules only provide type
        // definitions used during type checking and should be dropped to avoid
        // compiling thousands of unreachable functions.
        //

        // Modules in ALWAYS_INCLUDE have compiled implementations that the AOT
        // pipeline dispatches to (Strategy 1/2 in instruction.rs).
        const ALWAYS_INCLUDE: &[&str] = &[
            // Platform sys modules — retained so that mount aliases
            // (e.g., futex_wait as sys_futex_wait) can resolve across modules.
            // libsystem/syscall MUST be retained for pthread FFI declarations
            // that thread/mutex/condvar modules import via `mount super.libsystem.{...}`.
            "core.sys.darwin.libsystem",
            "core.sys.darwin.thread",
            "core.sys.linux.syscall",
            "core.sys.linux.thread",
            // T0.6.1 — per-platform TLS providers: thread_entry's
            // create_thread_tls call resolves through these (one
            // platform module wins the conditional cfg). Pre-T0.6.1
            // they were missing from the AOT-retention list and the
            // top-level `thread_entry` function bug-class lenient-
            // SKIPped, leaving the runtime entry without thread-local
            // storage init.
            "core.sys.darwin.tls",
            "core.sys.linux.tls",
            // Collections
            "core.collections.list",
            "core.collections.map",
            "core.collections.set",
            "core.collections.deque",
            "core.collections.heap",
            "core.collections.btree",
            "core.collections.slice",
            // Text
            "core.text.text",
            "core.text.char",
            "core.text.format",
            // Base types
            "core.base.maybe",
            "core.base.result",
            "core.base.ordering",
            // T0.6.1 — typed-OOM allocation primitives. core.base.memory
            // hosts try_alloc / try_alloc_zeroed / try_realloc that
            // List / Map / Text / Deque / Heap call from
            // try_with_capacity / try_grow / try_resize. Without retention
            // here, the AOT cull dropped memory's AST before VBC codegen
            // and every fallible-allocation API ended up bug-class
            // lenient-SKIPped (#200 follow-up; companion to the
            // type-checking ALWAYS_INCLUDE entry around line 11061).
            "core.base.memory",
            // Time
            "core.time.duration",
            // Sync
            "core.sync.mutex",
            "core.sync.condvar",
            "core.sync.rwlock",
            "core.sync.semaphore",
            "core.sync.barrier",
            "core.sync.once",
            "core.sync.atomic",
            // Async
            "core.async.channel",
            "core.async.generator",
            // spawn_with and parallel excluded from AOT retention:
            // Their free functions (execute_with_retry, parallel_map) have
            // common names that collide with user code. LLVMAddFunction returns
            // the existing function for same-name same-arity functions, causing
            // body corruption. User code that redefines these functions works
            // correctly without the stdlib versions.
            // "core.async.spawn_with",
            // "core.async.parallel",
            // Runtime context bridge for AOT
            "core.runtime.ctx_bridge",
            // Memory / CBGR allocator — required for user code that
            // constructs Shared<T>, Weak<T>, or other CBGR-tracked
            // reference types. Without these, the stdlib Shared::new
            // call site resolves at type-check time but has no body at
            // codegen, producing "undefined function: get_heap" errors.
            // See KNOWN_ISSUES.md "Shared<T> / CBGR-allocator Bootstrap".
            "core.mem.allocator",
            "core.mem.heap",
            // Capability-audit substrate (#202). MUST be retained
            // alongside `core.mem.header` because every CBGR writer
            // entry point (try_revoke / attenuate_capabilities /
            // increment_ref_count / decrement_ref_count /
            // increment_generation) emits a `record_*` call into the
            // audit ring. Without these in the retained set, the
            // codegen skips the writer methods (bug-class) and CBGR
            // primitives have no working bodies.
            "core.mem.cap_audit_ring",
            "core.mem.cap_audit",
            "core.mem.header",
            "core.mem.thin_ref",
            "core.mem.fat_ref",
            "core.mem.epoch",
            "core.mem.size_class",
            "core.mem.capability",
            "core.mem.raw_ops",
            // T0.6.1 — segment-classification constants used by
            // LocalHeap.alloc_huge / LocalHeap.free for the
            // SEGMENT_HUGE branch. Without retention, both methods
            // bug-class lenient-SKIP because SEGMENT_HUGE resolves
            // as undefined at codegen.
            "core.mem.segment",
            // I/O — excluded from AOT retention: core.io.fs read()/write()
            // FFI declarations conflict with LLVM builtins (wrong arg count).
            // Included in the type-checking ALWAYS_INCLUDE list (list 1) above.
            // #122 — see list 1 for the full rationale; this list governs
            // which modules survive the post-typecheck cull, and panic.vr
            // / runtime.os transitively must be retained for the codegen
            // to register `write_stderr` / `exit_process` in
            // ctx.functions for the user-side compile pass.
            "core.base.panic",
            "core.intrinsics.runtime.os",
            // #122 — `core.sys.common` hosts `random_bytes` /
            // `read` / `write` / `pread` / `pwrite` / locking / sync
            // primitives used as aliased mounts across the stdlib
            // (Ed25519/X25519/ULID/nanoid/backoff CSPRNG seeding,
            // io.fs writers, sync.condvar). Pre-fix the post-
            // typecheck retention culled this module → its function
            // bodies never compiled → `register_import_aliases` for
            // any consumer's `mount core.sys.common.random_bytes
            // as sys_random_bytes` couldn't resolve the qualified
            // target → alias never registered → bug-class lenient
            // SKIP for every fill_random / OS-syscall site.
            "core.sys.common",
        ];

        // Collect user-mounted module paths so their ASTs survive the cull.
        // A user `mount core.term.layout.Rect` should keep `core.term.layout`,
        // `core.term.layout.rect` (the module the type lives in), and every
        // other submodule under the mounted prefix that participates in type
        // resolution. We do not filter by AST shape here — the per-item
        // lenient compilation already skips functions whose bodies fail to
        // compile, so a few extra type-only modules cost nothing.
        let mut user_mount_prefixes: Vec<String> = Vec::new();
        if let Some(module) = user_module {
            for item in &module.items {
                if let verum_ast::ItemKind::Mount(mount_decl) = &item.kind {
                    let parent = self.extract_import_module_path(&mount_decl.tree.kind);
                    if !parent.is_empty() {
                        user_mount_prefixes.push(parent);
                    }
                    // Also remember the *full* mounted path (incl. last
                    // segment). `extract_import_module_path` strips the last
                    // segment because it usually names an item rather than a
                    // module, but when the mount targets a module directly
                    // (e.g. `mount core.sys.darwin.libsystem`) the full path
                    // is the one we need.
                    use verum_ast::MountTreeKind;
                    if let MountTreeKind::Path(path) = &mount_decl.tree.kind {
                        // Same extraction policy as the other sites in
                        // this file — preserve Super/Relative as
                        // "super" so downstream consumers see the
                        // structural prefix rather than a silently-
                        // truncated path. See the user-mount loop at
                        // ~line 11158 and the closure walker at
                        // ~line 11336 for the full bug-class context.
                        let full = path
                            .segments
                            .iter()
                            .filter_map(|seg| match seg {
                                verum_ast::ty::PathSegment::Name(ident) => {
                                    Some(ident.name.as_str().to_string())
                                }
                                verum_ast::ty::PathSegment::Super
                                | verum_ast::ty::PathSegment::Relative => Some("super".to_string()),
                                _ => None,
                            })
                            .collect::<Vec<_>>()
                            .join(".");
                        if !full.is_empty() {
                            user_mount_prefixes.push(full.clone());
                            // `std.*` aliasing: stdlib modules live under
                            // `core.*` in self.modules, so translate here.
                            if let Some(rest) = full.strip_prefix("std.") {
                                user_mount_prefixes.push(format!("core.{rest}"));
                            }
                            if !full.starts_with("core.") && !full.starts_with("std.") {
                                user_mount_prefixes.push(format!("core.{full}"));
                            }
                        }
                    }
                }
            }
        }

        let retains_user_path = |p: &str| -> bool {
            user_mount_prefixes.iter().any(|prefix| {
                // Exact match, ancestor (parent module of item), or descendant
                // (submodule under a mounted prefix).
                p == prefix
                    || p.starts_with(&format!("{prefix}."))
                    || prefix.starts_with(&format!("{p}."))
            })
        };

        // #117 — augment the user-mount-prefix retention with the
        // *transitive-mount* reachability set computed by the stdlib
        // dep graph. Without this, a stdlib module M2 that's mounted
        // *indirectly* (via M1's `mount …M2` body, where the user
        // only writes `mount …M1` themselves) gets pruned even though
        // M1's compiled body references M2's symbols. The downstream
        // symptom is `[lenient] SKIP method.X (bug-class): undefined
        // function: <symbol>` for every M2 symbol M1 calls.
        //
        // The original failure shape that motivated this: user mounts
        // `core.collections.{Map}` → `core.collections.bloom` is
        // re-exported by `collections/mod.vr` and pulled into the
        // compile set → bloom.vr's body mounts
        // `core.random.secure.{fill_secure}` → rng was NOT in
        // user_mount_prefixes (no user wrote `core.security`) so
        // `clear_non_compilable_stdlib_modules` dropped its AST →
        // BloomFilter.try_new lenient-SKIPs on every audit.
        //
        // The dep-graph reachability set already follows every
        // transitive `mount` edge (#109's foundation). Use it as a
        // SECOND retention oracle, unioned with the user-prefix one
        // so we never prune a module the user transitively needs.
        let reachable_stdlib: Option<std::collections::HashSet<String>> =
            user_module.and_then(crate::stdlib_reachability::compute_reachable_stdlib_modules);

        let total_before = self.modules.len();
        let retained: Map<Text, Arc<Module>> = self
            .modules
            .drain()
            .filter(|(path, _module)| {
                let p = path.as_str();
                ALWAYS_INCLUDE.contains(&p)
                    || retains_user_path(p)
                    || reachable_stdlib
                        .as_ref()
                        .is_some_and(|set| set.contains(p))
            })
            .collect();

        let retained_count = retained.len();
        self.modules = retained;
        debug!(
            "Retained {}/{} stdlib modules for AOT compilation ({} user-mount paths)",
            retained_count,
            total_before,
            user_mount_prefixes.len()
        );
    }
}

/// T0363 — CODEGEN-MOUNT-ALIAS-DISPATCH-1: seed cross-module TYPE
/// re-export renames into a user module's `type_aliases`, the codegen twin
/// of the T0244 type-checker leg.
///
/// A stdlib module that re-exports a type under a new name
/// (`core/term/layout/mod.vr`'s `public mount
/// .constraint.{LayoutConstraint as Constraint}`) makes `Constraint` a
/// rename-alias of the true carrier `LayoutConstraint`. The archive records
/// this in `CoreMetadata.module_reexports` as `(local_name, true_name,
/// source_module)` triples — the `true_name` field T0244 added and
/// `pipeline/loading.rs` already folds into the type-checker's export shards.
/// But an archive-loaded stdlib module carries a synthetic EMPTY AST, so the
/// codegen's own `process_import_tree` (which records source-level
/// `mount X as Y` renames into `type_aliases`) never runs for it. Without
/// this seed, `VbcCodegen::resolve_type_alias("Constraint")` returns
/// identity, `Constraint.Length(40)` fails the `is_type_ns` recognition in
/// `compile_method_call`, and dispatches against an Int — the runtime
/// "method 'Length' not found on receiver of runtime kind Int" panic that
/// gated `term/layout/constraint`'s 10 variant tests.
///
/// Classification mirrors loading.rs's fold: only a leaf whose alias spelling
/// differs from the true name AND whose true name is a declared TYPE (not a
/// function/module rename) becomes a type alias. For example, retain
/// `LayoutConstraint as Constraint` but skip `read as read_file`.
/// `import_type_aliases` is
/// additive/first-wins, so a module's own alias declarations always win.
///
/// The embedded archive loader supplies this index for ordinary compiles.
/// A pipeline with injected metadata seeds its own declarations first.
pub(crate) fn seed_reexport_type_aliases_from_index(
    codegen: &mut VbcCodegen,
    metadata: &verum_types::core_metadata_index::CoreMetadataIndex,
) {
    if let Some(in_mem) = metadata.as_in_memory() {
        seed_reexport_type_aliases(codegen, in_mem);
        return;
    }
    let mut reexport_type_aliases: std::collections::HashMap<String, String> =
        std::collections::HashMap::new();
    for (facade, leaves) in metadata.module_reexports().iter() {
        for (local_name, true_name, source_module) in leaves.iter() {
            codegen.retain_nominal_reexport(
                &format!("{facade}.{local_name}"),
                &format!("{source_module}.{true_name}"),
            );
            if local_name.as_str() == true_name.as_str() {
                continue;
            }
            if !metadata.contains_type(true_name.as_str()) {
                continue;
            }
            let qualified = format!("{}.{}", source_module.as_str(), true_name.as_str());
            let qualified_stripped = source_module
                .as_str()
                .strip_prefix("core.")
                .map(|stripped| format!("{}.{}", stripped, true_name.as_str()));
            let is_function = metadata.contains_function(qualified.as_str())
                || qualified_stripped
                    .as_ref()
                    .is_some_and(|k| metadata.contains_function(k.as_str()))
                || metadata.contains_function(true_name.as_str());
            if is_function {
                continue;
            }
            reexport_type_aliases
                .entry(local_name.as_str().to_string())
                .or_insert_with(|| true_name.as_str().to_string());
        }
    }
    if let Some(summaries) = metadata.alias_summaries() {
        for summary in summaries {
            let target_base = summary
                .target
                .as_str()
                .split('<')
                .next()
                .unwrap_or(summary.target.as_str())
                .rsplit('.')
                .next()
                .unwrap_or(summary.target.as_str());
            if target_base.is_empty() || target_base == summary.key.as_str() {
                continue;
            }
            reexport_type_aliases
                .entry(summary.key.as_str().to_string())
                .or_insert_with(|| target_base.to_string());
        }
    }
    if !reexport_type_aliases.is_empty() {
        codegen.import_type_aliases(&reexport_type_aliases);
    }
}

pub(crate) fn seed_reexport_type_aliases(
    codegen: &mut VbcCodegen,
    metadata: &verum_types::core_metadata::CoreMetadata,
) {
    let mut reexport_type_aliases: std::collections::HashMap<String, String> =
        std::collections::HashMap::new();
    for (facade, leaves) in metadata.module_reexports.iter() {
        for (local_name, true_name, source_module) in leaves.iter() {
            // The archive stores a directory group, but a public mount may
            // name a type from a different declaring file inside that group.
            // Retain the edge even when the public spelling did not change.
            codegen.retain_nominal_reexport(
                &format!("{facade}.{local_name}"),
                &format!("{source_module}.{true_name}"),
            );
            if local_name.as_str() == true_name.as_str() {
                continue; // plain re-export, not a rename
            }
            // Only genuine TYPE targets participate.
            if !metadata.types.contains_key(true_name) {
                continue;
            }
            // Same function probe loading.rs uses, so a name that is both a
            // type and a function is not mis-seeded as a type.
            let qualified = format!("{}.{}", source_module.as_str(), true_name.as_str());
            let qualified_stripped = source_module
                .as_str()
                .strip_prefix("core.")
                .map(|stripped| format!("{}.{}", stripped, true_name.as_str()));
            let is_function = metadata
                .functions
                .contains_key(&Text::from(qualified.as_str()))
                || qualified_stripped
                    .as_ref()
                    .is_some_and(|k| metadata.functions.contains_key(&Text::from(k.as_str())))
                || metadata.functions.contains_key(true_name);
            if is_function {
                continue;
            }
            reexport_type_aliases
                .entry(local_name.as_str().to_string())
                .or_insert_with(|| true_name.as_str().to_string());
        }
    }
    // **DECLARED type aliases** (T0695 residual root): `public type
    // Byte is UInt8;` bakes a `TypeDescriptorKind::Alias` descriptor —
    // and user-side codegen never saw ANY of them (this seeder handled
    // only re-export RENAMES; the bake-side alias registry is
    // StdlibBootstrap-only — the bake≠user divergence again, T0692).
    // The measured cost: `resolve_type_alias("Byte")` returned "Byte"
    // in user compiles, the method-call composer emitted
    // `Byte.to_hex`, the loader's keep-set never wanted the REAL
    // `UInt8.to_hex`, and the CBGR by-example page died at dispatch
    // with the method absent from the merged table. Seed every
    // declared alias from the metadata truth (first-wins keeps a
    // module's own local alias declarations authoritative).
    for (name, desc) in metadata.types.iter() {
        if let verum_types::core_metadata::TypeDescriptorKind::Alias { target } =
            &desc.kind
        {
            let target_base = target
                .as_str()
                .split('<')
                .next()
                .unwrap_or(target.as_str())
                .rsplit('.')
                .next()
                .unwrap_or(target.as_str());
            if target_base.is_empty() || target_base == name.as_str() {
                continue;
            }
            reexport_type_aliases
                .entry(name.as_str().to_string())
                .or_insert_with(|| target_base.to_string());
        }
    }
    if !reexport_type_aliases.is_empty() {
        codegen.import_type_aliases(&reexport_type_aliases);
    }
}

/// Order-sensitive fingerprint of a compiled function table (T0736).
///
/// Printed when `VERUM_TRACE_MODULE_FINGERPRINT` is set. It exists because
/// `verum run` and `verum build` compile through different phase sequences
/// and only the latter can be inspected with `--emit-vbc`: two runs of one
/// unchanged source that print different fingerprints localise a
/// nondeterministic iteration to what `run` does and `build` does not.
///
/// That measurement is the point. Three earlier attempts to infer the same
/// thing from OUTCOMES — a spec that answers correctly 1 run in 8 — each
/// produced a coin flip dressed as a cause, and two were written down as
/// findings before being retracted.
///
/// Folds every function's NAME in TABLE ORDER, so a pure reordering changes
/// the value even when the set of names does not.
pub(crate) fn trace_module_fingerprint(vbc_module: &VbcModule, site: &str) {
    if std::env::var("VERUM_TRACE_MODULE_FINGERPRINT").is_err() {
        return;
    }
    let mut acc: u64 = 0xcbf2_9ce4_8422_2325;
    for f in &vbc_module.functions {
        if let Some(name) = vbc_module.get_string(f.name) {
            for byte in name.as_bytes() {
                acc ^= *byte as u64;
                acc = acc.wrapping_mul(0x0000_0100_0000_01b3);
            }
        }
        acc ^= f.bytecode_length as u64;
        acc = acc.wrapping_mul(0x0000_0100_0000_01b3);
    }
    let mut instr: u64 = 0xcbf2_9ce4_8422_2325;
    for f in &vbc_module.functions {
        let n = f.instructions.as_ref().map(|v| v.len()).unwrap_or(0) as u64;
        instr ^= n;
        instr = instr.wrapping_mul(0x0000_0100_0000_01b3);
    }
    eprintln!(
        "[module-fingerprint] site={site} functions={} strings={} types={} constants={} ctors={} names=0x{acc:016x} instrs=0x{instr:016x}",
        vbc_module.functions.len(),
        vbc_module.strings.len(),
        vbc_module.types.len(),
        vbc_module.constants.len(),
        vbc_module.global_ctors.len(),
    );
}

fn protocol_companion_source(
    file: &str,
) -> verum_vbc::codegen::CodegenResult<Option<&'static str>> {
    super::protocol_seed::embedded_source_file(file)
        .map_err(|error| verum_vbc::codegen::CodegenError::internal(error.to_string()))
}

/// Use only the exact module in the source companion of the embedded archive.
/// VBC checks this file's owner and typed header before accepting a default.
fn embedded_protocol_companion(
    owner: &str,
    file_id: verum_ast::FileId,
) -> verum_vbc::codegen::CodegenResult<Option<verum_ast::Module>> {
    let Some(file) =
        crate::stdlib_index::get_module_index().and_then(|index| index.module_to_file(owner))
    else {
        return Ok(None);
    };
    let Some(source) = protocol_companion_source(file)? else {
        return Ok(None);
    };
    verum_fast_parser::FastParser::new()
        .parse_module_str(source, file_id)
        .map(Some)
        .map_err(|error| {
            verum_vbc::codegen::CodegenError::internal(format!(
                "cannot parse archived protocol companion {file}: {error:?}"
            ))
        })
}

/// Recover blanket bodies for imported protocol declarations. The sidecar
/// selects the declaring file, the archive supplies typed nominal identities,
/// and the matching SDK source supplies executable methods. Source-only
/// compilations and units without participating declarations need no seed.
pub(crate) fn seed_stdlib_blanket_impls(codegen: &mut VbcCodegen) -> verum_vbc::codegen::CodegenResult<()> {
    // UNCONDITIONAL entry line.  Instrument silence has at least five
    // causes — never called, wrong site of several, behind an early
    // exit, not rebuilt, or skipped by a cache — and only a line
    // printed before any narrowing collapses them to one.  This
    // function was first installed in `phases/vbc_codegen.rs`, a file
    // of the same name whose `VbcCodegenPhase` has no caller at all.
    let trace = std::env::var("VERUM_TRACE_BLANKETS").is_ok();
    if trace {
        eprintln!("[blankets] seed: entered");
    }
    // A standalone source-only compilation has no archived identities.
    if !crate::embedded_stdlib_vbc::has_runtime_archive() {
        return Ok(());
    }
    codegen.set_archive_protocol_loader(embedded_protocol_companion);
    let Some(meta) = crate::embedded_stdlib_metadata::get_runtime_metadata_index() else {
        if trace {
            eprintln!("[blankets] seed: NO embedded metadata");
        }
        return Ok(());
    };
    if trace {
        eprintln!(
            "[blankets] seed: metadata carries {} entr(ies)",
            meta.blanket_impls().len()
        );
    }

    // One parse per DECLARING FILE, not per blanket: several live in one
    // file and reparsing it once per entry costs the same result N times.
    // A parser-local FileId cannot establish identity. Parse at the source
    // coordinates of a selected declaration so the VBC importer can compare
    // the complete body-free header (including spans) before accepting bodies.
    let mut files = verum_common::OrderedMap::new();
    for (base, derived, file) in meta.blanket_impls().iter() {
        let owner = crate::stdlib_index::file_path_to_module_path(file.as_str());
        for name in [base, derived] {
            let Some(id) = codegen.selected_protocol_source_file(&format!("{owner}.{name}")) else {
                continue;
            };
            if files.insert(file.clone(), id).is_some_and(|prior| prior != id) {
                return Err(verum_vbc::codegen::CodegenError::internal(format!(
                    "inconsistent archived protocol source files for {file}"
                )));
            }
        }
    }

    if files.is_empty() {
        return Ok(());
    }
    let before = codegen.blanket_impls().len();
    let mut parsed = 0usize;
    let parser = verum_fast_parser::FastParser::new();
    for (file, selected) in files.iter() {
        let src = protocol_companion_source(file.as_str())?.ok_or_else(|| {
            if crate::embedded_stdlib::get_embedded_stdlib().is_none() {
                verum_vbc::codegen::CodegenError::internal(
                    "missing source companion for selected blankets",
                )
            } else {
                verum_vbc::codegen::CodegenError::internal(format!("missing blanket source {file}"))
            }
        })?;
        let module = parser.parse_module_str(src, *selected)
            .map_err(|error| verum_vbc::codegen::CodegenError::internal(format!(
                "cannot parse blanket source {file}: {error:?}"
            )))?;
        let owner = crate::stdlib_index::file_path_to_module_path(file.as_str());
        if VbcCodegen::resolve_full_module_path(&module, &owner).as_deref() != Some(owner.as_str()) {
            return Err(verum_vbc::codegen::CodegenError::internal(format!(
                "blanket source {file} does not declare {owner}"
            )));
        }
        parsed += 1;
        codegen.collect_seeded_blanket_impls(&module)?;
    }

    if trace {
        eprintln!(
            "[blankets] seed: {} file(s) reparsed, blanket_impls {} -> {}",
            parsed,
            before,
            codegen.blanket_impls().len()
        );
    }
    Ok(())
}

#[cfg(test)]
#[path = "../../tests/unit/checked_codegen_sources.rs"]
mod checked_codegen_sources;
