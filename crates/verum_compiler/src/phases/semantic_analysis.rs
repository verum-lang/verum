//! Phase 4: Semantic Analysis
//!
//! Bidirectional type checking with refinement types.
//!
//! This phase supports two modes:
//! 1. **StdlibBootstrap**: Compiling stdlib itself (uses minimal context with builtins only)
//! 2. **NormalBuild**: Compiling user code (loads stdlib types from embedded stdlib.vbca)
//!
//! Phase 4: Semantic analysis. Name resolution with profile awareness,
//! bidirectional type checking, refinement subsumption (syntactic + SMT),
//! reference validation (&mut exclusive, & shared), context resolution.
//! Supports both normal compilation (pre-loaded stdlib) and bootstrap mode.

use anyhow::Result;
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::time::Instant;
use verum_common::{List, Map, OrderedMap, Set, Text};
use verum_diagnostics::{Diagnostic, DiagnosticBuilder, Severity};
use verum_types::TypeChecker;
use verum_types::core_metadata::CoreMetadata;

#[cfg(feature = "smt-verification")]
use super::VerifiedContractRegistry;
use super::{CompilationPhase, PhaseData, PhaseInput, PhaseMetrics, PhaseOutput};

pub struct SemanticAnalysisPhase {
    /// Verified contracts from Phase 3a (if available)
    #[cfg(feature = "smt-verification")]
    verified_contracts: Option<VerifiedContractRegistry>,
    source_owners: Map<verum_ast::FileId, (Text, Text)>,
    source_threads: NonZeroUsize,
    target: verum_ast::cfg::TargetConfig,
    module_registry: Option<crate::owned_source_semantics::SourceRegistry>,
    /// Stdlib metadata index for type checking (None = StdlibBootstrap mode)
    stdlib_metadata: Option<Arc<verum_types::core_metadata_index::CoreMetadataIndex>>,
    /// Number of user modules (from the end of the modules list).
    /// Retained for API compatibility; every supplied source body is checked.
    /// None means all modules are treated as user code.
    user_module_count: Option<usize>,
    /// Whether cubical normalization is enabled on the unifier
    /// (sourced from `[types] cubical` in `verum.toml`). Default on.
    cubical_enabled: bool,
    dependent_enabled: bool,
    higher_kinded_enabled: bool,
    universe_poly_enabled: bool,
    coinductive_enabled: bool,
    quotient_enabled: bool,
    instance_search_enabled: bool,
    coherence_check_depth: u32,
    /// `[protocols].resolution_strategy` — most_specific (default) /
    /// first_declared / error. Routed to ProtocolChecker.
    protocol_resolution_strategy: verum_common::Text,
    /// `[protocols].blanket_impls` — when false, ProtocolChecker
    /// excludes type-variable for_types (blanket impls) from
    /// candidate sets.
    protocol_blanket_impls: bool,
    /// `[protocols].coherence` — strict (default) | lenient |
    /// unchecked. Routed to ProtocolChecker.coherence_mode at
    /// the start of `execute()`.
    protocol_coherence_mode: verum_common::Text,
    /// `[protocols].higher_kinded_protocols` — when false (the
    /// manifest default), a protocol declaring an HKT generic
    /// parameter (e.g. `protocol Functor<F<_>>`) is rejected at
    /// registration time. Routed to TypeChecker.higher_kinded_
    /// protocols_enabled at the start of `execute()`.
    protocol_higher_kinded_protocols: bool,
    /// `[protocols].generic_associated_types` — when false (the
    /// manifest default), a protocol declaring a generic
    /// associated type (`type Item<T>`) is rejected at
    /// registration time. Routed to TypeChecker.generic_
    /// associated_types_enabled at the start of `execute()`.
    protocol_generic_associated_types: bool,
    /// Optional directory for persistent per-module `.vadm` source-admission cache (T5639).
    admission_cache_dir: Option<std::path::PathBuf>,
}

#[derive(Default)]
struct SourceCheckOutcome {
    checked: verum_common::Maybe<verum_ast::FileId>,
    diagnostics: List<Diagnostic>,
    metrics: verum_types::TypeCheckMetrics,
}

/// Parallel workers write into source-order slots after scheduling by cost.
/// An untouched slot has no diagnostics and no evidence of a completed check.
fn require_complete_roster(
    selected: &[(Text, Text, verum_ast::Module)],
    outcomes: &[SourceCheckOutcome],
) -> Result<()> {
    anyhow::ensure!(
        selected.len() == outcomes.len(),
        "expected {} source checks, got {} outcomes", selected.len(), outcomes.len()
    );
    for ((owner, path, module), outcome) in selected.iter().zip(outcomes) {
        anyhow::ensure!(
            outcome.checked == Some(module.file_id),
            "missing or misplaced source check for {owner} ({path})"
        );
    }
    Ok(())
}

#[cfg(test)]
#[path = "../../tests/unit/source_check_outcomes.rs"]
mod source_check_outcomes;

fn diagnostic_details(errors: &[Diagnostic]) -> Text {
    errors.iter().map(|diagnostic| {
        let mut line = Text::new();
        if let Some(span) = diagnostic.primary_span() {
            line.push_str(&format!("{span}: "));
        }
        if let Some(code) = diagnostic.code() {
            line.push_str(code);
            line.push(' ');
        }
        line.push_str(diagnostic.message());
        for related in diagnostic.secondary_labels() {
            line.push_str(&format!("\n  {}: {}", related.span, related.message));
        }
        for note in diagnostic.notes() {
            line.push_str("\n  note: ");
            line.push_str(&note.message);
        }
        line
    }).collect::<List<_>>().join("\n").into()
}

/// Report only relationships witnessed by labels in this exact source roster.
/// Equal error codes or field names alone cannot identify a common declaration.
fn shared_diagnostic_locations(
    sources: &[(Text, Text, verum_ast::Module)],
    outcomes: &[SourceCheckOutcome],
) -> Text {
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    enum Role { Primary, Related }

    let files: Set<_> = sources.iter().map(|(_, path, _)| path.as_str()).collect();
    let mut sites = OrderedMap::new();
    for ((owner, _, _), outcome) in sources.iter().zip(outcomes) {
        for diagnostic in &outcome.diagnostics {
            let mut visited = Set::new();
            let primary = diagnostic.primary_labels().iter().map(|label| (Role::Primary, label));
            let related = diagnostic.secondary_labels().iter().map(|label| (Role::Related, label));
            for (role, label) in primary.chain(related) {
                let span = &label.span;
                if !files.contains(&span.file.as_str()) {
                    continue;
                }
                let site = (
                    role, span.file.as_str(), span.line, span.column,
                    span.end_line.unwrap_or(span.line), span.end_column,
                    diagnostic.code(), match role {
                        Role::Primary => diagnostic.message(), Role::Related => "",
                    }, label.message.as_str(),
                );
                if visited.insert(site) {
                    let owners = sites.entry(site).or_insert_with(Map::new);
                    *owners.entry(owner.as_str()).or_insert(0usize) += 1;
                }
            }
        }
    }
    let mut shared: List<_> = sites.into_iter()
        .map(|(site, owners)| (site, owners.len(), owners.values().sum::<usize>()))
        .filter(|(site, owners, count)| match site.0 {
            Role::Primary => *count > 1, Role::Related => *owners > 1,
        })
        .collect();
    shared.sort_by_key(|(site, owners, count)| {
        (site.0, std::cmp::Reverse(*owners), std::cmp::Reverse(*count), *site)
    });
    let mut rendered = Text::new();
    let mut previous = None;
    for ((role, path, line, column, _, _, code, message, label), owners, count) in shared {
        if previous != Some(role) {
            rendered.push_str(match role {
                Role::Primary => "Repeated primary source diagnostics:\n",
                Role::Related => "Related source locations shared by modules:\n",
            });
            previous = Some(role);
        }
        rendered.push_str(&format!("  {path}:{line}:{column}: "));
        if let Some(code) = code {
            rendered.push_str(code);
            rendered.push(' ');
        }
        rendered.push_str(message);
        if !message.is_empty() && !label.is_empty() { rendered.push_str(" — "); }
        rendered.push_str(label);
        let unit = if owners == 1 { "module" } else { "modules" };
        rendered.push_str(&format!(" ({count} diagnostics in {owners} {unit})\n"));
    }
    rendered
}

#[cfg(test)]
#[path = "../../tests/unit/repeated_diagnostic_locations.rs"]
mod repeated_diagnostic_locations;

impl SemanticAnalysisPhase {
    /// Bound independent source checks. The default is serial for callers
    /// that already schedule multiple compilation requests themselves.
    pub fn with_source_threads(mut self, threads: NonZeroUsize) -> Self {
        self.source_threads = threads;
        self
    }

    pub(crate) fn with_source_owners(mut self, owners: Map<verum_ast::FileId, (Text, Text)>) -> Self {
        self.source_owners = owners;
        self
    }

    pub fn with_module_registry(mut self, registry: verum_common::Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>) -> Self {
        self.module_registry = Some(registry);
        self
    }

    pub(crate) fn with_target(mut self, target: verum_ast::cfg::TargetConfig) -> Self {
        self.target = target;
        self
    }

    /// Enable persistent per-module `.vadm` source-admission caching in `dir` (T5639).
    pub fn with_admission_cache_dir(mut self, dir: std::path::PathBuf) -> Self {
        self.admission_cache_dir = Some(dir);
        self
    }

    fn effective_admission_cache_dir(&self) -> Option<std::path::PathBuf> {
        #[cfg(feature = "smt-verification")]
        let has_verified_contracts = self.verified_contracts.is_some();
        #[cfg(not(feature = "smt-verification"))]
        let has_verified_contracts = false;
        if std::env::var_os("VERUM_NO_ADMISSION_CACHE").is_some()
            || has_verified_contracts
        {
            return None;
        }
        self.admission_cache_dir
            .clone()
            .or_else(|| std::env::var_os("VERUM_ADMISSION_CACHE_DIR").map(std::path::PathBuf::from))
    }

    fn admission_phase_flags(&self) -> super::admission_cache::AdmissionPhaseFlags {
        super::admission_cache::AdmissionPhaseFlags {
            target_triple_or_cfg: format!("{:?}", self.target),
            has_stdlib_metadata: self.stdlib_metadata.is_some(),
            cubical_enabled: self.cubical_enabled,
            dependent_enabled: self.dependent_enabled,
            higher_kinded_enabled: self.higher_kinded_enabled,
            universe_poly_enabled: self.universe_poly_enabled,
            coinductive_enabled: self.coinductive_enabled,
            quotient_enabled: self.quotient_enabled,
            instance_search_enabled: self.instance_search_enabled,
            coherence_check_depth: self.coherence_check_depth,
            protocol_resolution_strategy: self.protocol_resolution_strategy.to_string(),
            protocol_blanket_impls: self.protocol_blanket_impls,
            protocol_coherence_mode: self.protocol_coherence_mode.to_string(),
            protocol_higher_kinded_protocols: self.protocol_higher_kinded_protocols,
            protocol_generic_associated_types: self.protocol_generic_associated_types,
        }
    }

    pub(crate) fn with_language_features(mut self, features: &crate::language_features::LanguageFeatures) -> Self {
        self.cubical_enabled = features.types.cubical;
        self.dependent_enabled = features.types.dependent;
        self.higher_kinded_enabled = features.types.higher_kinded;
        self.universe_poly_enabled = features.types.universe_polymorphism;
        self.coinductive_enabled = features.types.coinductive;
        self.quotient_enabled = features.types.quotient;
        self.instance_search_enabled = features.types.instance_search;
        self.coherence_check_depth = features.types.coherence_check_depth;
        self.protocol_resolution_strategy = features.protocols.resolution_strategy.clone();
        self.protocol_blanket_impls = features.protocols.blanket_impls;
        self.protocol_coherence_mode = features.protocols.coherence.clone();
        self.protocol_higher_kinded_protocols = features.protocols.higher_kinded_protocols;
        self.protocol_generic_associated_types = features.protocols.generic_associated_types;
        self
    }

    pub(crate) fn select_owned_sources(
        &self,
        modules: &[verum_ast::Module],
    ) -> anyhow::Result<List<(Text, Text, verum_ast::Module)>> {
        let owned: List<_> = modules.iter().map(|module| {
            let (owner, path) = self.source_owners.get(&module.file_id).cloned()
                .unwrap_or_else(|| (crate::owned_source_semantics::declared_owner(module, "cog"), format!("source file {:?}", module.file_id).into()));
            (owner, path, module)
        }).collect();
        let sources: List<_> = owned.iter().map(|(owner, path, module)| (owner.as_str(), path.as_str(), *module)).collect();
        crate::owned_source_semantics::select_source_roster(&sources, &self.target)
    }

    /// Admit original staged source before any value materialization. The
    /// temporary graph preserves the caller's aliases and external modules;
    /// it is shared across all checkers and never published as lowered metadata.
    pub(crate) fn admit_selected_sources(
        &self,
        selected: &mut [(Text, Text, verum_ast::Module)],
        session: &crate::Session,
    ) -> anyhow::Result<()> {
        let graph = Self::source_admission_registry(selected, session)?;
        self.admit_registered_sources(selected, session, &graph)
    }

    pub(crate) fn source_admission_registry(
        selected: &[(Text, Text, verum_ast::Module)],
        session: &crate::Session,
    ) -> anyhow::Result<crate::owned_source_semantics::SourceRegistry> {
        let graph = verum_common::Shared::new(parking_lot::RwLock::new(session.module_registry().read().clone()));
        crate::owned_source_semantics::register_sources_with_text(&graph,
            selected.iter().map(|(owner, path, module)| (owner.as_str(), path.as_str(), module)),
            |id| session.get_source(id).map(|file| file.source.clone()))?;
        Ok(graph)
    }

    pub(crate) fn admit_registered_sources(
        &self,
        selected: &mut [(Text, Text, verum_ast::Module)],
        session: &crate::Session,
        graph: &crate::owned_source_semantics::SourceRegistry,
    ) -> anyhow::Result<()> {
        let outcomes = self.check_source_roster(
            selected, graph, session.options().num_threads,
            |error| error.to_diagnostic_with_span(Some(|span| session.convert_span(span))),
        )?;
        // A failed owner cannot poison a sibling's inference state, and no
        // source may proceed to lowering until the complete roster is admitted.
        if outcomes.iter().all(|outcome| outcome.diagnostics.is_empty()) {
            return Ok(());
        }
        let shared = shared_diagnostic_locations(selected, &outcomes);
        let mut failures: List<Text> = List::new();
        for ((owner, path, _), outcome) in selected.iter().zip(outcomes) {
            if !outcome.diagnostics.is_empty() {
                failures.push(format!("{owner} ({path}): {}", diagnostic_details(&outcome.diagnostics)).into());
                session.emit_diagnostics(outcome.diagnostics);
            }
        }
        anyhow::bail!("semantic checking failed in {} module(s):\n{shared}{}", failures.len(), failures.join("\n"));
    }

    /// Build ONE immutable `PreludeSeed` snapshot before parallel source admission
    /// by elaborating `mount core.prelude.*;` under a neutral public-only owner
    /// (`"__prelude_seed"`) while recording the exact set of prelude-declaring
    /// modules via `observe_snapshot()` (M2C-4 / T5591).
    fn build_prelude_seed(
        &self,
        graph: &crate::owned_source_semantics::SourceRegistry,
        frozen_graph: &verum_modules::ModuleRegistry,
    ) -> Option<std::sync::Arc<verum_types::PreludeSeed>> {
        if self.stdlib_metadata.is_some()
            || std::env::var_os("VERUM_NO_IMPLICIT_PRELUDE").is_some()
        {
            return None;
        }
        // Observe and resolve module IDs in the same generation, without holding
        // the session lock across prelude preparation.
        let snapshot = graph.read().clone();
        snapshot.get_by_path(verum_ast::prelude::IMPLICIT_PRELUDE)?;
        let (observed_registry, observations) = snapshot.observe_snapshot();
        let observed_handle =
            verum_common::Shared::new(parking_lot::RwLock::new(observed_registry));
        let mut seed_checker = Box::new(self.configured_checker());
        let neutral_owner = "__prelude_seed";
        seed_checker.set_current_module_path(neutral_owner);
        seed_checker.set_module_registry(observed_handle);
        let mut synthetic = verum_ast::Module::empty(verum_ast::FileId::dummy());
        verum_ast::prelude::inject_implicit_prelude_mount(&mut synthetic);
        let errors = seed_checker.prepare_module_imports(&synthetic, neutral_owner);
        if !errors.is_empty() {
            return None;
        }
        let deps = observations.finish();
        let prelude_owners = deps.observed_module_paths(&snapshot);
        let seed = seed_checker.capture_prelude_seed(frozen_graph, prelude_owners)?;
        tracing::info!(
            prelude_owners = seed.prelude_owner_count(),
            "captured M2C-4 PreludeSeed for parallel source admission"
        );
        Some(seed)
    }

    #[inline(never)]
    fn checker_for_source(
        &self,
        owner: &str,
        module: &verum_ast::Module,
        prelude_seed: Option<&std::sync::Arc<verum_types::PreludeSeed>>,
    ) -> Box<TypeChecker> {
        if let Some(seed) = prelude_seed
            && !seed.is_prelude_owner(owner)
            && verum_ast::prelude::implicit_prelude_path(module)
                == Some(verum_ast::prelude::IMPLICIT_PRELUDE)
        {
            #[allow(unused_mut)]
            let mut forked = TypeChecker::fork_from_prelude_seed(seed);
            #[cfg(feature = "smt-verification")]
            forked.set_smt_backend(Box::new(
                verum_smt::refinement_backend::LazyRefinementZ3Backend::new(),
            ));
            return forked;
        }
        let mut cold = Box::new(self.configured_checker());
        cold.set_prelude_seed(prelude_seed.cloned());
        cold
    }

    /// Both production entry points share this runner. The graph is complete
    /// before workers start; each checker and solver stays on its own ordinary
    /// worker stack. Indexed slots preserve source order on success and refusal.
    fn check_source_roster(
        &self,
        selected: &mut [(Text, Text, verum_ast::Module)],
        graph: &crate::owned_source_semantics::SourceRegistry,
        threads: usize,
        render: impl Fn(&verum_types::TypeError) -> Diagnostic + Sync,
    ) -> anyhow::Result<List<SourceCheckOutcome>> {
        let dispatch = tracing::dispatcher::get_default(Clone::clone);
        // Freeze one shared immutable snapshot before spawning workers so every
        // worker skips read-recorder mutex contention and keeps DeclaringTypeCache
        // active throughout source type registration (T5591).
        let mut frozen_graph = graph.read().clone();
        frozen_graph.freeze();

        let cache_dir = self.effective_admission_cache_dir();
        let mut outcomes: List<_> = selected.iter().map(|_| SourceCheckOutcome::default()).collect();
        let mut misses: Vec<(usize, Option<blake3::Hash>)> = Vec::with_capacity(selected.len());
        let mut cache_hits = 0usize;

        if let Some(dir) = cache_dir.as_deref() {
            let graph_digest =
                super::admission_cache::compute_graph_interface_digest(&frozen_graph);
            let phase_flags = self.admission_phase_flags();
            for (idx, (owner, _path, module)) in selected.iter_mut().enumerate() {
                let key = super::admission_cache::compute_admission_key(
                    owner.as_str(),
                    module,
                    &graph_digest,
                    &phase_flags,
                );
                if let Some(k) = key.as_ref()
                    && let Some((cached_mod, cached_metrics)) =
                        super::admission_cache::load_admitted_module(dir, k)
                    && cached_mod.file_id == module.file_id
                {
                    let file_id = module.file_id;
                    *module = cached_mod;
                    outcomes[idx] = SourceCheckOutcome {
                        checked: Some(file_id),
                        diagnostics: List::new(),
                        metrics: cached_metrics,
                    };
                    cache_hits += 1;
                } else {
                    misses.push((idx, key));
                }
            }
            tracing::info!(
                hits = cache_hits,
                misses = misses.len(),
                sources = selected.len(),
                "source admission .vadm cache probe"
            );
        } else {
            for idx in 0..selected.len() {
                misses.push((idx, None));
            }
        }

        if !misses.is_empty() {
            // Capture ONE immutable PreludeSeed when bootstrapping multiple
            // uncached modules (M2C-4 / T5591), avoiding 2,500+ cold
            // `core.prelude.*` elaborations.
            let prelude_seed = if misses.len() > 1 {
                self.build_prelude_seed(graph, &frozen_graph)
            } else {
                None
            };
            let check_without_commit = |owner: &Text, path: &Text, module: &verum_ast::Module| {
                tracing::dispatcher::with_default(&dispatch, || {
                    let _scope = tracing::debug_span!("source_admission",
                        module = owner.as_str(), source = path.as_str(),
                        worker = std::thread::current().name().unwrap_or("caller"),
                    ).entered();
                    let started = tracing::enabled!(tracing::Level::DEBUG).then(std::time::Instant::now);
                    tracing::debug!("checking source declarations");
                    let mut checker = self.checker_for_source(owner.as_str(), module, prelude_seed.as_ref());
                    // Each worker wraps an O(1) COW snapshot of the frozen graph in
                    // its own uncontended RwLock so parallel workers never bounce a
                    // shared lock cache line during read-heavy type checking.
                    let worker_graph = verum_common::Shared::new(parking_lot::RwLock::new(
                        frozen_graph.clone(),
                    ));
                    let diagnostics = crate::owned_source_semantics::check_source_types(
                        &mut checker, owner, module, &worker_graph, &render,
                    ).err().unwrap_or_default();
                    let commit_state = if !diagnostics.is_empty() {
                        tracing::warn!(module = owner.as_str(), source = path.as_str(), errors = diagnostics.len(), diagnostics = %diagnostic_details(&diagnostics),
                            "source admission failed; checking remaining independent modules");
                        None
                    } else {
                        // Extract minimal commit state and drop the heavy TypeChecker
                        // before stamping AST mutations so long-lived AST allocations
                        // do not pin worker thread allocator magazines (M2C-4 / T5591).
                        Some(checker.take_commit_state())
                    };
                    if let Some(started) = started {
                        tracing::debug!(
                            elapsed_us = started.elapsed().as_micros(),
                            errors = diagnostics.len(),
                            "completed source admission"
                        );
                    }
                    let outcome = SourceCheckOutcome {
                        checked: Some(module.file_id),
                        diagnostics,
                        metrics: checker.metrics,
                    };
                    (outcome, commit_state)
                })
            };
            let workers = threads.max(1).min(misses.len());
            tracing::info!(workers, sources = misses.len(), cached = cache_hits, "admitting source roster");
            if workers > 1 {
                use rayon::prelude::*;
                let pool = rayon::ThreadPoolBuilder::new().num_threads(workers)
                    .thread_name(|index| format!("verum-source-{index}"))
                    .build()?;
                // Move uncached modules into LPT-sorted work items; workers drop their
                // TypeChecker and stream compact commit states to the main thread
                // over a bounded channel so all persistent AST mutations allocate
                // in the main thread's magazine (M2C-4 / T5591).
                let mut work: Vec<(usize, Text, Text, verum_ast::Module, Option<blake3::Hash>)> = misses
                    .into_iter()
                    .map(|(idx, key)| {
                        let (owner, path, module) = &mut selected[idx];
                        let placeholder = verum_ast::Module::empty(module.file_id);
                        let owned = std::mem::replace(module, placeholder);
                        (idx, owner.clone(), path.clone(), owned, key)
                    })
                    .collect();
                work.sort_unstable_by_key(|(_, _, _, module, _)| std::cmp::Reverse(module.span.len()));
                let (tx, rx) = std::sync::mpsc::sync_channel::<(
                    usize,
                    verum_ast::Module,
                    Option<verum_types::ResolvedCommitState>,
                    SourceCheckOutcome,
                    Option<blake3::Hash>,
                )>(32);
                std::thread::scope(|scope| {
                    scope.spawn(|| {
                        pool.install(|| {
                            work.into_iter().par_bridge().for_each_with(
                                tx,
                                |sender, (idx, owner, path, module, key)| {
                                    let (outcome, commit_state) =
                                        check_without_commit(&owner, &path, &module);
                                    let _ = sender.send((idx, module, commit_state, outcome, key));
                                },
                            );
                        });
                    });
                    for (idx, mut module, commit_state, outcome, key) in rx {
                        if let Some(commit_state) = commit_state {
                            commit_state.commit(&mut module);
                            drop(commit_state);
                            if let (Some(dir), Some(k)) = (cache_dir.as_deref(), key.as_ref()) {
                                super::admission_cache::save_admitted_module(
                                    dir,
                                    k,
                                    &module,
                                    &outcome.metrics,
                                );
                            }
                        }
                        selected[idx].2 = module;
                        outcomes[idx] = outcome;
                    }
                });
                drop(pool);
            } else {
                for (idx, key) in misses {
                    let (owner, path, module) = &mut selected[idx];
                    let (outcome, commit_state) = check_without_commit(owner, path, module);
                    if let Some(commit_state) = commit_state {
                        commit_state.commit(module);
                        if let (Some(dir), Some(k)) = (cache_dir.as_deref(), key.as_ref()) {
                            super::admission_cache::save_admitted_module(
                                dir,
                                k,
                                module,
                                &outcome.metrics,
                            );
                        }
                    }
                    outcomes[idx] = outcome;
                }
            }
        }
        require_complete_roster(selected, &outcomes)?;
        Ok(outcomes)
    }

    pub(crate) fn configured_checker(&self) -> TypeChecker {
        // Mode selection:
        // - StdlibBootstrap (stdlib_metadata = None): Uses minimal context + builtins only
        // - NormalBuild (stdlib_metadata = Some): Loads stdlib types from pre-compiled metadata
        let mut phase_checker = match &self.stdlib_metadata {
            Some(stdlib) => {
                tracing::info!(
                    "Semantic analysis with stdlib metadata index: {} types, {} protocols, {} functions (loaded_shards={})",
                    stdlib.type_count(),
                    stdlib.protocol_count(),
                    stdlib.function_count(),
                    stdlib.loaded_shard_count()
                );
                TypeChecker::new_with_core_index(std::sync::Arc::clone(stdlib))
            }
            None => {
                // Compiling stdlib itself - use minimal context, types are registered
                // dynamically as stdlib .vr files are parsed.
                tracing::info!("Semantic analysis for stdlib compilation (minimal context)");
                TypeChecker::with_minimal_context()
            }
        };

        // Register built-in types and functions (Int, Bool, print, assert, etc.)
        // NOTE: In NormalBuild mode, these may already be loaded from stdlib metadata,
        // but register_builtins() is idempotent and ensures core intrinsics are available.
        phase_checker.register_builtins();

        // Post-cycle-break (2026-04-24): install lazy SMT backend here — defers
        // solver construction until a refinement VC actually reaches SMT (T5584).
        #[cfg(feature = "smt-verification")]
        phase_checker.set_smt_backend(Box::new(
            verum_smt::refinement_backend::LazyRefinementZ3Backend::new(),
        ));

        // Apply ALL session-level feature gates to the type checker.
        phase_checker.set_cubical_enabled(self.cubical_enabled);
        phase_checker.set_dependent_enabled(self.dependent_enabled);
        phase_checker.set_higher_kinded_enabled(self.higher_kinded_enabled);
        phase_checker.set_universe_poly_enabled(self.universe_poly_enabled);
        phase_checker.set_coinductive_enabled(self.coinductive_enabled);
        phase_checker.set_quotient_enabled(self.quotient_enabled);
        phase_checker.set_instance_search_enabled(self.instance_search_enabled);
        phase_checker.set_coherence_check_depth(self.coherence_check_depth);

        // Apply `[protocols].*` manifest gates to the embedded
        // ProtocolChecker. Pre-fix the resolver hardcoded
        // "most_specific" + blanket=true regardless of manifest;
        // these calls thread the user's `[protocols].resolution_
        // strategy` and `[protocols].blanket_impls` settings into
        // the production `find_impl` path so they actually drive
        // resolution behaviour.
        phase_checker.set_protocol_resolution_strategy(self.protocol_resolution_strategy.clone());
        phase_checker.set_protocol_blanket_impls(self.protocol_blanket_impls);
        phase_checker.set_protocol_coherence_mode(
            verum_types::protocol::CoherenceMode::from_manifest_str(
                self.protocol_coherence_mode.as_str(),
            ),
        );
        phase_checker.set_higher_kinded_protocols_enabled(self.protocol_higher_kinded_protocols);
        phase_checker.set_generic_associated_types_enabled(self.protocol_generic_associated_types);

        phase_checker.set_cfg_target(self.target.clone());
        phase_checker
    }

    /// Create a new semantic analysis phase in StdlibBootstrap mode.
    ///
    /// Uses minimal context with builtins only (no external stdlib).
    pub fn new() -> Self {
        Self {
            #[cfg(feature = "smt-verification")]
            verified_contracts: None,
            source_owners: Map::new(),
            source_threads: NonZeroUsize::MIN,
            module_registry: None,
            target: verum_ast::cfg::TargetConfig::host(),
            stdlib_metadata: None,
            user_module_count: None,
            cubical_enabled: true,
            dependent_enabled: true,
            higher_kinded_enabled: true,
            universe_poly_enabled: false,
            coinductive_enabled: true,
            quotient_enabled: true,
            instance_search_enabled: true,
            coherence_check_depth: 16,
            protocol_resolution_strategy: verum_common::Text::from("most_specific"),
            protocol_blanket_impls: true,
            protocol_coherence_mode: verum_common::Text::from("strict"),
            protocol_higher_kinded_protocols: false,
            protocol_generic_associated_types: false,
            admission_cache_dir: None,
        }
    }

    /// Create a new semantic analysis phase in NormalBuild mode.
    ///
    /// Uses pre-compiled stdlib types from the provided metadata.
    pub fn with_core(stdlib: Arc<CoreMetadata>) -> Self {
        Self::with_core_index(Arc::new(
            verum_types::core_metadata_index::CoreMetadataIndex::from_metadata(stdlib),
        ))
    }

    pub fn with_core_index(
        stdlib: Arc<verum_types::core_metadata_index::CoreMetadataIndex>,
    ) -> Self {
        Self {
            #[cfg(feature = "smt-verification")]
            verified_contracts: None,
            source_owners: Map::new(),
            source_threads: NonZeroUsize::MIN,
            module_registry: None,
            target: verum_ast::cfg::TargetConfig::host(),
            stdlib_metadata: Some(stdlib),
            user_module_count: None,
            cubical_enabled: true,
            dependent_enabled: true,
            higher_kinded_enabled: true,
            universe_poly_enabled: false,
            coinductive_enabled: true,
            quotient_enabled: true,
            instance_search_enabled: true,
            coherence_check_depth: 16,
            protocol_resolution_strategy: verum_common::Text::from("most_specific"),
            protocol_blanket_impls: true,
            protocol_coherence_mode: verum_common::Text::from("strict"),
            protocol_higher_kinded_protocols: false,
            protocol_generic_associated_types: false,
            admission_cache_dir: None,
        }
    }

    /// Apply `[protocols].resolution_strategy` from manifest.
    /// Threaded through to `ProtocolChecker.resolution_strategy` at
    /// `phase_checker.set_protocol_resolution_strategy(...)`. Closes
    /// the inert-defense pattern around the field.
    pub fn with_protocol_resolution_strategy(
        mut self,
        strategy: impl Into<verum_common::Text>,
    ) -> Self {
        self.protocol_resolution_strategy = strategy.into();
        self
    }

    /// Apply `[protocols].blanket_impls` from manifest.
    pub fn with_protocol_blanket_impls(mut self, allowed: bool) -> Self {
        self.protocol_blanket_impls = allowed;
        self
    }

    /// Apply `[protocols].coherence` from manifest. Threaded through
    /// to `ProtocolChecker.coherence_mode` at
    /// `phase_checker.set_protocol_coherence_mode(...)`. Closes the
    /// inert-defense pattern around the field.
    pub fn with_protocol_coherence_mode(mut self, mode: impl Into<verum_common::Text>) -> Self {
        self.protocol_coherence_mode = mode.into();
        self
    }

    /// Apply `[protocols].higher_kinded_protocols` from manifest.
    /// Threaded through to `TypeChecker.higher_kinded_protocols_
    /// enabled` at `phase_checker.set_higher_kinded_protocols_
    /// enabled(...)`. Closes the inert-defense pattern at
    /// session.rs:590.
    pub fn with_protocol_higher_kinded_protocols(mut self, enabled: bool) -> Self {
        self.protocol_higher_kinded_protocols = enabled;
        self
    }

    /// Apply `[protocols].generic_associated_types` from manifest.
    /// Threaded through to `TypeChecker.generic_associated_types_
    /// enabled` at `phase_checker.set_generic_associated_types_
    /// enabled(...)`. Closes the inert-defense pattern at
    /// session.rs (#265).
    pub fn with_protocol_generic_associated_types(mut self, enabled: bool) -> Self {
        self.protocol_generic_associated_types = enabled;
        self
    }

    /// Enable or disable cubical-type normalization in the underlying
    /// type checker. Called by the pipeline from `Session::language_features`.
    pub fn with_cubical_enabled(mut self, enabled: bool) -> Self {
        self.cubical_enabled = enabled;
        self
    }

    pub fn with_dependent_enabled(mut self, enabled: bool) -> Self {
        self.dependent_enabled = enabled;
        self
    }

    /// Enable or disable higher-kinded types (`F: Type -> Type` in
    /// generic params). Closes the inert-defense pattern around
    /// `[types].higher_kinded` at the run_common_pipeline boundary —
    /// pre-fix the field landed on the manifest but flowed only via
    /// the full CompilationPipeline path; this makes it reachable
    /// from the API entry-point too.
    pub fn with_higher_kinded_enabled(mut self, enabled: bool) -> Self {
        self.higher_kinded_enabled = enabled;
        self
    }

    /// Enable or disable universe polymorphism (`Type(u)`,
    /// `@universe_poly`). Closes the inert-defense pattern around
    /// `[types].universe_polymorphism`.
    pub fn with_universe_poly_enabled(mut self, enabled: bool) -> Self {
        self.universe_poly_enabled = enabled;
        self
    }

    /// Enable or disable coinductive types (`codata` declarations
    /// with copatterns). Closes the inert-defense pattern around
    /// `[types].coinductive`.
    pub fn with_coinductive_enabled(mut self, enabled: bool) -> Self {
        self.coinductive_enabled = enabled;
        self
    }

    /// Enable or disable quotient types (HIT-based types for
    /// modular equivalence). Closes the inert-defense pattern
    /// around `[types].quotient`.
    pub fn with_quotient_enabled(mut self, enabled: bool) -> Self {
        self.quotient_enabled = enabled;
        self
    }

    /// Enable or disable automatic protocol-implementation
    /// resolution. Closes the inert-defense pattern around
    /// `[types].instance_search`.
    pub fn with_instance_search_enabled(mut self, enabled: bool) -> Self {
        self.instance_search_enabled = enabled;
        self
    }

    /// Set the maximum coherence-check depth for instance
    /// resolution. Closes the inert-defense pattern around
    /// `[types].coherence_check_depth` at the API entry-point.
    pub fn with_coherence_check_depth(mut self, depth: u32) -> Self {
        self.coherence_check_depth = depth;
        self
    }

    /// Create a semantic analysis phase with verified contracts
    #[cfg(feature = "smt-verification")]
    pub fn with_contracts(mut self, registry: VerifiedContractRegistry) -> Self {
        self.verified_contracts = Some(registry);
        self
    }

    /// Set stdlib metadata (builder pattern)
    pub fn with_core_metadata(mut self, stdlib: Arc<CoreMetadata>) -> Self {
        self.stdlib_metadata = Some(Arc::new(
            verum_types::core_metadata_index::CoreMetadataIndex::from_metadata(stdlib),
        ));
        self
    }

    /// Set demand-loaded stdlib metadata index (builder pattern)
    pub fn with_core_metadata_index(
        mut self,
        stdlib: Arc<verum_types::core_metadata_index::CoreMetadataIndex>,
    ) -> Self {
        self.stdlib_metadata = Some(stdlib);
        self
    }

    /// Set the number of user modules (from the end of the modules list).
    /// All supplied source modules remain subject to semantic checking.
    pub fn with_user_module_count(mut self, count: usize) -> Self {
        self.user_module_count = Some(count);
        self
    }
}

impl Default for SemanticAnalysisPhase {
    fn default() -> Self {
        Self::new()
    }
}

impl CompilationPhase for SemanticAnalysisPhase {
    fn name(&self) -> &str {
        "Phase 4: Semantic Analysis"
    }

    fn description(&self) -> &str {
        "Bidirectional type checking in isolated source namespaces"
    }

    fn execute(&self, input: PhaseInput) -> Result<PhaseOutput, List<Diagnostic>> {
        let start = Instant::now();

        // Extract modules AND contracts (if available)
        let (modules, contracts_opt) = match &input.data {
            PhaseData::AstModulesWithContracts {
                modules,
                verification_results,
            } => (modules, Some(verification_results.clone())),
            PhaseData::AstModules(modules) => (modules, None),
            _ => {
                let diag = DiagnosticBuilder::new(Severity::Error)
                    .message("Invalid input for semantic analysis phase".to_string())
                    .build();
                return Err(List::from(vec![diag]));
            }
        };

        // Log if contracts are available
        #[cfg(feature = "smt-verification")]
        if let Some(ref contracts) = contracts_opt {
            tracing::info!(
                "Semantic analysis with {} verified contracts",
                contracts.verified_contracts.len()
            );
            tracing::debug!(
                "Contract breakdown: {} functions, {} types, {} protocols",
                contracts.stats.functions_with_contracts,
                contracts.stats.type_invariants_verified,
                contracts.stats.protocol_contracts_verified
            );
        } else {
            tracing::info!("Semantic analysis without contract verification");
        }
        #[cfg(not(feature = "smt-verification"))]
        {
            let _ = &contracts_opt;
            tracing::info!("Semantic analysis without contract verification");
        }

        // If contracts are available, enable contract-aware type checking
        // This allows the type checker to leverage verified preconditions/postconditions
        // to strengthen type inference and validate call sites
        #[cfg(feature = "smt-verification")]
        if let Some(ref contracts) = contracts_opt {
            // Store contract count for metrics
            // Note: Full contract integration with TypeChecker requires adding
            // a contract_context field to TypeChecker (see contract_integration.rs)
            // For now, we log availability and pass through contracts unchanged
            tracing::debug!(
                "Type checker initialized with {} verified contracts available",
                contracts.verified_contracts.len()
            );
        }

        let all_warnings = List::new();

        let semantic_error = |error: anyhow::Error| List::from_iter([
            DiagnosticBuilder::new(Severity::Error).message(format!("{error:#}")).build()
        ]);
        let mut selected = self.select_owned_sources(modules).map_err(semantic_error)?;
        let registry = self.module_registry.clone()
            .unwrap_or_else(|| verum_common::Shared::new(parking_lot::RwLock::new(verum_modules::ModuleRegistry::new())));
        crate::owned_source_semantics::register_sources(&registry,
            selected.iter().map(|(owner, path, ast)| (owner.as_str(), path.as_str(), ast)),
        ).map_err(semantic_error)?;
        let mut type_metrics = verum_types::TypeCheckMetrics::new();
        let outcomes = self.check_source_roster(
            &mut selected, &registry, self.source_threads.get(), verum_types::TypeError::to_diagnostic,
        ).map_err(semantic_error)?;
        let mut errors = List::new();
        for outcome in outcomes {
            errors.extend(outcome.diagnostics);
            type_metrics.synth_count += outcome.metrics.synth_count;
            type_metrics.check_count += outcome.metrics.check_count;
            type_metrics.unify_count += outcome.metrics.unify_count;
            type_metrics.refinement_checks += outcome.metrics.refinement_checks;
            type_metrics.protocol_checks += outcome.metrics.protocol_checks;
        }
        if !errors.is_empty() {
            return Err(errors);
        }

        let duration = start.elapsed();
        let mut metrics = PhaseMetrics::new(self.name()).with_duration(duration);
        metrics.add_custom_metric("source_worker_limit", self.source_threads.get().min(selected.len()).to_string());

        // Add type checker metrics
        metrics.add_custom_metric("synth_count", type_metrics.synth_count.to_string());
        metrics.add_custom_metric("check_count", type_metrics.check_count.to_string());
        metrics.add_custom_metric("unify_count", type_metrics.unify_count.to_string());
        metrics.add_custom_metric(
            "refinement_checks",
            type_metrics.refinement_checks.to_string(),
        );
        metrics.add_custom_metric("protocol_checks", type_metrics.protocol_checks.to_string());

        // Add contract metrics if available
        #[cfg(feature = "smt-verification")]
        if let Some(ref contracts) = contracts_opt {
            metrics.add_custom_metric(
                "verified_contracts",
                contracts.verified_contracts.len().to_string(),
            );
        }

        tracing::info!(
            "Semantic analysis complete: {} modules, {:.2}ms",
            modules.len(),
            duration.as_millis()
        );
        tracing::debug!("{}", type_metrics.report());

        let selected_modules = selected.into_iter().map(|(_, _, module)| module).collect();
        let data = match input.data {
            PhaseData::AstModulesWithContracts { verification_results, .. } =>
                PhaseData::AstModulesWithContracts { modules: selected_modules, verification_results },
            _ => PhaseData::AstModules(selected_modules),
        };
        Ok(PhaseOutput {
            data,
            warnings: all_warnings,
            metrics,
        })
    }

    fn can_parallelize(&self) -> bool {
        false // Type checking has dependencies
    }

    fn metrics(&self) -> PhaseMetrics {
        PhaseMetrics::new(self.name())
    }
}
