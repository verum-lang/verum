//! Compilation Session Management
//!
//! Manages state across compilation phases including source files,
//! diagnostics, caches, and compiler options.
//!
//! Compilation session: holds compiler options, diagnostics, module registry,
//! and file/module state for the duration of a single compilation run.

use anyhow::Result;
use parking_lot::RwLock;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::time::{Duration, Instant};
use verum_ast::{CfgEvaluator, FileId, Module, SourceFile, TargetConfig};
use verum_common::{List, Map, Maybe, Shared, Text};
#[cfg(feature = "aot")]
use verum_codegen::llvm::{error::Result as TargetResult, target_settings::TargetSettings};
use verum_diagnostics::{Diagnostic, Emitter, EmitterConfig};
use verum_modules::{ModuleId, ModuleLoader, ModuleRegistry};

use crate::compilation_metrics::CompilationProfileReport;
use crate::options::{CompilerOptions, OutputFormat};
use verum_cbgr::tier_analysis::TierAnalysisResult;
use verum_cbgr::tier_types::TierStatistics;

/// Backend facts for one choice of triple, CPU and feature overrides. Only
/// owned data escapes the backend. Layout-only users never need subtarget
/// metadata. Concurrent workers and meta contexts share the initialized facts.
#[cfg(feature = "aot")]
#[derive(Debug, Default)]
pub(crate) struct MachineFacts {
    layout: std::sync::OnceLock<verum_vbc::target_layout::TargetLayout>,
    execution: std::sync::OnceLock<std::sync::Arc<verum_vbc::target::TargetCapabilities>>,
    initializing: parking_lot::Mutex<()>,
}

#[cfg(feature = "aot")]
impl MachineFacts {
    /// Serialize the first fallible queries across both slots. The warm path
    /// takes no lock and a failed backend call publishes no placeholder.
    fn load<T: Clone>(
        &self,
        slot: &std::sync::OnceLock<T>,
        resolve: impl FnOnce() -> Result<T>,
    ) -> Result<T> {
        if let Some(value) = slot.get() {
            return Ok(value.clone());
        }
        let _guard = self.initializing.lock();
        if let Some(value) = slot.get() {
            return Ok(value.clone());
        }
        let value = resolve()?;
        Ok(slot.get_or_init(|| value).clone())
    }

    fn layout(
        &self,
        select: impl FnOnce() -> TargetResult<TargetSettings>,
    ) -> Result<verum_vbc::target_layout::TargetLayout> {
        self.load(&self.layout, || Ok(select()?.layout()?))
    }

    pub(crate) fn capabilities(
        &self,
        select: impl FnOnce() -> TargetResult<TargetSettings>,
    ) -> Result<std::sync::Arc<verum_vbc::target::TargetCapabilities>> {
        self.load(&self.execution, || {
            let facts = select()?.capabilities()?;
            anyhow::ensure!(
                *self.layout.get_or_init(|| facts.layout) == facts.layout,
                "declaration and execution target layouts disagree",
            );
            Ok(std::sync::Arc::new(facts))
        })
    }
}

/// Records consecutive, non-overlapping phase intervals, including early exits.
/// Owns the shared metrics handle so it does not borrow the running pipeline.
pub(crate) struct PhaseTimer {
    metrics: Shared<RwLock<CompilationProfileReport>>,
    name: Text,
    since: Instant,
}

impl PhaseTimer {
    fn record_until(&self, now: Instant) {
        let duration = now.duration_since(self.since);
        self.metrics.write().record_phase(self.name.clone(), duration, 0);
        tracing::info!(target: "verum_compiler::profile", phase = %self.name,
            elapsed_seconds = duration.as_secs_f64(), "compilation phase interval");
    }

    pub(crate) fn next(&mut self, name: &str) {
        let now = Instant::now();
        self.record_until(now);
        self.name = Text::from(name);
        self.since = now;
    }
}

impl Drop for PhaseTimer {
    fn drop(&mut self) {
        self.record_until(Instant::now());
    }
}

/// Function identifier for tier analysis caching.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FunctionId(pub u64);

/// A cold interpreter run can leave one exact source report unevaluated.
/// Publish entries and totals together so concurrent first readers observe
/// the same report. A later write must follow (or explicitly clear) it.
#[derive(Debug, Default)]
struct TierReports {
    pending: Maybe<Shared<Module>>,
    results: Map<FunctionId, TierAnalysisResult>,
    statistics: TierStatistics,
}

/// A compilation session that tracks all state during compilation
///
/// Type-erased script-permission policy.
///
/// Field `.0` matches `PermissionRouter::set_policy` (hash-keyed fast check used
/// by raw syscall gates and bytecode `PermissionAssert`). Optional field `.1`
/// matches `PermissionRouter::set_target_policy` (structured string-target check
/// for filesystem path prefixes, host/port patterns, program names, and env keys).
/// Has a `Debug` stub so `Session` keeps its derived `Debug` impl intact.
pub struct ScriptPermissionPolicy(
    pub Box<verum_vbc::interpreter::permission::PolicyFn>,
    pub Option<Box<verum_vbc::interpreter::permission::TargetPolicyFn>>,
);

impl ScriptPermissionPolicy {
    /// Construct a policy carrying both the hash-keyed fallback and the
    /// structured string-target evaluator.
    pub fn with_target(
        hash_policy: Box<verum_vbc::interpreter::permission::PolicyFn>,
        target_policy: Box<verum_vbc::interpreter::permission::TargetPolicyFn>,
    ) -> Self {
        Self(hash_policy, Some(target_policy))
    }

    /// Evaluate a structured target directly (used by unit tests and tooling).
    pub fn check_target(
        &self,
        scope: verum_vbc::interpreter::permission::PermissionScope,
        target: &str,
    ) -> verum_vbc::interpreter::permission::PermissionDecision {
        if let Some(target_policy) = &self.1 {
            target_policy(scope, target)
        } else {
            let tid = verum_vbc::interpreter::permission::target_id_for(target);
            if (self.0)(scope, tid) == verum_vbc::interpreter::permission::PermissionDecision::Allow
                || (self.0)(
                    scope,
                    verum_vbc::interpreter::permission::WILDCARD_TARGET_ID,
                ) == verum_vbc::interpreter::permission::PermissionDecision::Allow
            {
                verum_vbc::interpreter::permission::PermissionDecision::Allow
            } else {
                verum_vbc::interpreter::permission::PermissionDecision::Deny
            }
        }
    }
}

impl std::fmt::Debug for ScriptPermissionPolicy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("<script permission policy>")
    }
}

// Revision identity belongs to the admitted source, including superseded
// buffers. A filesystem spelling alone cannot distinguish these cases.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SourceKind {
    Disk,
    NamedBuffer,
    Inline,
    Synthetic,
}

#[derive(Debug)]
struct RegisteredSource {
    file: Shared<SourceFile>,
    kind: SourceKind,
}

// A named unsaved revision and a physical dependency can coexist. Disk
// discovery must still admit and fingerprint the actual dependency.
#[derive(Debug, Default)]
struct FileRevisions {
    disk: Maybe<FileId>,
    buffer: Maybe<FileId>,
}

#[derive(Debug, Default)]
struct SessionSources {
    by_id: Map<FileId, RegisteredSource>,
    by_path: Map<PathBuf, FileRevisions>,
    // Inline labels can also be real filenames. Never use them to answer a disk lookup.
    inline_by_path: Map<PathBuf, FileId>,
    // Register physical inputs when admitted, before user code can remove
    // them. Virtual editor buffers and compiler expansions are not disk reads.
    disk_inputs: List<FileId>,
    project_membership: Option<blake3::Hash>,
    path_observations: List<(PathBuf, ScriptPathState)>,
    incomplete_cache_inputs: bool,
}

/// An evaluator can invalidate publication without keeping a session or its
/// source text alive. Clones of a meta context report to the same invocation.
#[derive(Clone, Debug)]
pub(crate) struct ReplayInputs(verum_common::Weak<RwLock<SessionSources>>);

impl ReplayInputs {
    pub(crate) fn mark_incomplete(&self) {
        if let Some(sources) = self.0.upgrade() {
            sources.write().incomplete_cache_inputs = true;
        }
    }
}

/// A resolver decision which cannot be reconstructed from source hashes.
/// Only snapshot-backed runs record these, while the compiler still knows
/// which fallback candidates it visited and which aliases it resolved.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum ScriptPathState {
    Exists(bool),
    IsDir(bool),
    DirectSource,
}

impl ScriptPathState {
    pub fn matches_disk(&self, path: &Path) -> bool {
        match self {
            Self::DirectSource => path.canonicalize().is_ok_and(|now| now == path),
            Self::Exists(expected) => match path.try_exists() {
                Ok(exists) => exists == *expected,
                Err(error) => !expected && matches!(
                    error.kind(), io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                ),
            },
            Self::IsDir(expected) => path.metadata().is_ok_and(|m| m.is_dir() == *expected),
        }
    }
}

/// A read-only view of the inputs retained by this compiler session.
#[derive(Clone, Debug)]
pub(crate) struct SyntaxSourceLookup(Shared<RwLock<SessionSources>>);

impl SyntaxSourceLookup {
    pub(crate) fn snippet(&self, span: verum_ast::Span) -> Option<Text> {
        let sources = self.0.read();
        sources.by_id.get(&span.file_id)?.file.source.as_str()
            .get(span.start as usize..span.end as usize).map(Text::from)
    }
}

fn source_display_name(source: &SourceFile) -> Text {
    match &source.path {
        Some(path) => path.display().to_string().into(),
        None => source.name.clone(),
    }
}

impl SessionSources {
    fn lookup_disk(&self, path: &PathBuf, observed: Option<&str>) -> Result<Option<FileId>> {
        let Some(id) = self.by_path.get(path).and_then(|entries| entries.disk) else {
            return Ok(None);
        };
        if let Some(text) = observed {
            anyhow::ensure!(
                self.by_id[&id].file.source.as_str() == text,
                "source changed during compilation: {}",
                path.display()
            );
        }
        Ok(Some(id))
    }
}

/// The invocation directory is physical, but the last component of a file
/// alias must not change which project supplies the invocation policy.
#[derive(Debug, Clone)]
pub struct ProjectLocation {
    pub(crate) directory: Option<PathBuf>,
    pub(crate) manifest: Option<PathBuf>,
    pub(crate) identity: PathBuf,
    /// Nearest physical manifest, including a package that only bounds lookup.
    pub(crate) boundary: Option<PathBuf>,
}

#[derive(Debug)]
pub(crate) struct ScriptManifest {
    pub(crate) path: PathBuf,
    pub(crate) digest: blake3::Hash,
    pub(crate) prefix: Text,
    pub(crate) config: Result<crate::linker_config::ProjectConfig, Text>,
}

/// Selection made before cache lookup. A missing manifest is also a decision:
/// a later file creation cannot give the prepared entry a new owner.
#[derive(Debug, Clone)]
pub struct ScriptProjectInputs {
    pub membership: blake3::Hash,
    pub has_siblings: bool,
    pub(crate) location: ProjectLocation,
    pub(crate) invocation: Option<std::sync::Arc<ScriptManifest>>,
    pub(crate) owner: Option<std::sync::Arc<ScriptManifest>>,
}

impl ScriptProjectInputs {
    pub fn is_virtual(&self) -> bool {
        self.location.directory.is_none()
    }

    pub fn requires_entry_check(&self) -> bool {
        self.owner.is_some() || self.has_siblings
    }

    /// Include both owners for a file alias. An outer workspace can also
    /// control the sibling walk and the native linker without owning the file.
    pub fn manifest_identities(&self) -> impl Iterator<Item = (&'static str, &Path, blake3::Hash)> {
        let owner = self.owner.as_deref();
        self.invocation.as_deref()
            .filter(move |pkg| !owner.is_some_and(|o| o.path == pkg.path))
            .map(|pkg| ("policy", pkg.path.as_path(), pkg.digest))
            .into_iter()
            .chain(owner.map(|pkg| ("project", pkg.path.as_path(), pkg.digest)))
    }
}

#[derive(Debug)]
struct EntrySnapshot {
    file: FileId,
    project: ScriptProjectInputs,
}

/// Module structure: modules organize code into hierarchical namespaces,
/// with file system mapping (lib.vr=root, foo.vr=module, foo/bar.vr=child).
#[derive(Debug)]
pub struct Session {
    /// Compiler options
    options: CompilerOptions,

    /// Source files indexed by FileId
    source_files: Shared<RwLock<SessionSources>>,

    /// If the caller supplied an entry snapshot, never reopen the logical name.
    entry_snapshot: Option<EntrySnapshot>,

    /// Parsed modules (cached)
    modules: Shared<RwLock<Map<FileId, Shared<Module>>>>,

    /// Module registry for multi-file projects
    /// Module registry: stores module exports for cross-file name resolution.
    module_registry: Shared<RwLock<ModuleRegistry>>,

    /// Diagnostics accumulated during compilation.
    ///
    /// Audit-2.3 (event-stream): the original `Shared<RwLock<List<Diagnostic>>>`
    /// took the write lock on EVERY emit. On a 10K-function module the
    /// thousands of emissions from parallel type-check / refinement /
    /// codegen passes serialised through that single lock — a documented
    /// scalability hotspot. The fix is a hybrid:
    ///
    ///  * **`diagnostics_queue`** — lock-free MPMC queue, all emits
    ///  push here without contention.
    ///  * **`diagnostics_aggregate`** — owned by readers; the list
    ///  read-API drains the queue into this on demand and clones
    ///  the result. Locked, but only on the cold read path.
    ///
    /// Hot-path emit cost: one atomic push (~10 ns) vs a parking_lot
    /// write lock acquire-release (~50 ns uncontended, microseconds
    /// under contention).
    diagnostics_queue: Shared<crossbeam::queue::SegQueue<Diagnostic>>,

    /// Aggregate of diagnostics for read-side access. The queue is
    /// drained into this list on every `diagnostics()` call so the
    /// API surface is identical to the pre-fix `RwLock<List<...>>`
    /// shape.
    diagnostics_aggregate: Shared<RwLock<List<Diagnostic>>>,

    /// Next available FileId (atomic for lock-free allocation).
    ///
    /// Wrapped in `Shared` so that ModuleLoaders created via
    /// `create_module_loader` hand out a single monotonic FileId
    /// sequence consistent with `Session::next_file_id()`. Without
    /// this, the session and its loaders would own *independent*
    /// counters that could collide on the same FileId value.
    next_file_id: Shared<AtomicU32>,

    /// Has any error been emitted? (atomic for lock-free access)
    has_errors: AtomicBool,

    /// Compilation metrics and profiling data
    metrics: Shared<RwLock<CompilationProfileReport>>,

    /// Start time of compilation (for total duration calculation)
    compilation_start: Instant,

    /// Source-level CBGR reports. Code generation builds its own TierContext.
    tier_reports: Shared<RwLock<TierReports>>,

    /// Configuration evaluator for @cfg conditional compilation.
    ///
    /// This evaluator is initialized from CompilerOptions and used to filter
    /// items with @cfg attributes during compilation.
    ///
    /// Conditional compilation: platform-specific and feature-gated code paths.
    cfg_evaluator: CfgEvaluator,

    /// Immutable once selected, shared by declaration collection and workers.
    #[cfg(feature = "aot")]
    pub(crate) machine: std::sync::Arc<MachineFacts>,

    /// Cross-cog module resolver (loaded from Verum.lock or Verum.toml path dependencies).
    /// When set, ModuleLoaders created by this session will dispatch cross-cog imports.
    cog_resolver: Option<verum_modules::cog_resolver::CogResolver>,

    /// Shared SMT routing statistics.
    ///
    /// Populated by verification phases that dispatch through
    /// `verum_smt::SmtBackendSwitcher`. The CLI reads these at the end
    /// of compilation to drive `verum smt-stats` (persisted to
    /// `$VERUM_STATE_DIR/smt-stats.json`). The field is always present —
    /// phases that don't use SMT simply leave it empty.
    ///
    /// `Arc` so the switcher inside each phase can hold an owned handle
    /// without moving the session.
    #[cfg(feature = "smt-verification")]
    routing_stats: std::sync::Arc<verum_smt::routing_stats::RoutingStats>,

    /// Capture the checked VBC image after compilation or cache admission.
    /// The script runner can persist the same module without recompiling it.
    ///
    /// `phase_interpret` records the shared image before invoking main.
    /// Its presence alone says nothing about the program's exit status.
    last_compiled_vbc: Shared<RwLock<Option<std::sync::Arc<verum_vbc::module::VbcModule>>>>,

    /// Script-mode permission policy installed by the CLI runner.
    ///
    /// `Some(closure)` when the entry source is a script and the CLI
    /// has built a policy from the script's resolved `PermissionSet`
    /// (frontmatter ∪ CLI flags). The policy is a function from
    /// `(scope, target_id)` → `Allow | Deny`.
    ///
    /// The pipeline transfers this into the `VbcInterpreter`'s
    /// `PermissionRouter` immediately after constructing the
    /// interpreter, so subsequent intrinsic dispatches (raw syscalls,
    /// gated FFI calls, opt-in `check_permission` calls in stdlib)
    /// hit the script's policy on cache miss.
    ///
    /// `None` for project-mode runs and any single-file run that
    /// isn't a script — those keep the router's default allow-all
    /// behaviour, matching pre-script-mode semantics.
    ///
    /// Boxed-closure type chosen to match `PermissionRouter::set_policy`'s
    /// `F: Fn(...) + Send + Sync + 'static` bound exactly.
    script_permission_policy: Shared<RwLock<Option<ScriptPermissionPolicy>>>,

    /// Process exit code requested by the most recent execution.
    ///
    /// `None` for `()` / `nil` / non-Int returns (CLI exits 0).
    /// `Some(n)` for `Int` / `Bool` returns (CLI exits with `n`).
    ///
    /// Writing this field instead of calling `std::process::exit`
    /// from inside the pipeline lets the CLI run post-execution work
    /// — persisting the script cache, flushing telemetry, printing
    /// timings — *before* the OS terminates the process. Without
    /// this indirection a script that ends in `42` would `exit(42)`
    /// from inside the interpreter, never reaching the cache-store
    /// step, and the next invocation would re-pay the full
    /// compile cost.
    pending_exit_code: Shared<RwLock<Option<i32>>>,

    runtime_report: Shared<RwLock<Option<RuntimeMeasurements>>>,
    jit_report: Option<Shared<RwLock<Option<JitReport>>>>,

    /// AOT permission policy serialised as data (rather than a
    /// closure) so the LLVM lowerer can bake it into the generated
    /// binary at compile time. Built by the CLI from the same
    /// `PermissionSet` that produces `script_permission_policy`,
    /// then read by the pipeline when it constructs
    /// `LoweringConfig` for the AOT path.
    ///
    /// `None` is the trusted-application path — the AOT lowerer
    /// elides every `PermissionAssert` site (matching the
    /// interpreter's allow-all default when no policy is wired).
    #[cfg(feature = "aot")]
    aot_permission_policy: Shared<RwLock<Option<verum_codegen::llvm::AotPermissionPolicy>>>,

    /// ATS-V Phase 6.5 cross-cog peer registry.  Maps
    /// fully-qualified module name (`core.architecture.types`,
    /// `my_app.payment.checkout`, …) to the parsed `Shape` from
    /// that module's `@arch_module(...)` declaration.
    ///
    /// The registry is populated incrementally as
    /// `phase_ats_v` processes each module.  Subsequent modules
    /// look up their `composes_with` peers here to populate the
    /// `composed_foundations` / `cited_lifecycles` / `callee_tiers`
    /// fields of `PhaseInputs`, which activate the cross-cog
    /// anti-patterns AP-004 TierMixing, AP-005 FoundationDrift,
    /// AP-009 LifecycleRegression in real builds.
    ///
    /// Order-dependence: a module whose peer is processed AFTER
    /// it gets `None` on the lookup and the corresponding cross-cog
    /// check skips for that peer (no false-positive — the registry
    /// is "best-effort known-at-this-point").  A future two-pass
    /// architecture will close this by extracting all Shapes in a
    /// pre-pass.
    arch_shape_registry: Shared<RwLock<std::collections::BTreeMap<String, verum_kernel::arch::Shape>>>,
    /// Cross-module function summaries (T0848): qualified fn name →
    /// solved capability row.
    arch_fn_summary_registry:
        Shared<RwLock<std::collections::BTreeMap<String, verum_kernel::arch_rows::Row>>>,
    /// Protocol max-Shapes (T0848 §5b): protocol name → CITED row.
    arch_protocol_max_shape_registry:
        Shared<RwLock<std::collections::BTreeMap<String, verum_kernel::arch_rows::Row>>>,
}

/// Measurements from one interpreter execution, transferred together to the CLI.
#[derive(Debug, Clone)]
pub struct RuntimeMeasurements {
    pub cbgr: verum_common::runtime_diagnostics::CbgrReport,
    pub method_dispatch: verum_common::runtime_diagnostics::MethodDispatchReport,
    pub async_tasks: verum_common::runtime_diagnostics::AsyncTaskReport,
}

/// Final baseline JIT snapshot for one VM invocation, including constructors.
/// A populated arena is evidence of code generation. Zero code and zero
/// exits leave compilation attempts unknown. A deoptimization can be an
/// entry guard with no guest progress. Returns include clean loop exits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
pub struct JitReport {
    pub policy: &'static str,
    pub status: &'static str,
    pub cache: bool,
    pub cache_verified_functions: usize,
    pub typed_facts: usize,
    pub code_bytes: usize,
    pub returned: u64,
    pub deoptimized: u64,
    pub runtime_diagnostics: bool,
    pub count_instructions: bool,
    pub cancel_flag: bool,
    pub timeout_ms: u64,
    pub max_instructions: u64,
    /// Includes a guest-requested process exit, even with a nonzero code.
    pub run_ok: bool,
}

impl Session {
    /// Create a new compilation session.
    ///
    /// Applies cross-cutting feature reconciliations once at startup
    /// (e.g., disabling SMT verification when refinement types are
    /// turned off) so downstream phases see a consistent view of the
    /// language-feature set.
    pub fn new(mut options: CompilerOptions) -> Self {
        Self::reconcile_language_features(&mut options);

        // Build TargetConfig from CompilerOptions
        let target_config = Self::build_target_config(&options);
        let cfg_evaluator = CfgEvaluator::with_config(target_config);

        Self {
            options,
            source_files: Shared::new(RwLock::new(SessionSources::default())),
            entry_snapshot: None,
            modules: Shared::new(RwLock::new(Map::new())),
            module_registry: Shared::new(RwLock::new(ModuleRegistry::new())),
            diagnostics_queue: Shared::new(crossbeam::queue::SegQueue::new()),
            diagnostics_aggregate: Shared::new(RwLock::new(List::new())),
            next_file_id: Shared::new(AtomicU32::new(0)),
            has_errors: AtomicBool::new(false),
            metrics: Shared::new(RwLock::new(CompilationProfileReport::new())),
            compilation_start: Instant::now(),
            tier_reports: Shared::new(RwLock::new(TierReports::default())),
            cfg_evaluator,
            #[cfg(feature = "aot")]
            machine: Default::default(),
            cog_resolver: None,
            #[cfg(feature = "smt-verification")]
            routing_stats: std::sync::Arc::new(verum_smt::routing_stats::RoutingStats::new()),
            last_compiled_vbc: Shared::new(RwLock::new(None)),
            pending_exit_code: Shared::new(RwLock::new(None)),
            runtime_report: Shared::new(RwLock::new(None)),
            jit_report: None,
            script_permission_policy: Shared::new(RwLock::new(None)),
            #[cfg(feature = "aot")]
            aot_permission_policy: Shared::new(RwLock::new(None)),
            arch_shape_registry: Shared::new(RwLock::new(std::collections::BTreeMap::new())),
            arch_fn_summary_registry: Shared::new(RwLock::new(std::collections::BTreeMap::new())),
            arch_protocol_max_shape_registry:
                Shared::new(RwLock::new(std::collections::BTreeMap::new())),
        }
    }

    /// Register a module's parsed `@arch_module(...)` Shape into
    /// the cross-cog peer registry.  Called by `phase_ats_v` after
    /// the per-module Shape is parsed.  Subsequent modules'
    /// `composes_with` lookups read from this registry to populate
    /// AP-004/005/009 production-level checks.
    pub fn register_arch_shape(&self, module_name: String, shape: verum_kernel::arch::Shape) {
        self.arch_shape_registry.write().insert(module_name, shape);
    }

    /// Register one solved function summary under its QUALIFIED name
    /// (`module.path.fn`). Later modules resolve mounted calls here.
    pub fn register_arch_fn_summary(
        &self,
        qualified: String,
        row: verum_kernel::arch_rows::Row,
    ) {
        self.arch_fn_summary_registry.write().insert(qualified, row);
    }

    /// Look up a mounted callee's summary by qualified name.
    pub fn lookup_arch_fn_summary(
        &self,
        qualified: &str,
    ) -> Option<verum_kernel::arch_rows::Row> {
        self.arch_fn_summary_registry.read().get(qualified).cloned()
    }

    /// Register a protocol's declared `@max_shape` row (Cited).
    pub fn register_arch_protocol_max_shape(
        &self,
        protocol: String,
        row: verum_kernel::arch_rows::Row,
    ) {
        self.arch_protocol_max_shape_registry
            .write()
            .insert(protocol, row);
    }

    /// Snapshot the Shape manifest for embedding into a binary
    /// (T0854): every registered module pin plus the joined inferred
    /// surface of all solved function summaries. JSON is append-only
    /// (schema_version leads).
    pub fn arch_shape_manifest_json(&self) -> String {
        // COMPACT by design: the manifest is the artifact's aggregate
        // surface (union of pinned atoms + union of inferred rows),
        // not a per-module dump — a stdlib-linking binary carries
        // thousands of pinned modules, and a megabyte manifest both
        // bloats every binary and (as measured) melts the const-array
        // emitter. Per-module detail stays a SOURCE question
        // (`verum arch query`); the binary answers "what may this
        // artifact do" in atoms.
        let shapes = self.arch_shape_registry.read();
        let summaries = self.arch_fn_summary_registry.read();
        let mut surface = verum_kernel::arch_rows::Row::empty();
        for row in summaries.values() {
            surface.join(row);
        }
        let mut pinned: std::collections::BTreeSet<String> =
            std::collections::BTreeSet::new();
        for shape in shapes.values() {
            for c in shape.requires.iter().chain(shape.exposes.iter()) {
                pinned.insert(format!("{c:?}"));
            }
        }
        let inferred: Vec<String> = surface
            .facts()
            .map(|f| format!("{:?}", f.atom))
            .collect();
        format!(
            "{{\"schema_version\":1,\"tool_version\":{},\"pinned_modules\":{},\"pinned_surface\":{},\"inferred_surface\":{}}}",
            serde_json::to_string(env!("CARGO_PKG_VERSION")).unwrap(),
            shapes.len(),
            serde_json::to_string(&pinned.iter().collect::<Vec<_>>())
                .unwrap_or_else(|_| "[]".into()),
            serde_json::to_string(&inferred).unwrap_or_else(|_| "[]".into()),
        )
    }

    /// Look up a protocol's declared max-Shape.
    pub fn lookup_arch_protocol_max_shape(
        &self,
        protocol: &str,
    ) -> Option<verum_kernel::arch_rows::Row> {
        self.arch_protocol_max_shape_registry
            .read()
            .get(protocol)
            .cloned()
    }

    /// Resolve every entry in `composes_with` to its `(peer_name,
    /// Foundation)` pair, skipping peers not yet in the registry.
    /// Used by `phase_ats_v` to populate
    /// `PhaseInputs.composed_foundations`.  Best-effort under the
    /// current single-pass architecture.
    pub fn resolve_composed_foundations(
        &self,
        composes_with: &[String],
    ) -> Vec<(String, verum_kernel::arch::Foundation)> {
        let registry = self.arch_shape_registry.read();
        composes_with
            .iter()
            .filter_map(|peer| {
                registry
                    .get(peer)
                    .map(|s| (peer.clone(), s.foundation.clone()))
            })
            .collect()
    }

    /// Resolve every entry in `composes_with` to its `(peer_name,
    /// Lifecycle)` pair, skipping peers not yet in the registry.
    pub fn resolve_cited_lifecycles(
        &self,
        composes_with: &[String],
    ) -> Vec<(String, verum_kernel::arch::Lifecycle)> {
        let registry = self.arch_shape_registry.read();
        composes_with
            .iter()
            .filter_map(|peer| {
                registry
                    .get(peer)
                    .map(|s| (peer.clone(), s.lifecycle.clone()))
            })
            .collect()
    }

    /// Resolve every entry in `composes_with` to its `(peer_name,
    /// Tier)` pair, skipping peers not yet in the registry.
    pub fn resolve_callee_tiers(
        &self,
        composes_with: &[String],
    ) -> Vec<(String, verum_kernel::arch::Tier)> {
        let registry = self.arch_shape_registry.read();
        composes_with
            .iter()
            .filter_map(|peer| registry.get(peer).map(|s| (peer.clone(), s.at_tier.clone())))
            .collect()
    }

    /// Resolve AP-024 TransitiveLifecycleRegression chains rooted
    /// at `module_name` against the session's arch-shape registry.
    /// Returns `(intermediate, terminal, terminal_lifecycle)` triples
    /// for every transitively-reachable peer at depth ≥ 2 whose
    /// lifecycle rank is strictly less than the cog's own rank.
    /// AP-009 covers the depth-1 case independently.
    pub fn resolve_transitive_lifecycle_regressions(
        &self,
        module_name: &str,
        self_lifecycle_rank: u8,
    ) -> Vec<(String, String, verum_kernel::arch::Lifecycle)> {
        let registry = self.arch_shape_registry.read();
        let snapshot: std::collections::BTreeMap<String, verum_kernel::arch::Shape> =
            registry.clone();
        verum_kernel::arch_transitive::resolve_transitive_lifecycle_regressions(
            module_name,
            self_lifecycle_rank,
            &snapshot,
        )
    }

    /// Resolve AP-019 FoundationDowngrade transitive chains rooted
    /// at `module_name`.  Returns `(peer, peer_foundation,
    /// downgraded_foundation)` triples for every transitively-
    /// reachable peer at depth ≥ 2 whose foundation neither
    /// subsumes nor is subsumed by the cog's foundation (i.e.
    /// foreign foundation requiring a bridge).  AP-005 covers
    /// the depth-1 case independently.
    pub fn resolve_foundation_downgrades(
        &self,
        module_name: &str,
        self_foundation: &verum_kernel::arch::Foundation,
    ) -> Vec<(
        String,
        verum_kernel::arch::Foundation,
        verum_kernel::arch::Foundation,
    )> {
        let registry = self.arch_shape_registry.read();
        let snapshot: std::collections::BTreeMap<String, verum_kernel::arch::Shape> =
            registry.clone();
        verum_kernel::arch_transitive::resolve_transitive_foundation_downgrades(
            module_name,
            self_foundation,
            &snapshot,
        )
    }

    /// Capture the admitted image after successful entry execution. Failed
    /// runs must leave no candidate for persistent cache publication.
    pub fn record_compiled_vbc(&self, module: std::sync::Arc<verum_vbc::module::VbcModule>) {
        *self.last_compiled_vbc.write() = Some(module);
    }

    /// Take the most recently compiled VBC module, leaving `None` in
    /// the slot. Used by the script-mode runner after a successful
    /// `run_interpreter` to serialise the result into the persistent
    /// script cache. Returns `None` if no compilation captured a VBC
    /// module — e.g., a `--check` run that never reached codegen.
    pub fn take_compiled_vbc(&self) -> Option<std::sync::Arc<verum_vbc::module::VbcModule>> {
        self.last_compiled_vbc.write().take()
    }

    /// Record an OS exit code requested by the most recent execution.
    /// Pipeline code paths that surface a script's tail value (or a
    /// `fn main() -> Int` return) call this; the CLI driver reads it
    /// after post-run housekeeping and translates to
    /// `std::process::exit`.
    pub fn record_exit_code(&self, code: i32) {
        *self.pending_exit_code.write() = Some(code);
    }

    /// Take the pending exit code, leaving `None` in the slot.
    /// Returns `None` for runs that ended with `()` / `nil` /
    /// non-numeric return — the CLI maps those to exit 0.
    pub fn take_exit_code(&self) -> Option<i32> {
        self.pending_exit_code.write().take()
    }

    /// Clear at each execution request, before compilation can fail. A previous
    /// successful run must never supply evidence for an unexecuted request.
    pub(crate) fn begin_execution(&self) {
        self.pending_exit_code.write().take();
        self.last_compiled_vbc.write().take();
        self.runtime_report.write().take();
        let _ = self.take_jit_report();
    }

    /// Request a final JIT snapshot on each execution, independently of
    /// runtime diagnostics. Disabling also drops any unread snapshot.
    pub fn set_jit_reporting(&mut self, enabled: bool) {
        if enabled != self.jit_report.is_some() {
            self.jit_report = enabled.then(|| Shared::new(RwLock::new(None)));
        }
    }

    /// Consume the latest snapshot once. Each new execution request clears
    /// it before admission. A failure during VM execution has run_ok=false.
    pub fn take_jit_report(&self) -> Option<JitReport> {
        self.jit_report.as_ref()?.write().take()
    }

    pub(crate) fn jit_reporting(&self) -> bool {
        self.jit_report.is_some()
    }

    pub(crate) fn record_jit_report(&self, report: JitReport) {
        if let Some(slot) = &self.jit_report {
            *slot.write() = Some(report);
        }
    }

    pub(crate) fn record_runtime_report(&self, report: RuntimeMeasurements) {
        *self.runtime_report.write() = Some(report);
    }

    /// Drain observations together so every consumer sees one execution.
    pub fn take_runtime_measurements(&self) -> Option<RuntimeMeasurements> {
        self.runtime_report.write().take()
    }

    /// Consume the CBGR part for callers of the original reporting API.
    pub fn take_runtime_report(&self) -> Option<verum_common::runtime_diagnostics::CbgrReport> {
        self.take_runtime_measurements().map(|report| report.cbgr)
    }

    /// Install a script-mode permission policy. Called by the CLI
    /// runner immediately after building the `Session` and before
    /// the pipeline reaches `phase_interpret`. The policy
    /// is transferred into the `VbcInterpreter`'s `PermissionRouter`
    /// after the interpreter is constructed; subsequent intrinsic
    /// dispatches consult the script's grants on cache miss.
    ///
    /// Replacing an existing policy is supported but rare — the
    /// expected lifecycle is at-most-once per script run.
    pub fn set_script_permission_policy(&self, policy: ScriptPermissionPolicy) {
        *self.script_permission_policy.write() = Some(policy);
    }

    /// Take the script-mode permission policy, leaving `None` in the
    /// slot. The pipeline calls this after constructing the
    /// interpreter so it can transfer the policy into the router.
    /// Subsequent calls return `None` until a new policy is
    /// installed — there is no replay.
    pub fn take_script_permission_policy(&self) -> Option<ScriptPermissionPolicy> {
        self.script_permission_policy.write().take()
    }

    /// Install an AOT-side permission policy. Counterpart to
    /// `set_script_permission_policy` — same `PermissionSet` source,
    /// different consumer: the AOT lowering pipeline reads this
    /// when it builds `LoweringConfig`, baking the resolved grants
    /// into the generated binary at compile time.
    ///
    /// `None` (the default) is the trusted-application path —
    /// `PermissionAssert` opcodes lower to no-ops, matching the
    /// allow-all interpreter default for plain applications.
    #[cfg(feature = "aot")]
    pub fn set_aot_permission_policy(&self, policy: verum_codegen::llvm::AotPermissionPolicy) {
        *self.aot_permission_policy.write() = Some(policy);
    }

    /// Borrow the AOT permission policy for the current run, if one
    /// is installed. Cloned out so the caller doesn't hold the lock
    /// while constructing the lowering config.
    #[cfg(feature = "aot")]
    pub fn aot_permission_policy(&self) -> Option<verum_codegen::llvm::AotPermissionPolicy> {
        self.aot_permission_policy.read().clone()
    }

    /// Set the cross-cog resolver for external package imports.
    pub fn set_cog_resolver(&mut self, resolver: verum_modules::cog_resolver::CogResolver) {
        {
            let mut registry = self.module_registry.write();
            for name in resolver.cog_names() {
                registry.register_external_cog(name.clone());
            }
        }
        self.cog_resolver = Some(resolver);
    }

    /// Borrow the cross-cog resolver, if one is installed. Used by the
    /// pipeline's `load_external_cog_modules` phase to walk every
    /// registered cog's filesystem root and pre-register its modules
    /// in the session's module registry — same machinery as
    /// `load_project_modules`, sourced from the resolver instead of
    /// the manifest.
    pub fn cog_resolver(&self) -> Option<&verum_modules::cog_resolver::CogResolver> {
        self.cog_resolver.as_ref()
    }

    /// Convenience accessor for the unified language-feature set.
    ///
    /// Equivalent to `self.options().language_features`, but callers that
    /// only need to query features shouldn't have to drag in the full
    /// `CompilerOptions` import.
    pub fn language_features(&self) -> &crate::language_features::LanguageFeatures {
        &self.options.language_features
    }

    /// Apply feature-driven reconciliations that cross-cut the options
    /// struct. Called from `Session::new*` constructors so that no
    /// caller can bypass them.
    ///
    /// Current reconciliations:
    ///  1. If `types.refinement` is disabled, the refinement-type SMT
    ///  path is a no-op — downgrade `verify_mode` to `Runtime` so
    ///  the pipeline doesn't spin up a solver for nothing.
    ///  2. If `codegen.proof_erasure` is disabled, `debug.show_erased_proofs`
    ///  becomes moot but is otherwise harmless (no action).
    fn reconcile_language_features(opts: &mut CompilerOptions) {
        // 1. Refinement off → no SMT solver needed.
        if !opts.language_features.refinement_typing_on() && opts.verify_mode.use_smt() {
            opts.verify_mode = crate::options::VerifyMode::Runtime;
        }
        // 2. [codegen].debug_info → CompilerOptions.debug_info boolean.
        match opts.language_features.codegen.debug_info.as_deref() {
            Some("none") => opts.debug_info = false,
            Some("line" | "full") => opts.debug_info = true,
            _ => {}
        }
        // 3. [runtime].panic → declared as "recorded for codegen"
        //  but no LLVM codegen path currently consults it; the
        //  panic-block emitter routes to the body shape selected
        //  by `[runtime].panic` (commit 85090093 — Unwind or
        //  Abort). No longer tracing-only.

        // The `[runtime]` manifest section parses 8 fields. ALL
        // EIGHT are wired in Tier 0 (interpreter):
        //  - `cbgr_mode`, `async_scheduler`, `heap_policy` flow
        //  through `pipeline/interpreter.rs:78-83` to the VBC
        //  interpreter state.
        //  - `panic` flows through `pipeline/native_codegen.rs` →
        //  `LoweringConfig.panic_strategy` → `PlatformIR::
        //  emit_panic_ir` (commit 85090093) and selects the
        //  `verum_panic` body shape (Unwind / Abort).
        //  - `async_worker_threads` + `task_stack_size` flow
        //  through `pipeline/native_codegen.rs` →
        //  `LoweringConfig.runtime_bridge` →
        //  `PlatformIR.emit_runtime_globals` /
        //  `emit_runtime_bridge_getters` (architectural
        //  prerequisite #261) — manifest values land in
        //  `__verum_runtime_*` LLVM globals at codegen time
        //  and reach stdlib code via `verum_get_runtime_*`
        //  getters. Default 0 keeps stdlib auto-detection
        //  (num_cpus, platform stack size).
        //  - `futures` flows through `pipeline/interpreter.rs:80`
        //  → `InterpreterConfig.futures_enabled` →
        //  `handle_spawn` (Spawn opcode 0xA0), which rejects
        //  spawn operations with a manifest-citing panic when
        //  the user opted out (`async_nursery.rs:54`).
        //  Closes #262.
        //  - `nurseries` flows the same path →
        //  `InterpreterConfig.nurseries_enabled` →
        //  `handle_nursery_init` (NurseryInit opcode 0xA8),
        //  which rejects nursery construction with a manifest-
        //  citing panic; downstream nursery ops become
        //  unreachable without a handle (`async_nursery.rs:360`).
        //

        // Tier 1 (AOT) gating for futures/nurseries also wired
        // (#262-AOT, task #281, commit follows): the LLVM lowering
        // at `verum_codegen/src/llvm/instruction.rs::lower_spawn`
        // and `Instruction::NurseryInit` arm rejects at codegen
        // time when `LoweringConfig.futures_enabled` /
        // `nurseries_enabled` are false. The flags thread from
        // `pipeline/native_codegen.rs::language_features.runtime`.
        // Both Tier 0 (dispatch panic) and Tier 1 (codegen error)
        // produce manifest-citing diagnostics on attempted use.
        let rt = &opts.language_features.runtime;

        // Honest production diagnostic for #271 (multi-threaded async
        // scheduler). The manifest→runtime bridge already flows
        // `async_worker_threads` from Verum.toml → LLVM globals →
        // stdlib's `AsyncRuntimeConfig` (#258 / #259 / #261), but
        // the .vr-side `AsyncRuntime` in `core/async/executor.vr`
        // still runs a single-threaded cooperative event loop. A
        // user setting `async_worker_threads = 4` therefore sees
        // single-threaded behaviour today.
        //

        // Rather than silently accept a non-functional setting,
        // surface a clear diagnostic pointing at the architectural
        // design document. When Phase 1 of #271 lands (worker pool
        // foundation), this warning is removed and the field
        // becomes load-bearing.
        if rt.async_worker_threads > 1 {
            // Two-channel emission:
            //  * tracing::warn! — keeps structured logging
            //  (VERUM_LOG=warn) for embedders ingesting telemetry.
            //  * eprintln! — guarantees the warning surfaces to
            //  human users at every compile. Without the
            //  eprintln a non-default manifest value silently
            //  no-ops (the user expects 4 worker threads, gets
            //  1, never sees why). Using stderr directly so
            //  this works without the verum_cli `ui` module
            //  (which would create a circular dep).
            //

            // VERUM_SUPPRESS_RUNTIME_WARNINGS=1 silences the
            // human-visible channel for embedders that prefer
            // tracing-only telemetry (e.g., CI environments where
            // stderr is reserved for hard errors).
            let n = rt.async_worker_threads;
            tracing::warn!(
                "manifest [runtime].async_worker_threads={} requested but the \
                 stdlib's AsyncRuntime is single-threaded today.  The manifest→runtime \
                 bridge plumbs the value through to LLVM globals (#258/#259/#261) but \
                 the worker pool consumer is not yet implemented.  Architecture is \
                 documented at docs/architecture/multi-threaded-async-scheduler.md \
                 (#271).  Programs run as if `async_worker_threads = 0` until Phase 1 \
                 lands.",
                n,
            );
            if std::env::var_os("VERUM_SUPPRESS_RUNTIME_WARNINGS").is_none() {
                eprintln!(
                    "warning: [runtime].async_worker_threads = {n} requested in \
Verum.toml but the stdlib's AsyncRuntime is single-threaded today; the value \
is observed but does not spawn worker threads.  The multi-threaded scheduler \
lands in #271 (see docs/architecture/multi-threaded-async-scheduler.md).  Set \
async_worker_threads = 0 (auto) or 1 to silence this warning, or set \
VERUM_SUPPRESS_RUNTIME_WARNINGS=1 to keep the value with telemetry only."
                );
            }
        }

        // The `[codegen]` manifest section parses four fields. ALL
        // FOUR are wired:
        //  - `monomorphization_cache` flows through pipeline.rs:
        //  10630 / 12161 to `VbcMonomorphizationPhase::without_
        //  cache()` — manifest `false` actually disables the
        //  cache.
        //  - `tail_call_optimization` flows through
        //  `pipeline/native_codegen.rs` →
        //  `LoweringConfig.tail_call_optimization` →
        //  `lower_vbc_function`, which emits
        //  `disable-tail-calls=true` LLVM string attribute on
        //  every function when manifest sets it `false`.
        //  - `vectorize` flows the same path; emits
        //  `no-loop-vectorize` + `no-slp-vectorize` LLVM string
        //  attributes when manifest sets it `false`.
        //  - `inline_depth` (default 3) flows through
        //  `pipeline/native_codegen.rs` →
        //  `LoweringConfig.inline_depth` → `lower_vbc_function`,
        //  which emits `"inline-threshold"="<N>"` per-function
        //  string attribute (N = inline_depth * 75) when
        //  manifest sets it ≠ 3. Default 3 maps to LLVM's
        //  built-in 225 threshold so default builds emit no
        //  attribute and produce IR bit-identical to pre-wire
        //  output. Closes task #267.
        //

        // No runtime warn! needed — every value the user can set
        // produces observable codegen behaviour.

        // The `[types]` manifest section parses 7 bool fields
        // beyond `refinement` (wired via `refinement_typing_on`)
        // and `coherence_check_depth` (wired in semantic_analysis).
        // ALL 7 are wired (see below):
        //  - `dependent` flows to `TypeChecker.dependent_enabled`
        //  and is consulted at `infer.rs:13439` (gates
        //  dependent pattern matching on inductive types with
        //  indices).
        //  - `cubical` flows to `Unifier.cubical_enabled` and
        //  selects between strict syntactic equality and the
        //  cubical `whnf` normaliser at `unify.rs:186`.
        //  - `higher_kinded` flows to
        //  `TypeChecker.higher_kinded_enabled` and is consulted
        //  at `infer.rs:55696` (gates higher-kinded type
        //  parameter elaboration).
        //  - `coinductive` flows to
        //  `TypeChecker.coinductive_enabled` and is consulted
        //  at `infer.rs:36286` (gates `cofix` semantics).
        //  - `instance_search` flows through
        //  `TypeChecker.set_instance_search_enabled` →
        //  `ProtocolChecker.instance_search_enabled` and gates
        //  the Stage-2 generic-candidate scan in `find_impl`
        //  at `protocol.rs:4356-4361`.
        // All 7 [types].* feature flags are now wired:
        //  - `quotient` flows to `TypeChecker.quotient_enabled`
        //  and is consulted at `infer.rs:48919` (gates the
        //  `TypeDeclBody::Quotient` arm in
        //  `register_type_declaration_body` — rejects the
        //  declaration with a hard error citing the manifest
        //  when disabled).
        //  - `universe_polymorphism` flows to
        //  `TypeChecker.universe_poly_enabled` and is
        //  consulted at `infer.rs:22946` (gates the polymorphic
        //  universe-level forms `Type(u)`, `Type(max(a,b))`,
        //  `Type(succ u)` in `ast_to_type` — rejects with a
        //  hard error when disabled; concrete `Type` /
        //  `Type(N)` always allowed).
        //

        // No runtime warn! needed — every value the user can set
        // produces observable typecheck behaviour.

        // The `[safety]` manifest section parses 6 fields. ALL SIX
        // are wired:
        //  - unsafe_allowed / ffi / capability_required /
        //  forbid_stdlib_extern at pipeline.rs:6391-6393 gate
        //  FFI emission;
        //  - ffi_boundary at phases/safety_gate.rs:197-229 emits
        //  the "extern fn should be marked `unsafe` under
        //  `[safety].ffi_boundary = strict`" warning, threaded
        //  from manifest via SafetyPolicy::from_features.
        //  - mls_level enables declaration and context-boundary gates in
        //  safety_gate. The MlsLevel lattice and parameter classification
        //  helpers do not yet constitute an integrated call-graph analysis:
        //  check_module_call_classifications has no production caller, and
        //  its sidecar is not lexical or carried in imported signatures.
        //  Do not infer noninterference from passing the declaration gate.
        //

        // No runtime warn! needed — every value the user can set
        // produces observable typecheck behaviour.

        // The `[test]` manifest section parses 8 fields, ALL EIGHT
        // load-bearing in `verum_cli::commands::test`:
        //  - `timeout_secs` flows through `TestRunCfg.timeout_secs`
        //  and bounds each test's wall-clock at run time
        //  (commands/test.rs:215).
        //  - `deny_warnings` flows through
        //  `TestRunCfg.deny_warnings` to force
        //  `CompilerOptions.warnings_as_errors = true` for
        //  test compilation (commands/test.rs:216).
        //  - `coverage` flows through
        //  `TestRunCfg.coverage = opts.coverage ||
        //  manifest.test.coverage` enabling LLVM coverage
        //  instrumentation (commands/test.rs:217). CLI flag
        //  and manifest value OR-combine.
        //  - `parallel` gates the rayon worker pool at
        //  commands/test.rs:292 — when false the harness runs
        //  tests serially.
        //

        // The remaining four are load-bearing as of
        // #298 + #273 + #299 (closes #286/#268-Infra):
        //  - `property_testing` (#298): TestRunCfg.property_testing
        //  gates the @property dispatcher in run_single_test;
        //  when false, @property tests record a "disabled"
        //  Pass without invoking the proptest runner.
        //  - `proptest_cases` (#298): TestRunCfg.proptest_cases
        //  is the default `runs` count when @property(runs=N)
        //  does not override.
        //  - `differential` (#273): TestRunCfg.differential
        //  routes every non-property test through both Tier 0
        //  (interpreter) and Tier 1 (AOT) and requires both
        //  to PASS — disagreement is itself the test failure
        //  (the load-bearing soundness gate for the language's
        //  two execution backends).
        //  - `fuzzing` (#299): TestRunCfg.fuzzing drives the
        //  cargo-fuzz orchestrator (commands/fuzz.rs) — after
        //  the regular suite, fuzz/Cargo.toml targets are
        //  discovered and exercised; fresh crash artifacts
        //  count as test failures.

        // The `[protocols]` manifest section parses 5 fields. ALL
        // FIVE are wired:
        //  - `resolution_strategy` flows through
        //  `CommonPipelineConfig.protocol_resolution_strategy` →
        //  `SemanticAnalysisPhase::with_protocol_resolution_
        //  strategy` → `TypeChecker::set_protocol_resolution_
        //  strategy` → `ProtocolChecker.resolution_strategy`,
        //  where `find_impl` consults it for multi-candidate
        //  dispatch (most_specific / first_declared / error).
        //  - `blanket_impls` flows the same path and gates the
        //  candidate-collection filter on `Type::Var(_)`.
        //  - `coherence` flows through pipeline.rs::phase_type_check
        //  → `TypeChecker.set_protocol_coherence_mode` →
        //  `ProtocolChecker.coherence_mode`, gating
        //  `register_impl`'s orphan-rule + overlap checks
        //  (strict = error, lenient = warning, unchecked = skip).
        //  - `higher_kinded_protocols` flows through
        //  `pipeline/phases_orchestration.rs` →
        //  `TypeChecker.set_higher_kinded_protocols_enabled` →
        //  `register_protocol_decl_item`, which rejects HKT
        //  generic params on protocol declarations when the
        //  manifest sets it false (the default). Closes #264.
        //  - `generic_associated_types` flows the same path →
        //  `TypeChecker.set_generic_associated_types_enabled` →
        //  `register_protocol_decl_item`, which rejects
        //  `type Item<T>` inside a protocol body when the
        //  manifest sets it false (the default). Closes #265.
        //

        // No runtime warn! needed — every value the user can set
        // produces observable typecheck behaviour.

        // Proof-certificate emission knobs (#269 + #285): all three
        // fields are now load-bearing across both paths.
        //

        //  - `emit_proof_certificate: bool` — the entry switch.
        //  When true, `pipeline/phases_orchestration.rs::
        //  emit_theorem_certificates` runs at the end of
        //  phase_verify and writes one stub certificate file per
        //  theorem/lemma/corollary in the manifest-selected
        //  format.
        //  - `proof_certificate_format: Option<Text>` — selects the
        //  target format ("lean" | "coq" | "dedukti" |
        //  "metamath" | "opentheory" | "json"). Default "lean".
        //  Unknown values fall back to Lean with a tracing::warn.
        //  - `proof_certificate_path: Option<PathBuf>` — output
        //  directory. Default
        //  `<input_parent>/target/audit-reports/proof-certificates/`.
        //

        // Stub-certificate body: `Admitted.` (Coq) / `sorry` (Lean)
        // / axiom-form (Dedukti / Metamath / OpenTheory) /
        // `proof_status="admitted"` (JSON). Full proof-term
        // reconstruction (where the SMT verifier surfaces the
        // proof term it constructed) is tracked as #285-Followup.
        //

        // Embedder path (still load-bearing): `verum_smt::
        // certificates::CertificateGenerator::generate(&proof,
        // theorem)` for callers that have a real ProofTerm in hand.
        // The new `generate_stub(theorem)` helper is the standard
        // CLI entry point and is what the auto-routing pipeline
        // consumes.

        // `CompilerOptions.continue_on_error` is now load-bearing via
        // `Session::collect_phase_error` (session.rs:1043) which the
        // compilation pipeline calls at each phase site in
        // `validate_module` (pipeline.rs). When the flag is true,
        // phase errors are converted into Severity::Error diagnostics
        // and accumulated; the pipeline runs all phases and aborts at
        // the final `abort_if_errors()` checkpoint. When the flag is
        // false (the default), `collect_phase_error` is a no-op
        // pass-through and the pipeline retains its short-circuit
        // semantics. Closes #270.
        //

        // The safety_gate phase deliberately bypasses
        // collect_phase_error — a safety violation is a HARD security
        // boundary that always aborts.
    }

    /// Access the shared SMT routing statistics handle.
    ///
    /// Phase code clones this `Arc` when constructing an
    /// `SmtBackendSwitcher`, so all verification work in a session
    /// shares a single stats collector. The CLI calls
    /// `.as_json()` / `.report()` on the returned handle after
    /// compilation completes.
    #[cfg(feature = "smt-verification")]
    pub fn routing_stats(&self) -> &std::sync::Arc<verum_smt::routing_stats::RoutingStats> {
        &self.routing_stats
    }

    /// Replace the routing-stats handle (used by test harnesses that
    /// need to inject a pre-populated collector).
    #[cfg(feature = "smt-verification")]
    pub fn set_routing_stats(
        &mut self,
        stats: std::sync::Arc<verum_smt::routing_stats::RoutingStats>,
    ) {
        self.routing_stats = stats;
    }

    /// Register external cog dependencies from lockfile data.
    ///
    /// Each entry is (name, version, root_path). This is a convenience method
    /// so CLI code doesn't need to depend on verum_modules directly.
    pub fn register_cog_dependencies(&mut self, deps: Vec<(String, String, std::path::PathBuf)>) {
        if deps.is_empty() {
            return;
        }
        let mut resolver = verum_modules::cog_resolver::CogResolver::new();
        for (name, version, root_path) in deps {
            resolver.register_cog(name, version, root_path);
        }
        self.set_cog_resolver(resolver);
    }

    /// Create a new compilation session with a pre-populated module registry.
    ///
    /// This is an optimization for test performance: instead of re-registering
    /// ~166 stdlib modules for every test (~500ms), tests can pass a deep_clone
    /// of a cached registry (~1ms).
    ///
    /// # Arguments
    ///
    /// * `options` - Compiler options for this session
    /// * `registry` - Pre-populated module registry (typically a deep_clone of the stdlib cache)
    ///
    /// # Example
    ///
    /// ```ignore
    /// // Get cached registry (returns None if not yet populated)
    /// if let Some(registry) = get_cached_stdlib_registry() {
    ///  let session = Session::with_registry(options, registry);
    ///  // session now has stdlib modules pre-loaded
    /// }
    /// ```
    pub fn with_registry(mut options: CompilerOptions, registry: ModuleRegistry) -> Self {
        Self::reconcile_language_features(&mut options);

        let target_config = Self::build_target_config(&options);
        let cfg_evaluator = CfgEvaluator::with_config(target_config);

        Self {
            options,
            source_files: Shared::new(RwLock::new(SessionSources::default())),
            entry_snapshot: None,
            modules: Shared::new(RwLock::new(Map::new())),
            module_registry: Shared::new(RwLock::new(registry)),
            diagnostics_queue: Shared::new(crossbeam::queue::SegQueue::new()),
            diagnostics_aggregate: Shared::new(RwLock::new(List::new())),
            next_file_id: Shared::new(AtomicU32::new(0)),
            has_errors: AtomicBool::new(false),
            metrics: Shared::new(RwLock::new(CompilationProfileReport::new())),
            compilation_start: Instant::now(),
            tier_reports: Shared::new(RwLock::new(TierReports::default())),
            cfg_evaluator,
            #[cfg(feature = "aot")]
            machine: Default::default(),
            cog_resolver: None,
            #[cfg(feature = "smt-verification")]
            routing_stats: std::sync::Arc::new(verum_smt::routing_stats::RoutingStats::new()),
            last_compiled_vbc: Shared::new(RwLock::new(None)),
            pending_exit_code: Shared::new(RwLock::new(None)),
            runtime_report: Shared::new(RwLock::new(None)),
            jit_report: None,
            script_permission_policy: Shared::new(RwLock::new(None)),
            #[cfg(feature = "aot")]
            aot_permission_policy: Shared::new(RwLock::new(None)),
            arch_shape_registry: Shared::new(RwLock::new(std::collections::BTreeMap::new())),
            arch_fn_summary_registry: Shared::new(RwLock::new(std::collections::BTreeMap::new())),
            arch_protocol_max_shape_registry:
                Shared::new(RwLock::new(std::collections::BTreeMap::new())),
        }
    }

    /// Build a TargetConfig from CompilerOptions
    ///
    /// Parses target_triple or detects host platform, then applies
    /// custom features and flags from options.
    fn build_target_config(options: &CompilerOptions) -> TargetConfig {
        // Start with host platform detection or parse target triple
        let mut config = if let Some(ref triple) = options.target_triple {
            TargetConfig::for_target(triple.as_str())
        } else {
            TargetConfig::host()
        };

        // Apply debug_assertions: prefer the manifest-side override
        // when callers supply one (carries `[profile.<name>].
        // debug_assertions` from Verum.toml). Falls back to the
        // auto-derive `optimization_level == 0` rule when the
        // override is absent. Closes the inert-defense pattern at
        // commands/build.rs:217-248 where the manifest value was
        // tracing-only.
        config.debug_assertions = options
            .debug_assertions_override
            .unwrap_or(options.optimization_level == 0);

        // Apply test mode
        config.test = options.test_mode;

        // Add enabled features
        for feature in &options.cfg_features {
            config.features.push(feature.clone());
        }

        // Add custom key-value pairs
        for (key, value) in &options.cfg_custom {
            config.custom.insert(key.clone(), value.clone());
        }

        config
    }

    /// Get compiler options
    pub fn options(&self) -> &CompilerOptions {
        &self.options
    }

    /// Get mutable compiler options (for pipeline-detected flags like GPU kernels)
    pub fn options_mut(&mut self) -> &mut CompilerOptions {
        #[cfg(feature = "aot")]
        {
            // Previously bound meta contexts keep the original selection.
            self.machine = Default::default();
        }
        &mut self.options
    }

    /// Get the cfg evaluator for conditional compilation.
    ///
    /// Use this to check if items with @cfg attributes should be included
    /// in compilation based on the current target configuration.
    ///
    /// # Example
    ///
    /// ```ignore
    /// let item = // ... item with @cfg(unix) attribute
    /// if session.cfg_evaluator().should_include(&item) {
    ///  // Process the item
    /// }
    /// ```
    pub fn cfg_evaluator(&self) -> &CfgEvaluator {
        &self.cfg_evaluator
    }

    /// Get the current target configuration
    pub fn target_config(&self) -> &TargetConfig {
        self.cfg_evaluator.config()
    }

    /// Native declarations use the actual selected machine. The stand-alone
    /// stdlib baker has no LLVM dependency and targets the portable VBC ABI.
    /// A cross target without a machine cannot supply record offsets.
    pub fn declaration_layout(&self) -> Result<Option<verum_vbc::target_layout::TargetLayout>> {
        #[cfg(feature = "aot")]
        let layout = self.machine.layout(|| self.target_settings())?;
        #[cfg(not(feature = "aot"))]
        let layout = {
            if self.explicit_machine() {
                return Ok(None);
            }
            verum_vbc::target_layout::TargetLayout::VBC
        };
        self.validate_machine_layout(layout)?;
        Ok(Some(layout))
    }

    fn validate_machine_layout(&self, layout: verum_vbc::target_layout::TargetLayout) -> Result<()> {
        let width = self.target_config().target_pointer_width.as_str();
        anyhow::ensure!(
            width.parse::<u32>().ok() == Some(layout.pointer_bits()),
            "target_pointer_width {width} disagrees with the selected {}-bit ABI",
            layout.pointer_bits(),
        );
        Ok(())
    }

    pub(crate) fn explicit_machine(&self) -> bool {
        self.options.target_triple.is_some()
            || self.options.target_cpu.is_some()
            || self.options.target_features.is_some()
    }

    /// Resolve the execution ABI before running any user code, including
    /// global constructors. None means the standalone virtual machine only.
    pub fn execution_target(&self) -> Result<Option<std::sync::Arc<verum_vbc::target::TargetCapabilities>>> {
        #[cfg(feature = "aot")]
        {
            let facts = self.machine.capabilities(|| self.target_settings())?;
            self.validate_machine_layout(facts.layout)?;
            Ok(Some(facts))
        }
        #[cfg(not(feature = "aot"))]
        {
            anyhow::ensure!(
                !self.explicit_machine(),
                "an explicit execution target requires a verified machine layout (enable aot)",
            );
            Ok(None)
        }
    }

    /// Shared CPU/feature selection for VM queries and native code generation.
    #[cfg(feature = "aot")]
    pub fn target_settings(&self) -> TargetResult<TargetSettings> {
        TargetSettings::resolve(
            self.options.target_triple.as_deref(), self.options.target_cpu.as_deref(),
            self.options.target_features.as_deref(),
        )
    }

    /// Read an immutable source snapshot, reusing its identity across filesystem aliases.
    pub fn load_file(&self, path: &Path) -> Result<FileId> {
        self.load_file_snapshot(path, None)
    }

    /// Scanners that already read the file register those exact bytes for parsing and diagnostics.
    pub(crate) fn load_file_snapshot(&self, path: &Path, observed: Option<&str>) -> Result<FileId> {
        let key = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
        if let Some(id) = self.source_files.read().lookup_disk(&key, observed)? {
            return Ok(id);
        }

        let bytes = match observed {
            Some(text) => text.to_owned(),
            None => std::fs::read_to_string(&key)?,
        };
        let mut sources = self.source_files.write();
        if let Some(id) = sources.lookup_disk(&key, Some(&bytes))? {
            return Ok(id);
        }
        let file_id = self.allocate_file_id();
        let name = path.file_name().and_then(|name| name.to_str()).unwrap_or("unknown");
        let mut source = SourceFile::new(file_id, name.to_owned(), bytes);
        source.path = Some(key.clone());
        verum_common::register_source_file(file_id, key.display().to_string(), source.source.as_str());
        sources.by_id.insert(file_id, RegisteredSource {
            file: Shared::new(source),
            kind: SourceKind::Disk,
        });
        sources.by_path.entry(key).or_default().disk = Some(file_id);
        sources.disk_inputs.push(file_id);
        Ok(file_id)
    }

    pub(crate) fn is_virtual_inline_path(path: &Path) -> bool {
        path.file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.starts_with('<') && n.ends_with('>'))
    }

    /// An unnamed buffer has no filesystem identity. Named buffers use the
    /// physical parent even before the last path component exists.
    pub(crate) fn buffer_path_identity(path: &Path) -> io::Result<Option<PathBuf>> {
        if Self::is_virtual_inline_path(path) {
            Ok(None)
        } else {
            Self::entry_path_identity(path).map(Some)
        }
    }

    /// Buffers may name a file which does not exist yet. Use the same
    /// absolute spelling at admission, project lookup and cache publication.
    pub fn entry_path_identity(input: &Path) -> io::Result<PathBuf> {
        let absolute = std::path::absolute(input)?;
        let mut existing = absolute.as_path();
        // Named buffers can be several new directories below a symlink.
        // Only append ordinary missing components to a resolved ancestor.
        // An inaccessible path, dangling link or unresolved '..' has no
        // unambiguous owner and must not acquire the caller's policy.
        loop {
            match existing.canonicalize() {
                Ok(mut physical) => {
                    if existing != absolute {
                        physical.push(absolute.strip_prefix(existing).map_err(io::Error::other)?);
                    }
                    return Ok(physical);
                }
                Err(error) if error.kind() == io::ErrorKind::NotFound => {
                    if existing.file_name().is_none() {
                        return Err(error);
                    }
                    match existing.symlink_metadata() {
                        Err(missing) if missing.kind() == io::ErrorKind::NotFound => {}
                        Err(other) => return Err(other),
                        Ok(_) => return Err(error),
                    }
                    existing = existing.parent().ok_or(error)?;
                }
                Err(error) => return Err(error),
            }
        }
    }

    /// Bind the primary source exactly once, keeping the original spelling for
    /// diagnostics and the captured physical path for the source registry.
    pub fn load_entry_snapshot(
        &mut self,
        source_code: &str,
        identity: &Path,
        project: &ScriptProjectInputs,
    ) -> Result<FileId> {
        anyhow::ensure!(self.entry_snapshot.is_none(), "entry snapshot already registered");
        anyhow::ensure!(project.location.identity == identity, "project snapshot belongs to a different entry");
        let key = (!project.is_virtual()).then(|| identity.to_owned());
        let file = self.register_source_string(source_code, &self.options.input, key);
        self.entry_snapshot = Some(EntrySnapshot { file, project: project.clone() });
        Ok(file)
    }

    pub(crate) fn script_project(&self) -> Option<&ScriptProjectInputs> {
        self.entry_snapshot.as_ref().map(|entry| &entry.project)
    }

    pub(crate) fn script_project_for(&self, file: FileId) -> Option<&ScriptProjectInputs> {
        self.entry_snapshot.as_ref().filter(|entry| entry.file == file).map(|entry| &entry.project)
    }

    pub(crate) fn entry_snapshot(&self) -> Result<Option<FileId>> {
        let Some(entry) = &self.entry_snapshot else {
            return Ok(None);
        };
        let input = &self.options.input;
        let unchanged = if entry.project.is_virtual() {
            input == &entry.project.location.identity
        } else {
            Self::entry_path_identity(input)? == entry.project.location.identity
        };
        anyhow::ensure!(
            unchanged,
            "source entry target changed during preparation: {}",
            input.display()
        );
        Ok(Some(entry.file))
    }

    /// Only admission knows whether a label denotes a file or an anonymous buffer.
    pub(crate) fn is_inline_source(&self, file: FileId) -> bool {
        self.source_files.read().by_id.get(&file)
            .is_some_and(|source| source.kind == SourceKind::Inline)
    }

    /// A parsed entry supplied without a CLI input must still name the
    /// registered revision. Only a buffer can lack a backing file.
    /// Return the invocation spelling and the exact identity verified below.
    pub(crate) fn parsed_entry_path(&self, file: FileId) -> Result<(PathBuf, Option<PathBuf>)> {
        let (path, kind) = {
            let sources = self.source_files.read();
            let source = sources.by_id.get(&file)
                .ok_or_else(|| anyhow::anyhow!("unknown entry source {file:?}"))?;
            let path = source.file.path.as_ref()
                .filter(|path| !path.as_os_str().is_empty())
                .ok_or_else(|| anyhow::anyhow!("no registered entry path for {file:?}"))?;
            (path.clone(), source.kind)
        };
        // Never hold the session lock across filesystem operations. A deleted
        // file must not turn into an editor buffer or a different owner.
        let (key, observed) = match kind {
            SourceKind::Disk => {
                let physical = path.canonicalize()?;
                anyhow::ensure!(physical == path, "source entry target changed: {}", path.display());
                let bytes = std::fs::read_to_string(&physical)?;
                (Some(physical), Some(bytes))
            }
            SourceKind::NamedBuffer => (Some(Self::entry_path_identity(&path)?), None),
            SourceKind::Inline => (None, None),
            SourceKind::Synthetic => anyhow::bail!("a generated source cannot be a project entry"),
        };
        let sources = self.source_files.read();
        let current = match &key {
            Some(identity) if kind == SourceKind::Disk => sources.lookup_disk(identity, observed.as_deref())?,
            Some(identity) => sources.by_path.get(identity).and_then(|entries| entries.buffer),
            None => sources.inline_by_path.get(&path).copied(),
        };
        anyhow::ensure!(current == Some(file), "stale parsed entry: {}", path.display());
        Ok((path, key))
    }

    /// Load source code from a string (for testing and REPL)
    pub fn load_source_string(&self, source_code: &str, virtual_path: PathBuf) -> Result<FileId> {
        let key = if virtual_path.as_os_str().is_empty() {
            None
        } else {
            Self::buffer_path_identity(&virtual_path)?
        };
        Ok(self.register_source_string(source_code, &virtual_path, key))
    }

    fn register_source_string(&self, source_code: &str, virtual_path: &Path, key: Option<PathBuf>) -> FileId {
        // Allocate new FileId
        let file_id = self.allocate_file_id();

        // Create SourceFile from string
        let mut source_file = SourceFile::new(
            file_id,
            virtual_path.to_string_lossy().to_string(),
            source_code.to_string(),
        );
        source_file.path = Some(virtual_path.to_owned());

        // Register with global registry for error diagnostics
        verum_common::register_source_file(
            file_id,
            virtual_path.display().to_string(),
            source_code,
        );

        // Editor revisions retain distinct FileIds, even at the same path.
        let mut sources = self.source_files.write();
        let kind = if let Some(identity) = key {
            sources.by_path.entry(identity).or_default().buffer = Some(file_id);
            SourceKind::NamedBuffer
        } else {
            sources.inline_by_path.insert(virtual_path.to_owned(), file_id);
            SourceKind::Inline
        };
        sources.by_id.insert(file_id, RegisteredSource { file: Shared::new(source_file), kind });

        file_id
    }

    /// Load a SYNTHETIC source string produced by macro / derive /
    /// monomorphization / @delegate expansion (#274 + #284).
    ///
    /// The resulting `SourceFile` carries a `SyntheticOrigin`
    /// back-pointer at the user-source span that triggered the
    /// expansion. Diagnostics emitted against spans inside this
    /// file are resolved to user-visible locations via
    /// `Span::resolve_to_user_source(|fid| self.synthetic_origin(fid))`.
    ///
    /// `name`: human-readable label for the synthetic file (e.g.
    ///  `"<derive:Eq for User>"`, `"<macro:assert_eq>"`,
    ///  `"<mono:List<Int>>"`). Surfaces in diagnostic output when
    ///  the user span is unavailable.
    /// `parent_file`: FileId of the file the expansion was triggered
    ///  from. May itself be synthetic — chains are walked
    ///  transitively by `resolve_to_user_source`.
    /// `call_site_span`: the user-source span in `parent_file` that
    ///  triggered this expansion (the @derive attribute span, the
    ///  macro callsite, the generic call that monomorphized…).
    /// `kind`: classification of the expansion for renderer labels.
    pub fn load_synthetic_source(
        &self,
        name: impl Into<String>,
        source_code: &str,
        parent_file: FileId,
        call_site_span: verum_common::span::Span,
        kind: verum_common::span::SyntheticKind,
    ) -> Result<FileId> {
        let file_id = self.allocate_file_id();
        let origin = verum_common::span::SyntheticOrigin {
            parent_file,
            call_site_span,
            kind,
        };
        let name_str = name.into();
        let source_file =
            SourceFile::synthetic(file_id, name_str.clone(), source_code.to_string(), origin);

        // Register with global registry too — diagnostic renderers
        // that walk through verum_common::global_get_filename see
        // the synthetic name. The provenance chain lives on the
        // session-side SourceFile (queried via
        // `synthetic_origin(file_id)`), since the global registry
        // doesn't carry SyntheticOrigin payload.
        verum_common::register_source_file(file_id, &name_str, source_code);

        self.source_files
            .write()
            .by_id
            .insert(file_id, RegisteredSource {
                file: Shared::new(source_file),
                kind: SourceKind::Synthetic,
            });

        Ok(file_id)
    }

    /// Look up the `SyntheticOrigin` for a FileId, if any.
    ///
    /// Used by `Span::resolve_to_user_source(|fid| session.
    /// synthetic_origin(fid))` to walk the chain from a synthetic
    /// span back to its user-source ancestor. Returns `None` for
    /// user-loaded files and unknown IDs — the resolver treats
    /// `None` as "this is the user span; stop walking".
    pub fn synthetic_origin(&self, file_id: FileId) -> Option<verum_common::span::SyntheticOrigin> {
        self.source_files
            .read()
            .by_id
            .get(&file_id)
            .and_then(|sf| sf.file.synthetic_origin)
    }

    pub(crate) fn syntax_sources(&self) -> SyntaxSourceLookup {
        SyntaxSourceLookup(self.source_files.clone())
    }

    /// The same canonical keys own entry, sibling and mounted source snapshots.
    /// A virtual source needs no filesystem entry to remain in the registry.
    #[cfg(feature = "aot")]
    pub(crate) fn has_source_path(&self, canonical_path: &PathBuf) -> bool {
        self.source_files.read().by_path.contains_key(canonical_path)
    }

    /// Get source file by ID.
    pub fn get_source(&self, file_id: FileId) -> Option<Shared<SourceFile>> {
        self.source_files.read().by_id.get(&file_id).map(|source| source.file.clone())
    }

    /// Add a parsed module to the cache
    pub fn cache_module(&self, file_id: FileId, module: Module) {
        self.modules.write().insert(file_id, Shared::new(module));
    }

    /// Get cached module
    pub fn get_module(&self, file_id: FileId) -> Option<Shared<Module>> {
        self.modules.read().get(&file_id).cloned()
    }

    /// Snapshot every cached module currently in the session as a
    /// `Vec` of [`Shared<Module>`] handles. Order is unspecified.
    ///
    /// **Use case** (#188 / #318): the apply-graph builder consumes
    /// every parsed module in the workspace to build a dependency
    /// view. Returning a `Vec` keeps the read-lock window short —
    /// callers iterate after the lock drops.
    pub fn iter_cached_modules(&self) -> Vec<Shared<Module>> {
        self.modules.read().values().cloned().collect()
    }

    /// Emit a diagnostic.
    ///
    /// Audit-2.3: lock-free push onto `diagnostics_queue`. Concurrent
    /// emitters from parallel type-check / refinement / codegen passes
    /// don't block each other. The error flag uses an atomic for the
    /// same reason.
    pub fn emit_diagnostic(&self, diagnostic: Diagnostic) {
        let is_error = diagnostic.severity() == verum_diagnostics::Severity::Error;

        self.diagnostics_queue.push(diagnostic);

        if is_error {
            self.has_errors.store(true, Ordering::Relaxed);
        }
    }

    /// Emit multiple diagnostics (batched for efficiency).
    ///
    /// SegQueue has no batch-push API, so the loop is just N atomic
    /// pushes — still lock-free and faster than the prior write-lock
    /// roundtrip per diagnostic.
    pub fn emit_diagnostics(&self, diagnostics: List<Diagnostic>) {
        if diagnostics.is_empty() {
            return;
        }
        let has_error = diagnostics
            .iter()
            .any(|d| d.severity() == verum_diagnostics::Severity::Error);
        for diag in diagnostics {
            self.diagnostics_queue.push(diag);
        }
        if has_error {
            self.has_errors.store(true, Ordering::Relaxed);
        }
    }

    /// Drain the lock-free queue into the aggregate list, then return
    /// a clone of the aggregate. The drain is performed under the
    /// aggregate write-lock so concurrent readers see consistent
    /// snapshots.
    pub fn diagnostics(&self) -> List<Diagnostic> {
        // Drain queue → aggregate.
        let mut aggregate = self.diagnostics_aggregate.write();
        while let Some(d) = self.diagnostics_queue.pop() {
            aggregate.push(d);
        }
        aggregate.clone()
    }

    /// Clear all diagnostics. Drains both the queue and the aggregate
    /// list so subsequent reads start fresh.
    pub fn clear_diagnostics(&self) {
        // Drain queue without retaining.
        while self.diagnostics_queue.pop().is_some() {}
        self.diagnostics_aggregate.write().clear();
        self.has_errors.store(false, Ordering::Relaxed);
    }

    /// Check if any errors have been emitted
    pub fn has_errors(&self) -> bool {
        self.has_errors.load(Ordering::Relaxed)
    }

    /// Get number of errors. Drains the lock-free queue into the
    /// aggregate first so the count covers the latest emissions.
    pub fn error_count(&self) -> usize {
        self.diagnostics()
            .iter()
            .filter(|d| d.severity() == verum_diagnostics::Severity::Error)
            .count()
    }

    /// Get number of warnings. Same drain semantics as `error_count`.
    pub fn warning_count(&self) -> usize {
        self.diagnostics()
            .iter()
            .filter(|d| d.severity() == verum_diagnostics::Severity::Warning)
            .count()
    }

    /// Human snippets must use the same bytes as the checked spans, even
    /// for stdin, unsaved edits and sources replaced after compilation.
    fn diagnostic_emitter(&self, config: EmitterConfig, diagnostics: &[Diagnostic]) -> Emitter {
        let show_source = config.show_source && matches!(
            config.format,
            verum_diagnostics::OutputFormat::Human | verum_diagnostics::OutputFormat::HumanNoColor
        );
        let mut emitter = Emitter::new(config);
        if !show_source {
            return emitter;
        }
        let paths: verum_common::Set<Text> = diagnostics.iter()
            .flat_map(Diagnostic::all_spans)
            .map(|span| span.file.clone())
            .collect();
        if paths.is_empty() {
            return emitter;
        }
        // LineColSpan preserves the display path but no revision ID. Never
        // choose between different contents by hash-map iteration order.
        let mut snapshots = Map::<Text, verum_common::Maybe<Shared<SourceFile>>>::new();
        {
            let sources = self.source_files.read();
            for RegisteredSource { file: source, .. } in sources.by_id.values() {
                let path = source_display_name(source);
                if paths.contains(&path) {
                    snapshots.entry(path).and_modify(|previous| {
                        if previous.as_ref().is_some_and(|old| old.source != source.source) {
                            *previous = None;
                        }
                    }).or_insert_with(|| Some(source.clone()));
                }
            }
        }
        for (path, file) in snapshots {
            emitter.set_source_snapshot(&path, file.as_ref().map(|source| source.source.as_str()));
        }
        emitter
    }

    /// Render and display all diagnostics
    pub fn display_diagnostics(&self) -> Result<()> {
        let config = EmitterConfig {
            format: match self.options.output_format {
                OutputFormat::Human => verum_diagnostics::OutputFormat::Human,
                OutputFormat::Json => verum_diagnostics::OutputFormat::Json,
            },
            colors: self.options.use_color(),
            show_source: true,
            context_lines: 2,
        };

        let diagnostics = self.diagnostics();
        let mut emitter = self.diagnostic_emitter(config, &diagnostics);
        // Write diagnostics to stderr (not stdout) so they can be captured by test runners
        let stderr = io::stderr();
        let mut handle = stderr.lock();

        for diagnostic in diagnostics {
            emitter.emit(&diagnostic, &mut handle)?;
        }

        Ok(())
    }

    /// Format all diagnostics to a string (for testing)
    pub fn format_diagnostics(&self) -> String {
        let config = EmitterConfig {
            format: verum_diagnostics::OutputFormat::Human,
            colors: false,
            show_source: true,
            context_lines: 2,
        };

        let diagnostics = self.diagnostics();
        let mut emitter = self.diagnostic_emitter(config, &diagnostics);
        let mut output = Vec::new();

        for diagnostic in diagnostics {
            let _ = emitter.emit(&diagnostic, &mut output);
        }

        String::from_utf8_lossy(&output).to_string()
    }

    /// Abort compilation if errors exist
    pub fn abort_if_errors(&self) -> Result<()> {
        if self.has_errors() {
            self.display_diagnostics()?;
            anyhow::bail!(
                "{}",
                verum_diagnostics::compilation_failure_summary(self.error_count())
            );
        }
        Ok(())
    }

    /// Phase-result reducer for the `continue_on_error` semantics.
    ///
    /// Pipeline phases historically used `phase.do_thing()?;` —
    /// every phase short-circuits on the first hard error. That
    /// model fails IDE / LSP / CI workflows that want ALL
    /// diagnostics in one pass: a single missing semicolon hides
    /// every subsequent type error.
    ///
    /// This helper lets the pipeline opt into accumulation: when
    /// `CompilerOptions.continue_on_error` is true and a phase
    /// returns `Err`, the error is converted into a Severity::Error
    /// diagnostic (preserving the message) and `Ok(())` is returned
    /// so the caller can keep running subsequent phases. The
    /// accumulated diagnostics surface at `abort_if_errors()` at
    /// the end of the pipeline.
    ///
    /// When `continue_on_error` is false (the default), this
    /// function is a no-op pass-through — `result` is returned
    /// verbatim, preserving the current short-circuit behaviour.
    ///
    /// Closes the inert-defense pattern at session.rs:659 — pre-fix
    /// `continue_on_error` landed on the session but no production
    /// code path consulted it.
    pub fn collect_phase_error(&self, phase_name: &str, result: Result<()>) -> Result<()> {
        if self.options().continue_on_error {
            if let Err(e) = result {
                // Convert the error into a Severity::Error diagnostic
                // so it's visible in the same channel as phase-emitted
                // diagnostics. Most phases already emit a diagnostic
                // before returning Err, so this is typically additive
                // context (the error message) rather than the only
                // record of the failure.
                let diag =
                    verum_diagnostics::DiagnosticBuilder::new(verum_diagnostics::Severity::Error)
                        .message(format!("{}: {}", phase_name, e))
                        .build();
                self.emit_diagnostic(diag);
            }
            Ok(())
        } else {
            result
        }
    }

    /// Get source file content for a span
    pub fn source_content(&self, file_id: FileId) -> Option<Text> {
        self.get_source(file_id).map(|s| s.source.clone())
    }

    /// Allocate a new FileId
    pub(crate) fn allocate_file_id(&self) -> FileId {
        // Use atomic fetch_add for lock-free file ID allocation
        let id = self.next_file_id.fetch_add(1, Ordering::Relaxed);
        FileId::new(id)
    }

    pub(crate) fn record_project_membership(&self, membership: Option<blake3::Hash>) {
        self.source_files.write().project_membership = membership;
    }

    fn record_path_state(&self, path: &Path, state: Option<ScriptPathState>) {
        if self.entry_snapshot.is_none() {
            return;
        }
        let mut sources = self.source_files.write();
        match state {
            Some(state) if path.is_absolute() && path.to_str().is_some() => {
                sources.path_observations.push((path.to_owned(), state));
            }
            _ => sources.incomplete_cache_inputs = true,
        }
    }

    pub(crate) fn module_header_warnings(
        &self, path: &Path, module: &Module,
    ) -> List<verum_modules::loader::ModuleHeaderWarning> {
        use verum_modules::loader::{HeaderProbe, validate_module_headers_observed};
        validate_module_headers_observed(path, module, |path, probe| {
            self.record_path_state(path, match probe {
                HeaderProbe::Exists(value) => Some(ScriptPathState::Exists(value)),
                HeaderProbe::IsDir(value) => Some(ScriptPathState::IsDir(value)),
                HeaderProbe::Unknown => None,
            });
        }).into()
    }

    /// Preserve the first existing candidate rule, including negative probes.
    /// An unreadable path still behaves as absent for this invocation but
    /// cannot support reuse of the result on a later launch.
    pub(crate) fn resolve_import_candidate(&self, path: &Path) -> io::Result<Option<PathBuf>> {
        match path.try_exists() {
            Ok(true) => {
                let resolved = path.canonicalize()?;
                if self.entry_snapshot.is_some() {
                    // An alias can also change the owner used for mount
                    // diagnostics. Do not publish it as a direct import.
                    self.record_path_state(path, (path == resolved).then_some(ScriptPathState::DirectSource));
                }
                Ok(Some(resolved))
            }
            result => {
                let absent = match result {
                    Ok(_) => true,
                    Err(e) => matches!(e.kind(), io::ErrorKind::NotFound | io::ErrorKind::NotADirectory),
                };
                self.record_path_state(path, absent.then_some(ScriptPathState::Exists(false)));
                Ok(None)
            }
        }
    }

    pub(crate) fn replay_inputs(&self) -> ReplayInputs {
        ReplayInputs(Shared::downgrade(&self.source_files))
    }

    pub fn script_path_observations(&self) -> Option<List<(PathBuf, ScriptPathState)>> {
        let sources = self.source_files.read();
        (!sources.incomplete_cache_inputs).then(|| sources.path_observations.clone())
    }

    /// Disk-backed dependencies retained at admission. Do not publish under
    /// the lookup key when discovery changed or a sibling was skipped.
    pub fn script_dependencies(
        &self,
        expected_membership: blake3::Hash,
    ) -> Option<List<Shared<SourceFile>>> {
        let sources = self.source_files.read();
        if sources.project_membership != Some(expected_membership) {
            return None;
        }
        sources
            .disk_inputs
            .iter()
            .map(|id| sources.by_id.get(id).map(|source| source.file.clone()))
            .collect()
    }

    /// Get all source files
    pub fn all_sources(&self) -> List<Shared<SourceFile>> {
        self.source_files
            .read()
            .by_id
            .values()
            .map(|source| source.file.clone())
            .collect()
    }

    /// Get statistics about the session
    pub fn stats(&self) -> SessionStats {
        SessionStats {
            num_files: self.source_files.read().by_id.len(),
            num_modules: self.modules.read().len(),
            num_errors: self.error_count(),
            num_warnings: self.warning_count(),
        }
    }

    /// Create a module loader for the session.
    ///
    /// Uses the input directory (or file's parent) as the root path for module resolution.
    ///
    /// Module loader initialized from session root path for file-to-module mapping.
    pub fn create_module_loader(&self) -> ModuleLoader {
        // When input is a directory, use it directly as the root
        // When input is a file, use its parent directory
        let root_path = if self.options.input.is_dir() {
            self.options.input.clone()
        } else if let Some(parent) = self.options.input.parent() {
            parent.to_path_buf()
        } else {
            PathBuf::from(".")
        };
        let mut loader = ModuleLoader::new(root_path);
        // Wire loader to the session's unified FileId and ModuleId
        // allocators. Without this, each loader owns its own counters
        // and IDs from independent loaders collide.
        loader.set_file_id_allocator(self.next_file_id.clone());
        loader.set_module_id_allocator(self.module_registry.read().id_allocator());
        // Attach cross-cog resolver if available (from Verum.lock)
        if let Some(ref resolver) = self.cog_resolver {
            loader.set_cog_resolver(resolver.clone());
        }
        loader
    }

    /// Hand out the Session's ModuleId allocator handle so secondary
    /// loaders (e.g. pipeline-side lazy_resolver) can join the same
    /// monotonic sequence.
    pub fn module_id_allocator(&self) -> Shared<AtomicU32> {
        self.module_registry.read().id_allocator()
    }

    /// Hand out the Session's FileId allocator handle.
    pub fn file_id_allocator(&self) -> Shared<AtomicU32> {
        self.next_file_id.clone()
    }

    /// Get access to the module registry.
    ///
    /// Module registry: stores module exports for cross-file name resolution.
    pub fn module_registry(&self) -> Shared<RwLock<ModuleRegistry>> {
        self.module_registry.clone()
    }

    /// Register a module in the module registry.
    ///
    /// Module registry: stores module exports for cross-file name resolution.
    pub fn register_module(&self, module_info: verum_modules::ModuleInfo) -> ModuleId {
        self.module_registry.write().register(module_info)
    }

    /// Get a module by ID from the registry.
    ///
    /// Module registry: stores module exports for cross-file name resolution.
    pub fn get_module_by_id(&self, id: ModuleId) -> Option<Shared<verum_modules::ModuleInfo>> {
        self.module_registry.read().get(id).into()
    }

    /// Get a module by path from the registry.
    ///
    /// Module registry: stores module exports for cross-file name resolution.
    pub fn get_module_by_path(&self, path: &str) -> Option<Shared<verum_modules::ModuleInfo>> {
        self.module_registry.read().get_by_path(path).into()
    }

    /// Discover all .vr files in a directory tree.
    ///
    /// This enables multi-file project compilation.
    ///
    /// Module loader initialized from session root path for file-to-module mapping.
    pub fn discover_project_files(&self) -> Result<List<PathBuf>> {
        // When input is a directory (like 'src/'), search inside it directly
        // When input is a file, search from its parent directory
        let root_path = if self.options.input.is_dir() {
            self.options.input.clone()
        } else if let Some(parent) = self.options.input.parent() {
            parent.to_path_buf()
        } else {
            PathBuf::from(".")
        };

        let mut verum_files = List::new();
        self.discover_files_recursive(&root_path, &mut verum_files)?;
        Ok(verum_files)
    }

    /// Recursively discover .vr files in a directory.
    /// SAFETY: Uses depth limit to prevent stack overflow on deep directory structures
    fn discover_files_recursive(&self, dir: &Path, files: &mut List<PathBuf>) -> Result<()> {
        const MAX_DEPTH: usize = 100; // Prevent stack overflow
        self.discover_files_recursive_impl(dir, files, 0, MAX_DEPTH)
    }

    /// Internal implementation with depth tracking
    fn discover_files_recursive_impl(
        &self,
        dir: &Path,
        files: &mut List<PathBuf>,
        current_depth: usize,
        max_depth: usize,
    ) -> Result<()> {
        if !dir.is_dir() {
            return Ok(());
        }

        // Depth limit to prevent stack overflow
        if current_depth >= max_depth {
            tracing::debug!(
                "Maximum directory depth ({}) reached at {:?}",
                max_depth,
                dir
            );
            return Ok(());
        }

        for entry in std::fs::read_dir(dir)? {
            let entry = entry?;
            let path = entry.path();

            // Skip symlinks to prevent infinite loops
            if path.is_symlink() {
                continue;
            }

            if path.is_dir() {
                if !crate::module_utils::has_package_manifest(&path)? {
                    self.discover_files_recursive_impl(&path, files, current_depth + 1, max_depth)?;
                }
            } else if let Some(ext) = path.extension() {
                if ext == "vr" {
                    files.push(path);
                }
            }
        }

        Ok(())
    }

    /// Convert AST Span (byte offsets) to Diagnostic Span (line/column).
    ///
    /// This method performs efficient conversion using the cached line start
    /// information in SourceFile. If the source file is not found, it returns
    /// a placeholder span to ensure diagnostics can still be displayed.
    ///
    /// # Performance
    ///
    /// - O(log n) lookup via binary search on line starts
    /// - < 1ms per conversion (typically ~100ns)
    /// - No allocations for cache hits
    ///
    /// # Arguments
    ///
    /// * `ast_span` - The byte-offset span from AST
    ///
    /// # Returns
    ///
    /// A LineColSpan with 1-indexed line/column numbers for diagnostic display.
    /// Returns placeholder "<unknown>:1:1" if source file not found.
    ///
    /// # Examples
    ///
    /// ```ignore
    /// let file_id = session.load_file(Path::new("test.vr"))?;
    /// let ast_span = Span::new(0, 10, file_id);
    /// let diag_span = session.convert_span(ast_span);
    /// assert_eq!(diag_span.file, "test.vr");
    /// ```
    pub fn convert_span(&self, ast_span: verum_ast::Span) -> verum_diagnostics::Span {
        // Handle dummy/synthetic spans gracefully
        if ast_span.is_dummy() {
            return verum_diagnostics::Span::new("<generated>", 1, 1, 1);
        }

        // Look up the source file
        let source_files = self.source_files.read();
        let source_file = match source_files.by_id.get(&ast_span.file_id) {
            Some(sf) => &sf.file,
            None => {
                // Fallback: source file not in session (shouldn't happen in normal flow)
                return verum_diagnostics::Span::new(
                    &format!("<unknown file {:?}>", ast_span.file_id),
                    1,
                    1,
                    1,
                );
            }
        };

        let display_name = source_display_name(source_file);

        // Convert using SourceFile's efficient line lookup
        match source_file.span_to_line_col(ast_span) {
            Some(mut line_col_span) => {
                // Update the file name to use the full path
                line_col_span.file = display_name;
                line_col_span
            }
            None => {
                // Fallback: span doesn't match file (shouldn't happen)
                verum_diagnostics::Span::new(display_name.as_str(), 1, 1, 1)
            }
        }
    }

    // ==================== METRICS API ====================

    /// Record a compilation phase execution with timing and memory info
    ///
    /// This method is used to track performance of individual compilation phases
    /// for profiling and optimization purposes.
    ///
    /// # Arguments
    ///
    /// * `phase_name` - Name of the phase (e.g., "Lexing", "Parsing", "Type Checking")
    /// * `duration` - Time taken to execute the phase
    /// * `memory_allocated` - Memory allocated during this phase (in bytes)
    pub fn record_phase_metrics(
        &self,
        phase_name: &str,
        duration: Duration,
        memory_allocated: usize,
    ) {
        self.metrics
            .write()
            .record_phase(Text::from(phase_name), duration, memory_allocated);
    }

    pub(crate) fn measure_phase(&self, name: &str) -> PhaseTimer {
        PhaseTimer {
            metrics: self.metrics.clone(),
            name: Text::from(name),
            since: Instant::now(),
        }
    }

    /// Record one completed interval and start the next at the same instant.
    pub(crate) fn finish_phase(&self, phase: &str, since: &mut Instant) {
        let now = Instant::now();
        self.record_phase_metrics(phase, now.duration_since(*since), 0);
        *since = now;
    }

    /// Get individual phase timings as (name, duration) pairs.
    pub fn get_phase_timings(&self) -> Vec<(String, Duration)> {
        let metrics = self.metrics.read();
        metrics
            .phase_metrics
            .iter()
            .map(|p| (p.phase_name.to_string(), p.duration))
            .collect()
    }

    /// Record module compilation metrics
    ///
    /// Tracks individual module compilation for identifying slow modules.
    pub fn record_module_metrics(
        &self,
        module_name: &str,
        duration: Duration,
        function_count: usize,
    ) {
        self.metrics
            .write()
            .add_module(Text::from(module_name), duration, function_count);
    }

    /// Get the total compilation duration since session start
    pub fn total_duration(&self) -> Duration {
        self.compilation_start.elapsed()
    }

    /// Finalize metrics and get the complete profiling report
    ///
    /// This should be called at the end of compilation to:
    /// - Calculate percentages
    /// - Detect bottlenecks
    /// - Generate summary statistics
    ///
    /// Returns a cloned copy of the finalized metrics report.
    pub fn finalize_metrics(&self) -> CompilationProfileReport {
        let mut metrics = self.metrics.write();
        metrics.total_duration = self.compilation_start.elapsed();
        metrics.finalize();
        metrics.clone()
    }

    /// Get current (unfinalized) metrics
    ///
    /// Returns a snapshot of the current metrics without finalization.
    /// Useful for progress reporting during long compilations.
    pub fn current_metrics(&self) -> CompilationProfileReport {
        self.metrics.read().clone()
    }

    /// Get phase-specific metrics for populating BuildMetrics
    ///
    /// Returns durations for common phases (parse, typecheck, codegen, etc.)
    /// for backward compatibility with CLI's BuildMetrics struct.
    pub fn get_build_metrics(&self) -> BuildMetrics {
        let metrics = self.metrics.read();
        let mut parse_time = Duration::ZERO;
        let mut typecheck_time = Duration::ZERO;
        let mut codegen_time = Duration::ZERO;
        let mut optimization_time = Duration::ZERO;
        let mut link_time = Duration::ZERO;
        let mut total_lines = 0;

        // Extract phase-specific durations
        for phase in &metrics.phase_metrics {
            let name = phase.phase_name.as_str().to_lowercase();
            if name.contains("pars")
                || name.contains("lex")
                || name.contains("stdlib")
                || name.contains("project module")
                || name.contains("dependency")
            {
                parse_time += phase.duration;
            } else if name.contains("type")
                || name.contains("semantic")
                || name.contains("cbgr")
                || name.contains("verif")
            {
                typecheck_time += phase.duration;
            } else if name.contains("codegen") || name.contains("code gen") {
                codegen_time += phase.duration;
            } else if name.contains("optim") || name.contains("mono") {
                optimization_time += phase.duration;
            } else if name.contains("link") {
                link_time += phase.duration;
            }
        }

        // Calculate total lines from modules
        for module in &metrics.module_metrics {
            total_lines += module.lines_of_code;
        }

        BuildMetrics {
            parse_time,
            typecheck_time,
            codegen_time,
            optimization_time,
            link_time,
            total_lines,
        }
    }

    // ==================== TIER ANALYSIS CACHE API ====================

    pub(crate) fn defer_tier_report(&mut self, module: Shared<Module>) {
        // Preserve cumulative statistics in reused sessions without retaining
        // a history of source trees.
        self.write_tier_reports().pending = Some(module);
    }

    fn write_tier_reports(&self) -> parking_lot::RwLockWriteGuard<'_, TierReports> {
        let mut reports = self.tier_reports.write();
        if let Some(module) = reports.pending.take() {
            for (id, result) in Self::deferred_tier_results(&module) {
                reports.statistics.merge(&result.stats);
                reports.results.insert(id, result);
            }
        }
        reports
    }

    fn read_tier_reports(&self) -> parking_lot::RwLockReadGuard<'_, TierReports> {
        let reports = self.tier_reports.read();
        if reports.pending.is_none() {
            return reports;
        }
        drop(reports);
        parking_lot::RwLockWriteGuard::downgrade(self.write_tier_reports())
    }

    /// Store a source-level tier analysis result in the session cache.
    pub fn cache_tier_analysis(&self, function_id: FunctionId, result: TierAnalysisResult) {
        self.write_tier_reports().results.insert(function_id, result);
    }

    /// Get cached tier analysis result for a function.
    ///
    /// # Arguments
    ///
    /// * `function_id` - Unique identifier for the function
    ///
    /// # Returns
    ///
    /// The cached analysis result if available, None otherwise.
    pub fn get_tier_analysis(&self, function_id: FunctionId) -> Option<TierAnalysisResult> {
        self.read_tier_reports().results.get(&function_id).cloned()
    }

    /// Check if tier analysis exists for a function.
    pub fn has_tier_analysis(&self, function_id: FunctionId) -> bool {
        self.read_tier_reports().results.contains_key(&function_id)
    }

    /// Merge tier statistics from another analysis.
    ///
    /// Called after analyzing functions to accumulate statistics across
    /// all functions in the compilation unit.
    pub fn merge_tier_statistics(&self, stats: &TierStatistics) {
        self.write_tier_reports().statistics.merge(stats);
    }

    /// Get a copy of the current tier statistics.
    pub fn tier_statistics(&self) -> TierStatistics {
        self.read_tier_reports().statistics.clone()
    }

    /// Get all cached tier analysis results.
    ///
    /// Returns a cloned map of all function analysis results.
    pub fn all_tier_analyses(&self) -> Map<FunctionId, TierAnalysisResult> {
        self.read_tier_reports().results.clone()
    }

    /// Clear the tier analysis cache.
    ///
    /// Useful for incremental compilation when functions are recompiled.
    pub fn clear_tier_cache(&self) {
        *self.tier_reports.write() = TierReports::default();
    }

    /// Get the number of functions with cached tier analysis.
    pub fn tier_cache_size(&self) -> usize {
        self.read_tier_reports().results.len()
    }
}

/// Build metrics for backward compatibility with CLI
#[derive(Debug, Clone, Default)]
pub struct BuildMetrics {
    /// Time spent parsing source files
    pub parse_time: Duration,

    /// Time spent type checking
    pub typecheck_time: Duration,

    /// Time spent generating code (LLVM IR / bytecode)
    pub codegen_time: Duration,

    /// Time spent on optimization passes
    pub optimization_time: Duration,

    /// Time spent linking (for AOT mode)
    pub link_time: Duration,

    /// Total lines of code compiled
    pub total_lines: usize,
}

/// Statistics about a compilation session
#[derive(Debug, Clone)]
pub struct SessionStats {
    /// Number of source files loaded
    pub num_files: usize,

    /// Number of modules parsed
    pub num_modules: usize,

    /// Number of errors
    pub num_errors: usize,

    /// Number of warnings
    pub num_warnings: usize,
}

impl SessionStats {
    /// Display statistics
    pub fn display(&self) -> Text {
        format!(
            "Session: {} files, {} modules, {} errors, {} warnings",
            self.num_files, self.num_modules, self.num_errors, self.num_warnings
        )
        .into()
    }
}

#[cfg(test)]
mod debug_assertions_override_tests {
    use super::*;

    #[test]
    fn debug_assertions_override_false_wins_over_optlevel_zero() {
        // Pin: when the manifest sets `[profile.dev].
        // debug_assertions = false` (turn the flag OFF despite
        // opt-level=0), the override flows through
        // CompilerOptions.debug_assertions_override to
        // TargetConfig.debug_assertions. Pre-fix the auto-derive
        // `optimization_level == 0` rule was authoritative — every
        // `@cfg(debug_assertions)` evaluated as if the manifest
        // value didn't exist.
        let mut opts = CompilerOptions::default();
        opts.optimization_level = 0;
        opts.debug_assertions_override = Some(false);
        let session = Session::new(opts);
        assert!(
            !session.cfg_evaluator().config().debug_assertions,
            "debug_assertions_override = Some(false) must win over \
             auto-derive (optimization_level == 0 → true)"
        );
    }

    #[test]
    fn debug_assertions_override_true_wins_over_optlevel_three() {
        // Pin: the inverse — `[profile.release].debug_assertions =
        // true` (turn the flag ON despite opt-level=3) reaches
        // TargetConfig.
        let mut opts = CompilerOptions::default();
        opts.optimization_level = 3;
        opts.debug_assertions_override = Some(true);
        let session = Session::new(opts);
        assert!(
            session.cfg_evaluator().config().debug_assertions,
            "debug_assertions_override = Some(true) must win over \
             auto-derive (optimization_level == 3 → false)"
        );
    }

    #[test]
    fn debug_assertions_falls_back_to_autoderive_when_no_override() {
        // Pin: when the manifest doesn't set the field
        // (debug_assertions_override = None), the auto-derive
        // rule applies — opt-level=0 → debug_assertions=true,
        // opt-level=3 → debug_assertions=false. Callers who
        // don't explicitly configure the field get the unchanged
        // historical behaviour.
        let mut opts = CompilerOptions::default();
        opts.optimization_level = 0;
        opts.debug_assertions_override = None;
        let session = Session::new(opts);
        assert!(
            session.cfg_evaluator().config().debug_assertions,
            "no override + opt-level=0 must auto-derive to true"
        );

        let mut opts = CompilerOptions::default();
        opts.optimization_level = 3;
        opts.debug_assertions_override = None;
        let session = Session::new(opts);
        assert!(
            !session.cfg_evaluator().config().debug_assertions,
            "no override + opt-level=3 must auto-derive to false"
        );
    }
}

#[cfg(test)]
mod continue_on_error_tests {
    use super::*;

    #[test]
    fn collect_phase_error_default_passes_through_err() {
        // Pin: with continue_on_error=false (the default), an Err
        // result propagates unchanged. The pipeline retains its
        // short-circuit semantics.
        let opts = CompilerOptions::default();
        assert!(
            !opts.continue_on_error,
            "default continue_on_error must be false"
        );
        let session = Session::new(opts);
        let phase_err: Result<()> = Err(anyhow::anyhow!("phase failed"));
        let result = session.collect_phase_error("test_phase", phase_err);
        assert!(
            result.is_err(),
            "with continue_on_error=false, Err must propagate"
        );
    }

    #[test]
    fn collect_phase_error_default_passes_through_ok() {
        // Pin: Ok results pass through unchanged regardless of flag.
        let opts = CompilerOptions::default();
        let session = Session::new(opts);
        let phase_ok: Result<()> = Ok(());
        assert!(session.collect_phase_error("test_phase", phase_ok).is_ok());
    }

    #[test]
    fn collect_phase_error_continue_swallows_err() {
        // Pin: with continue_on_error=true, an Err result is
        // converted to a Severity::Error diagnostic and the function
        // returns Ok(()). The pipeline can keep running subsequent
        // phases.
        let mut opts = CompilerOptions::default();
        opts.continue_on_error = true;
        let session = Session::new(opts);

        let pre_count = session.error_count();
        let phase_err: Result<()> = Err(anyhow::anyhow!("type error: cannot unify Int with Text"));
        let result = session.collect_phase_error("type_check", phase_err);
        assert!(
            result.is_ok(),
            "with continue_on_error=true, Err must be swallowed"
        );
        let post_count = session.error_count();
        assert_eq!(
            post_count,
            pre_count + 1,
            "exactly one error diagnostic must be added"
        );
    }

    #[test]
    fn collect_phase_error_continue_with_ok_does_not_emit_diagnostic() {
        // Pin: under continue_on_error=true, Ok results do NOT
        // emit a diagnostic — only Err results do.
        let mut opts = CompilerOptions::default();
        opts.continue_on_error = true;
        let session = Session::new(opts);

        let pre_count = session.error_count();
        let phase_ok: Result<()> = Ok(());
        assert!(session.collect_phase_error("test_phase", phase_ok).is_ok());
        assert_eq!(
            session.error_count(),
            pre_count,
            "Ok result must not emit any diagnostic"
        );
    }

    #[test]
    fn collect_phase_error_continue_accumulates_multiple() {
        // Pin: under continue_on_error=true, multiple Err results
        // accumulate as multiple diagnostics — the pipeline can
        // run all phases and surface every error in one pass.
        // This is the IDE/LSP/CI use case.
        let mut opts = CompilerOptions::default();
        opts.continue_on_error = true;
        let session = Session::new(opts);

        let _ = session.collect_phase_error("phase1", Err(anyhow::anyhow!("error A")));
        let _ = session.collect_phase_error("phase2", Err(anyhow::anyhow!("error B")));
        let _ = session.collect_phase_error("phase3", Err(anyhow::anyhow!("error C")));

        assert!(
            session.error_count() >= 3,
            "three Err results must accumulate as ≥3 diagnostics; got {}",
            session.error_count()
        );
    }
}

#[cfg(test)]
mod synthetic_source_tests {
    use super::*;
    use verum_common::span::{Span, SyntheticKind};

    #[test]
    fn load_synthetic_source_records_origin() {
        // Pin: load_synthetic_source registers a SourceFile whose
        // synthetic_origin field carries the parent FileId, the
        // call-site span, and the SyntheticKind. The session-side
        // synthetic_origin(file_id) helper retrieves it.
        let session = Session::new(CompilerOptions::default());

        // First load a user-source file to get a real parent FileId.
        let parent_id = session
            .load_source_string("fn main() {}", "/tmp/main.vr".into())
            .unwrap();
        let call_site = Span::new(0, 12, parent_id);

        let synth_id = session
            .load_synthetic_source(
                "<derive:Eq for User>",
                "fn eq(...) { ... }",
                parent_id,
                call_site,
                SyntheticKind::DeriveExpansion,
            )
            .unwrap();

        let origin = session
            .synthetic_origin(synth_id)
            .expect("synthetic origin must be present");
        assert_eq!(origin.parent_file, parent_id);
        assert_eq!(origin.call_site_span, call_site);
        assert_eq!(origin.kind, SyntheticKind::DeriveExpansion);
    }

    #[test]
    fn user_source_files_have_no_synthetic_origin() {
        // Pin: load_source_string creates user-source files with
        // synthetic_origin = None. This is the resolve_to_user_
        // source termination signal.
        let session = Session::new(CompilerOptions::default());
        let user_id = session
            .load_source_string("fn main() {}", "/tmp/main.vr".into())
            .unwrap();
        assert!(session.synthetic_origin(user_id).is_none());
    }

    #[test]
    fn unknown_file_id_returns_none() {
        // Pin: defence — looking up an unregistered FileId returns
        // None. The resolver treats None as "stop walking" so
        // gracefully terminates on out-of-band IDs.
        let session = Session::new(CompilerOptions::default());
        let bogus = FileId::new(99_999);
        assert!(session.synthetic_origin(bogus).is_none());
    }

    #[test]
    fn resolve_to_user_source_walks_session_origin_chain() {
        // Pin: end-to-end integration of the source-map plumbing —
        // a synthetic-FileId span resolves through the session's
        // origin lookup back to the user-source span. This is the
        // load-bearing path that diagnostic renderers will adopt.
        let session = Session::new(CompilerOptions::default());

        // User → macro → derive: two-layer synthetic chain.
        let user_id = session
            .load_source_string("fn main() {}", "/tmp/main.vr".into())
            .unwrap();
        let user_span = Span::new(100, 150, user_id);

        let macro_id = session
            .load_synthetic_source(
                "<macro:my_macro>",
                "expanded body",
                user_id,
                user_span,
                SyntheticKind::MacroExpansion,
            )
            .unwrap();
        let macro_span = Span::new(0, 20, macro_id);

        let derive_id = session
            .load_synthetic_source(
                "<derive:inside_macro>",
                "fn eq() {}",
                macro_id,
                macro_span,
                SyntheticKind::DeriveExpansion,
            )
            .unwrap();

        // Span inside the deepest synthetic file:
        let leaf = Span::new(0, 10, derive_id);
        let resolved = leaf.resolve_to_user_source(|fid| session.synthetic_origin(fid));

        assert_eq!(
            resolved.user_span, user_span,
            "resolve must walk both layers back to user source"
        );
        assert_eq!(
            resolved.expansion_chain,
            vec![
                SyntheticKind::DeriveExpansion,
                SyntheticKind::MacroExpansion
            ],
            "chain must be ordered leaf-to-root"
        );
    }

    #[test]
    fn synthetic_file_id_is_distinct_from_parent() {
        // Pin: the allocator gives each synthetic file a fresh ID
        // disjoint from its parent. Sharing the FileId would defeat
        // the parent-chain walk (resolve would loop or short-circuit
        // immediately).
        let session = Session::new(CompilerOptions::default());
        let parent_id = session
            .load_source_string("fn main() {}", "/tmp/main.vr".into())
            .unwrap();
        let synth_id = session
            .load_synthetic_source(
                "<synthetic>",
                "// synthesized",
                parent_id,
                Span::new(0, 0, parent_id),
                SyntheticKind::Other,
            )
            .unwrap();
        assert_ne!(
            synth_id, parent_id,
            "synthetic FileId must be distinct from parent"
        );
    }
}
