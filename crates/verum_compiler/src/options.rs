//! Compiler Options and Configuration
//!
//! This module defines all compiler options including verification modes,
//! profiling settings, and output formats.

use std::path::PathBuf;
use verum_common::{List, Text};
pub use verum_vbc::jit::JitPolicy;

use crate::language_features::LanguageFeatures;
use crate::lint::LintConfig;
use crate::profile_system::Profile;

/// A named build selects its linker policy independently of the optimization
/// level. A release with optimization disabled is still a release build.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuildProfile {
    Dev,
    Release,
}

impl BuildProfile {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Dev => "dev",
            Self::Release => "release",
        }
    }

    pub const fn directory(self) -> &'static str {
        match self {
            Self::Dev => "debug",
            Self::Release => "release",
        }
    }

    pub const fn default_opt_level(self) -> u8 {
        match self {
            Self::Dev => 0,
            Self::Release => 3,
        }
    }

    pub const fn default_debug_info(self) -> bool {
        matches!(self, Self::Dev)
    }
}

/// Output format for diagnostics
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum OutputFormat {
    /// Human-readable colored output
    #[default]
    Human,
    /// JSON output for IDE integration
    Json,
}

/// Per-variant projection for [`OutputFormat`].
#[derive(Debug, Clone, Copy)]
pub struct OutputFormatMeta {
    pub name: &'static str,
}

impl OutputFormat {
    pub const ALL: &'static [Self] = &[Self::Human, Self::Json];

    pub const fn meta(self) -> OutputFormatMeta {
        match self {
            Self::Human => OutputFormatMeta { name: "human" },
            Self::Json => OutputFormatMeta { name: "json" },
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        for v in Self::ALL {
            if v.meta().name == s {
                return Some(*v);
            }
        }
        None
    }

    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().name
    }
}

/// Verification strategy strictness for the `verum verify` live
/// path, mirroring the upper rungs of the `@verify(...)` strategy
/// ladder (`grammar/verum.ebnf`): `Proof` is today's behaviour;
/// `Thorough` makes termination obligations MANDATORY (a loop with
/// no provable `decreases` measure fails the run — absence is an
/// error, not silence); `Certified` additionally runs the proof
/// kernel's K-rule recheck over every function before SMT. (T0671)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum VerifyStrategy {
    /// Standard proof obligations (contracts, body safety)
    #[default]
    Proof,
    /// Proof + mandatory invariant/termination obligations
    Thorough,
    /// Thorough + kernel formation recheck
    Certified,
}

impl VerifyStrategy {
    /// Whether termination obligations are mandatory at this rung.
    pub fn mandatory_termination(self) -> bool {
        matches!(self, VerifyStrategy::Thorough | VerifyStrategy::Certified)
    }

    /// Whether the kernel recheck preamble runs at this rung.
    pub fn kernel_recheck(self) -> bool {
        matches!(self, VerifyStrategy::Certified)
    }
}

/// Verification mode for refinement types
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, clap::ValueEnum)]
pub enum VerifyMode {
    /// Always use runtime checks (skip SMT)
    Runtime,

    /// Always use SMT verification
    Proof,

    /// Automatically decide based on complexity heuristics
    #[default]
    Auto,
}

/// Per-variant projection for [`VerifyMode`].
///
/// `use_smt` and `use_runtime` were previously two parallel
/// matches!(); now they live next to `name` so any new variant must
/// classify itself once.
#[derive(Debug, Clone, Copy)]
pub struct VerifyModeMeta {
    pub name: &'static str,
    pub use_smt: bool,
    pub use_runtime: bool,
}

impl VerifyMode {
    pub const ALL: &'static [Self] = &[Self::Runtime, Self::Proof, Self::Auto];

    pub const fn meta(self) -> VerifyModeMeta {
        match self {
            Self::Runtime => VerifyModeMeta {
                name: "runtime",
                use_smt: false,
                use_runtime: true,
            },
            Self::Proof => VerifyModeMeta {
                name: "proof",
                use_smt: true,
                use_runtime: false,
            },
            Self::Auto => VerifyModeMeta {
                name: "auto",
                use_smt: true,
                use_runtime: true,
            },
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        for v in Self::ALL {
            if v.meta().name == s {
                return Some(*v);
            }
        }
        None
    }

    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().name
    }

    /// Should use SMT solver for this mode?
    #[inline]
    pub const fn use_smt(&self) -> bool {
        self.meta().use_smt
    }

    /// Should use runtime checks?
    #[inline]
    pub const fn use_runtime(&self) -> bool {
        self.meta().use_runtime
    }
}

/// Link-Time Optimization mode
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LtoMode {
    /// ThinLTO - faster, good for incremental builds
    Thin,
    /// Full LTO - slower, maximum optimization
    Full,
}

/// Per-variant projection for [`LtoMode`] (the compiler-side LTO mode
/// — distinct from `verum_ast::attr::LtoMode` which has 3 variants
/// covering the `@lto(none|always|thin)` attribute surface).
#[derive(Debug, Clone, Copy)]
pub struct LtoModeMeta {
    pub name: &'static str,
}

impl LtoMode {
    pub const ALL: &'static [Self] = &[Self::Thin, Self::Full];

    pub const fn meta(self) -> LtoModeMeta {
        match self {
            Self::Thin => LtoModeMeta { name: "thin" },
            Self::Full => LtoModeMeta { name: "full" },
        }
    }

    /// Parse LTO mode from string (case-insensitive — preserved
    /// behaviour from the legacy implementation).
    pub fn from_str(s: &str) -> Option<Self> {
        let lowered = s.to_lowercase();
        for v in Self::ALL {
            if v.meta().name == lowered.as_str() {
                return Some(*v);
            }
        }
        None
    }

    /// Canonical lowercase name. Closes a drift defect: previously
    /// `from_str` was present but no symmetric `as_str` existed, so
    /// callers had no way to format an LtoMode back into its
    /// command-line form (e.g. for diagnostic output).
    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().name
    }
}

/// Output emission mode
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum EmitMode {
    /// Default: produce executable/library
    #[default]
    Binary,
    /// Emit assembly (.s)
    Assembly,
    /// Emit LLVM IR (.ll)
    LlvmIr,
    /// Emit LLVM bitcode (.bc)
    Bitcode,
    /// Emit object file only (.o)
    Object,
}

/// Per-variant projection for [`EmitMode`].
///
/// `is_terminal` distinguishes the modes that REPLACE the executable
/// as the final pipeline artifact (Assembly, Object — pipeline short-
/// circuits before linking) from the modes that emit *alongside* the
/// executable (LlvmIr, Bitcode). Pinned by
/// `emit_mode_terminal_modes_distinct_from_binary`.
#[derive(Debug, Clone, Copy)]
pub struct EmitModeMeta {
    pub name: &'static str,
    pub extension: &'static str,
    pub is_terminal: bool,
}

impl EmitMode {
    pub const ALL: &'static [Self] = &[
        Self::Binary,
        Self::Assembly,
        Self::LlvmIr,
        Self::Bitcode,
        Self::Object,
    ];

    pub const fn meta(self) -> EmitModeMeta {
        match self {
            Self::Binary => EmitModeMeta {
                name: "binary",
                extension: "",
                is_terminal: true,
            },
            Self::Assembly => EmitModeMeta {
                name: "asm",
                extension: "s",
                is_terminal: true,
            },
            Self::LlvmIr => EmitModeMeta {
                name: "llvm-ir",
                extension: "ll",
                is_terminal: false,
            },
            Self::Bitcode => EmitModeMeta {
                name: "bitcode",
                extension: "bc",
                is_terminal: false,
            },
            Self::Object => EmitModeMeta {
                name: "obj",
                extension: "o",
                is_terminal: true,
            },
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        for v in Self::ALL {
            if v.meta().name == s {
                return Some(*v);
            }
        }
        None
    }

    /// Canonical CLI / report name (`"binary"`, `"asm"`, `"llvm-ir"`,
    /// `"bitcode"`, `"obj"`) — what the `--emit` flag accepts.
    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().name
    }

    /// Conventional output-file extension (without the leading dot).
    /// Empty for `Binary` since the binary's extension is platform-
    /// derived (`""` on Unix, `"exe"` on Windows).
    #[inline]
    pub const fn extension(&self) -> &'static str {
        self.meta().extension
    }

    /// `true` when this emit mode REPLACES the executable as the
    /// pipeline's terminal artifact (Binary / Assembly / Object).
    /// `false` when this mode emits *alongside* a normal build
    /// (LlvmIr / Bitcode).
    #[inline]
    pub const fn is_terminal(&self) -> bool {
        self.meta().is_terminal
    }
}

/// Comprehensive compiler options
#[derive(Debug, Clone)]
pub struct CompilerOptions {
    // I/O Options
    /// Input source file
    pub input: PathBuf,

    /// Capture bounded CBGR error observations for this interpreter execution.
    /// Disabled by default; no implication of complete memory-safety coverage.
    pub runtime_diagnostics: bool,

    /// Baseline JIT permission for this session. An explicit choice takes
    /// precedence over `VERUM_BASELINE_JIT`, including `Some(JitPolicy::Disabled)`.
    /// With `None`, ordinary runs and REPL cells inherit the VM default.
    /// The instruction-counting test harness defaults to disabled.
    /// Permission alone does not imply a native transition.
    pub baseline_jit_policy: Option<JitPolicy>,

    /// Output file (binary/executable)
    pub output: PathBuf,

    // Verification Options
    /// Verification mode for refinement types
    pub verify_mode: VerifyMode,

    /// Strategy strictness for the verify live path (T0671):
    /// `Thorough`+ makes every loop's termination obligation
    /// mandatory; `Certified` adds the kernel recheck preamble.
    pub verify_strategy: VerifyStrategy,

    /// SMT solver timeout in seconds
    pub smt_timeout_secs: u64,

    /// SMT backend selection strategy. Drives which solver the refinement /
    /// contract verification path invokes: Z3 exclusively, CVC5 exclusively,
    /// automatic heuristic selection, portfolio (parallel), or capability
    /// routing. Defaults to `Z3` to preserve historical behaviour.
    #[cfg(feature = "smt-verification")]
    pub smt_solver: verum_smt::backend_switcher::BackendChoice,

    /// Total verification budget in seconds (None = unlimited)
    pub verification_budget_secs: Option<u64>,

    /// Per-function slow threshold in seconds (default: 5s)
    pub slow_verification_threshold_secs: u64,

    /// Show verification costs (P0 feature!)
    pub show_verification_costs: bool,

    /// Export verification results to JSON
    pub export_verification_json: bool,

    /// Path for JSON export
    pub verification_json_path: Option<PathBuf>,

    /// Enable verification profiling (detailed bottleneck analysis)
    pub profile_verification: bool,

    /// Enable per-obligation profiling granularity.
    ///
    /// When `true`, the verification profiler surfaces a per-
    /// obligation breakdown within each verified function instead
    /// of only the function-level aggregate. Obligations include
    /// preconditions, postconditions, refinement checks, loop
    /// invariants, termination measures, and structural-recursion
    /// conditions. Implies `profile_verification = true`.
    ///
    /// The human-readable report adds a "Slowest obligations"
    /// section sorted by wall-clock time; the JSON export carries
    /// the full per-obligation list under
    /// `per_obligation_timings`.
    ///
    /// Plumbed from the CLI flag `--profile-obligation`. See
    /// `docs/verification/performance.md §5`.
    pub profile_obligation: bool,

    /// URL of a distributed verification cache (e.g. `s3://bucket/path`,
    /// `redis://host:6379`, `file:///nfs/verify-cache`).
    ///
    /// When set, cache lookups and stores are routed through the configured
    /// backend in addition to the in-memory cache. Intended for CI/CD where
    /// multiple agents share proofs. The actual transport is owned by the
    /// verification cache layer; the option here is the CLI handle.
    pub distributed_cache_url: Option<String>,

    /// Trust policy applied to entries fetched from the distributed
    /// verification cache. Accepted values: `"all"` (no validation —
    /// trust everything; equivalent to `TrustLevel::None` on the
    /// underlying cache), `"signatures"` (require Ed25519 signature
    /// — the safe default), `"signatures_and_expiry"` (signature plus
    /// TTL freshness; the local `cache_ttl` enforces the expiry side
    /// since the underlying transport does not yet expose a separate
    /// expiry-aware variant). `None` falls back to `"signatures"`.
    /// Only consulted when `distributed_cache_url` is also set.
    /// Unknown / mistyped values fall back to `"signatures"` with a
    /// warning at consumption time so a typo never silently downgrades
    /// the trust stance to `All`.
    pub distributed_cache_trust: Option<String>,

    /// Enable per-theorem closure-hash incremental verification cache
    /// (`verum_verification::closure_cache`). When true, theorem
    /// proofs whose closure-hash is in the cache and whose cached
    /// verdict was Ok are skipped without invoking the SMT / kernel
    /// re-check. Cache root defaults to
    /// `<input.parent>/target/.verum_cache/closure-hashes/`; override
    /// via `closure_cache_root`.
    ///
    /// Cache key = blake3(verum_kernel::VVA_VERSION + signature +
    /// proof body + sorted+deduped @framework citations); kernel
    /// version drift invalidates ALL entries unconditionally.
    ///
    /// Off by default — opt-in via `verum verify --closure-cache`.
    pub closure_cache_enabled: bool,

    /// Override the closure-cache root directory. When `None`, the
    /// default location under `target/.verum_cache/` is used. Setting
    /// this to a fixed path is the standard way to share a cache
    /// across CI agents (e.g. `--closure-cache-root /nfs/verify/`).
    pub closure_cache_root: Option<std::path::PathBuf>,

    // Profiling Options (P0!)
    /// Enable CBGR memory profiling
    pub profile_memory: bool,

    /// Hot path threshold percentage (default 5%)
    pub hot_path_threshold: f64,

    // Optimization Options
    /// Explicit project profile, if the invocation selected one.
    pub build_profile: Option<BuildProfile>,

    /// Optimization level (0-3)
    pub optimization_level: u8,

    /// Enable link-time optimization
    pub lto: bool,

    /// LTO mode (thin/full) - more specific than lto bool
    pub lto_mode: Option<LtoMode>,

    // Linking Options
    /// Enable static linking (no runtime dependencies)
    pub static_link: bool,

    /// Strip all symbols from output binary
    pub strip_symbols: bool,

    /// Strip debug info only (keep function names)
    pub strip_debug: bool,

    /// Windows PE subsystem selection. `Some("CONSOLE")` (default
    /// when None) emits `/SUBSYSTEM:CONSOLE` so the loader allocates
    /// a console window for the resulting `.exe`; `Some("WINDOWS")`
    /// emits `/SUBSYSTEM:WINDOWS` so the loader skips console
    /// allocation (Win32 GUI app — required for desktop applications
    /// to avoid a console flash on launch).
    ///
    /// Ignored on non-Windows targets. Resolution order, highest
    /// precedence first:
    ///  1. CLI `--windows-subsystem={console|gui}` flag.
    ///  2. Source-level `@gui` / `@console` attribute on `fn main`.
    ///  3. Manifest `[build].windows_subsystem = "console" | "gui"`.
    ///  4. Default `Console`.
    ///
    /// The runtime helpers (`platform_ir.rs::emit_verum_os_write`)
    /// gracefully degrade under `Gui`: when `GetStdHandle(STD_OUTPUT_HANDLE)`
    /// returns `INVALID_HANDLE_VALUE` (no console available), the
    /// helper short-circuits to a no-op rather than blocking on
    /// `WriteFile`.
    pub windows_subsystem: Option<Text>,

    // Compilation Options
    /// Continue compilation after errors
    pub continue_on_error: bool,

    /// Check only (no code generation)
    pub check_only: bool,

    // Output Options
    /// Output format for diagnostics
    pub output_format: OutputFormat,

    /// Output emission mode.
    pub emit_mode: EmitMode,

    /// Explicit terminal artifact path for assembly or object emission.
    /// Distinct from `output` so callers can preserve their executable.
    pub emit_output: Option<PathBuf>,

    /// Emit intermediate representations
    pub emit_ir: bool,

    /// Emit AST in JSON format
    pub emit_ast: bool,

    /// Emit type information
    pub emit_types: bool,

    /// Emit VBC bytecode dump (human-readable disassembly)
    pub emit_vbc: bool,

    // Performance Options
    /// Number of threads for parallel compilation
    pub num_threads: usize,

    /// Enable incremental compilation
    pub incremental: bool,

    // Coverage Options
    /// Enable code coverage instrumentation.
    /// When true, the compiler inserts function-level counters and
    /// emits a coverage report after test execution.
    pub coverage: bool,

    // Debug Options
    /// Include debug information
    pub debug_info: bool,

    /// Verbose output level
    pub verbose: u8,

    // Target Platform Options (for @cfg evaluation)
    /// Target triple (e.g., "x86_64-unknown-linux-gnu")
    /// If None, uses the host target
    pub target_triple: Option<Text>,

    /// LLVM CPU from `--target-cpu` or `[llvm].target_cpu`. Unspecified
    /// explicit targets use LLVM defaults, never the compiler host CPU.
    pub target_cpu: Option<Text>,

    /// LLVM switches from `--target-features` or `[llvm].target_features`,
    /// such as `+m,+c`. Host features apply only to a native host CPU.
    pub target_features: Option<Text>,

    /// Enabled cfg features (e.g., ["test", "feature_x"])
    pub cfg_features: List<Text>,

    /// Custom cfg key-value pairs (e.g., {"profile": "release"})
    pub cfg_custom: List<(Text, Text)>,

    /// Enable test mode (sets `test` cfg flag)
    pub test_mode: bool,

    /// Manifest-side override for the `debug_assertions` cfg flag.
    ///
    /// When `Some(b)`, the session's `TargetConfig.debug_assertions`
    /// is forced to `b` regardless of `optimization_level`. When
    /// `None`, the auto-derive `optimization_level == 0` rule wins.
    ///
    /// Carries the user's `[profile.<name>].debug_assertions` setting
    /// from `Verum.toml` through the build path; pre-fix the manifest
    /// value was tracing-only at `commands/build.rs`, so writing
    /// `[profile.dev].debug_assertions = false` (turn the flag OFF
    /// despite opt-level=0) had no observable effect — every
    /// `@cfg(debug_assertions)` gate evaluated as if the auto-derive
    /// were authoritative.
    pub debug_assertions_override: Option<bool>,

    // Lint Options
    /// Lint configuration for intrinsic diagnostics and warnings
    pub lint_config: LintConfig,

    // Gradual Verification Options (verum_verification integration)
    /// Enable bounds check elimination (removes proven-safe array bounds checks)
    pub enable_bounds_elimination: bool,

    /// Enable CBGR elimination (promotes &T to &checked T when safe)
    pub enable_cbgr_elimination: bool,

    /// Emit proof certificates (Coq, Lean, Dedukti formats)
    pub emit_proof_certificate: bool,

    /// Proof certificate format (coq, lean, dedukti)
    pub proof_certificate_format: Option<Text>,

    /// Path for proof certificate output
    pub proof_certificate_path: Option<PathBuf>,

    // GPU Kernel Detection
    /// Set to true when the AST scanner detects `@device(gpu)` or `@device(GPU)`
    /// attributes on any function. When true, the GPU compilation path (VBC -> MLIR)
    /// is automatically invoked alongside CPU compilation, without requiring
    /// an explicit `--gpu` flag.
    pub has_gpu_kernels: bool,

    // V-LLSI Profile Configuration
    /// Language profile for compilation.
    ///
    /// - **Application**: Safe, productive development (default). VBC-interpretable.
    /// - **Systems**: Performance-critical, optional unsafe. NOT VBC-interpretable.
    /// - **Research**: Experimental features. VBC-interpretable.
    ///
    /// V-LLSI (Verum Language Structured Interpretation) architecture defines
    /// three progressive profiles: Application (safe, VBC-interpretable),
    /// Systems (performance-critical, AOT-only, enables raw pointers/inline asm),
    /// Research (experimental features like dependent types, VBC-interpretable).
    pub profile: Profile,

    /// Unified language-feature flags (types, runtime, codegen, meta,
    /// protocols, context, safety, test, debug). Populated by the CLI
    /// from the merged manifest (`verum.toml` + overrides) and validated
    /// once before the pipeline runs. Compiler phases read individual
    /// flags instead of re-loading configuration.
    pub language_features: LanguageFeatures,

    /// External cancellation flag for cooperative abort of VBC interpretation.
    ///
    /// When set to `true`, the VBC interpreter's dispatch loop will return
    /// `InstructionLimitExceeded` at the next check point (~every 1024 instructions).
    /// Used by the test runner to cancel timed-out tests.
    pub cancel_flag: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,

    /// Script-mode entry-point flag.
    ///
    /// When `true`, the entry source identified by [`Self::input`] is parsed
    /// in **script mode** — top-level statements (let, expression-stmts,
    /// defer / errdefer / provide) are accepted alongside regular items and
    /// are folded into a synthesised `__verum_script_main` wrapper. The
    /// resulting module is tagged with `@![__verum_kind("script")]` so the
    /// entry-detection pass picks the wrapper as the program entry instead
    /// of requiring an explicit `fn main()`.
    ///
    /// Independently of this flag, **any** source whose first bytes are a
    /// `#!` shebang (BOM-tolerant) is auto-detected as a script and parsed
    /// in script mode regardless of CLI invocation form. The flag covers
    /// the case where the user invokes `verum hello.vr` (or `verum -e …`,
    /// stdin) on a source that has no shebang but should still be treated
    /// as a single-file script.
    ///
    /// Only the entry source — the file matching [`Self::input`] — is
    /// affected by this flag. Stdlib modules and imported user modules are
    /// always parsed in library mode (the shebang prefix check still applies
    /// per-file, but stdlib files never carry one).
    pub script_mode: bool,
}

impl Default for CompilerOptions {
    fn default() -> Self {
        Self {
            input: PathBuf::new(),
            runtime_diagnostics: false,
            baseline_jit_policy: None,
            output: PathBuf::new(),
            verify_mode: VerifyMode::default(),
            verify_strategy: VerifyStrategy::default(),
            smt_timeout_secs: 30,
            #[cfg(feature = "smt-verification")]
            smt_solver: verum_smt::backend_switcher::BackendChoice::Auto,
            verification_budget_secs: None,
            slow_verification_threshold_secs: 5,
            show_verification_costs: false,
            export_verification_json: false,
            verification_json_path: None,
            profile_verification: false,
            profile_obligation: false,
            distributed_cache_url: None,
            distributed_cache_trust: None,
            closure_cache_enabled: false,
            closure_cache_root: None,
            profile_memory: false,
            hot_path_threshold: 5.0,
            build_profile: None,
            optimization_level: 0,
            lto: false,
            lto_mode: None,
            static_link: false,
            strip_symbols: false,
            strip_debug: false,
            windows_subsystem: None,
            continue_on_error: false,
            check_only: false,
            output_format: OutputFormat::default(),
            emit_mode: EmitMode::default(),
            emit_output: None,
            emit_ir: false,
            emit_ast: false,
            emit_types: false,
            emit_vbc: false,
            num_threads: num_cpus(),
            incremental: false,
            coverage: false,
            debug_info: true,
            verbose: 0,
            target_triple: None,
            target_cpu: None,
            target_features: None,
            cfg_features: List::new(),
            cfg_custom: List::new(),
            test_mode: false,
            debug_assertions_override: None,
            lint_config: LintConfig::default(),
            // Gradual verification defaults
            enable_bounds_elimination: true, // Enable by default for performance
            enable_cbgr_elimination: true,   // Enable by default for memory safety
            emit_proof_certificate: false,
            proof_certificate_format: None,
            proof_certificate_path: None,
            // GPU kernel detection (auto-detected from AST)
            has_gpu_kernels: false,
            // V-LLSI profile: Default is Application
            profile: Profile::Application,
            language_features: LanguageFeatures::default(),
            cancel_flag: None,
            script_mode: false,
        }
    }
}

impl CompilerOptions {
    /// Create new compiler options with required fields
    pub fn new(input: PathBuf, output: PathBuf) -> Self {
        Self {
            input,
            output,
            ..Default::default()
        }
    }

    /// Builder: Set verification mode
    pub fn with_verify_mode(mut self, mode: VerifyMode) -> Self {
        self.verify_mode = mode;
        self
    }

    /// Builder: Enable verification cost reporting
    pub fn with_verification_costs(mut self, show: bool) -> Self {
        self.show_verification_costs = show;
        self
    }

    /// Builder: Enable verification profiling
    pub fn with_verification_profiling(mut self, enable: bool) -> Self {
        self.profile_verification = enable;
        self
    }

    /// Builder: Enable CBGR profiling
    pub fn with_memory_profiling(mut self, enable: bool) -> Self {
        self.profile_memory = enable;
        self
    }

    /// Builder: Set optimization level
    pub fn with_optimization(mut self, level: u8) -> Self {
        self.optimization_level = level.min(3);
        self
    }

    /// Builder: Set LTO mode
    pub fn with_lto(mut self, mode: LtoMode) -> Self {
        self.lto = true;
        self.lto_mode = Some(mode);
        self
    }

    /// Builder: Enable static linking
    pub fn with_static_link(mut self, enable: bool) -> Self {
        self.static_link = enable;
        self
    }

    /// Builder: Strip symbols from binary
    pub fn with_strip_symbols(mut self, enable: bool) -> Self {
        self.strip_symbols = enable;
        self
    }

    /// Builder: Strip debug info only
    pub fn with_strip_debug(mut self, enable: bool) -> Self {
        self.strip_debug = enable;
        self
    }

    /// Builder: Set emit mode
    pub fn with_emit_mode(mut self, mode: EmitMode) -> Self {
        self.emit_mode = mode;
        self
    }

    /// Builder: Set output format
    pub fn with_output_format(mut self, format: OutputFormat) -> Self {
        self.output_format = format;
        self
    }

    /// Is this a debug build?
    pub fn is_debug(&self) -> bool {
        self.optimization_level == 0
    }

    /// Is this a release build?
    pub fn is_release(&self) -> bool {
        self.optimization_level >= 2
    }

    /// Should emit colored output?
    pub fn use_color(&self) -> bool {
        use is_terminal::IsTerminal;
        matches!(self.output_format, OutputFormat::Human) && std::io::stdout().is_terminal()
    }

    /// Builder: Set target triple
    pub fn with_target(mut self, target: impl Into<Text>) -> Self {
        self.target_triple = Some(target.into());
        self
    }

    /// Builder: Add a cfg feature flag
    pub fn with_cfg_feature(mut self, feature: impl Into<Text>) -> Self {
        self.cfg_features.push(feature.into());
        self
    }

    /// Builder: Add multiple cfg features
    pub fn with_cfg_features(
        mut self,
        features: impl IntoIterator<Item = impl Into<Text>>,
    ) -> Self {
        for f in features {
            self.cfg_features.push(f.into());
        }
        self
    }

    /// Builder: Add a custom cfg key-value pair
    pub fn with_cfg_custom(mut self, key: impl Into<Text>, value: impl Into<Text>) -> Self {
        self.cfg_custom.push((key.into(), value.into()));
        self
    }

    /// Builder: Enable test mode
    pub fn with_test_mode(mut self, enabled: bool) -> Self {
        self.test_mode = enabled;
        self
    }

    /// Builder: Enable script mode for the entry source.
    ///
    /// When enabled, the entry file referenced by [`Self::input`] is parsed
    /// with top-level statements allowed; the parser folds them into a
    /// synthesised `__verum_script_main` wrapper that the entry-detection
    /// phase uses as the program entry. Sources beginning with a `#!`
    /// shebang are auto-detected as scripts independently of this flag.
    /// See the field documentation on [`Self::script_mode`].
    pub fn with_script_mode(mut self, enabled: bool) -> Self {
        self.script_mode = enabled;
        self
    }

    /// Builder: Set lint configuration
    pub fn with_lint_config(mut self, config: LintConfig) -> Self {
        self.lint_config = config;
        self
    }

    /// Check if no_alloc constraint is enabled (from cfg flags)
    pub fn is_no_alloc(&self) -> bool {
        self.cfg_features.iter().any(|f| f.as_str() == "no_alloc")
    }

    /// Check if no_std constraint is enabled (from cfg flags)
    pub fn is_no_std(&self) -> bool {
        self.cfg_features.iter().any(|f| f.as_str() == "no_std")
    }

    /// Check if embedded mode is enabled (from cfg flags)
    pub fn is_embedded(&self) -> bool {
        self.cfg_features.iter().any(|f| f.as_str() == "embedded")
    }

    /// Check if CBGR static-only mode is enabled
    pub fn is_cbgr_static_only(&self) -> bool {
        self.cfg_features
            .iter()
            .any(|f| f.as_str() == "cbgr_static_only")
    }

    /// Check if GPU is disabled
    pub fn is_no_gpu(&self) -> bool {
        self.cfg_features.iter().any(|f| f.as_str() == "no_gpu")
    }

    /// Convert compiler options to target profile for dependency analysis
    pub fn to_target_profile(&self) -> crate::phases::dependency_analysis::TargetProfile {
        use crate::phases::dependency_analysis::TargetProfile;

        let embedded = self.is_embedded();
        TargetProfile {
            name: self
                .target_triple
                .clone()
                .unwrap_or_else(|| "default".into()),
            no_alloc: self.is_no_alloc() || embedded,
            no_std: self.is_no_std() || embedded,
            embedded,
            cbgr_static_only: self.is_cbgr_static_only() || embedded,
            no_gpu: self.is_no_gpu() || embedded,
        }
    }

    /// Builder: Enable strict intrinsics mode (missing intrinsics become errors)
    pub fn with_strict_intrinsics(mut self, enable: bool) -> Self {
        self.lint_config.strict_intrinsics = enable;
        self
    }

    /// Builder: Treat all warnings as errors
    pub fn with_deny_warnings(mut self, enable: bool) -> Self {
        self.lint_config.deny_warnings = enable;
        self
    }

    // Gradual Verification Builders (verum_verification integration)

    /// Builder: Enable bounds check elimination
    ///
    /// When enabled, the verifier uses SMT to prove array accesses are within bounds,
    /// eliminating unnecessary runtime bounds checks in generated code.
    pub fn with_bounds_elimination(mut self, enable: bool) -> Self {
        self.enable_bounds_elimination = enable;
        self
    }

    /// Builder: Enable CBGR elimination
    ///
    /// When enabled, escape analysis promotes `&T` references to `&checked T`
    /// when the verifier can prove the reference doesn't escape its scope.
    pub fn with_cbgr_elimination(mut self, enable: bool) -> Self {
        self.enable_cbgr_elimination = enable;
        self
    }

    /// Builder: Enable proof certificate generation
    ///
    /// When enabled, generates machine-verifiable proof certificates in the
    /// specified format (Coq, Lean, or Dedukti).
    pub fn with_proof_certificate(mut self, enable: bool) -> Self {
        self.emit_proof_certificate = enable;
        self
    }

    /// Builder: Set proof certificate format
    pub fn with_proof_certificate_format(mut self, format: impl Into<Text>) -> Self {
        self.proof_certificate_format = Some(format.into());
        self
    }

    /// Builder: Set proof certificate output path
    pub fn with_proof_certificate_path(mut self, path: PathBuf) -> Self {
        self.proof_certificate_path = Some(path);
        self
    }

    // V-LLSI Profile Builders

    /// Builder: Set language profile.
    ///
    /// - **Application**: Safe, productive development (default). VBC-interpretable.
    /// - **Systems**: Performance-critical, optional unsafe. NOT VBC-interpretable.
    /// - **Research**: Experimental features. VBC-interpretable.
    ///
    /// V-LLSI architecture: Application (safe, VBC-interpretable), Systems
    /// (performance-critical, AOT-only), Research (experimental, VBC-interpretable).
    pub fn with_profile(mut self, profile: Profile) -> Self {
        self.profile = profile;
        self
    }

    /// Builder: Set Systems profile for low-level programming.
    ///
    /// Systems profile enables raw pointers, inline assembly, and no-libc linking.
    /// Systems profile code is NOT VBC-interpretable - AOT compilation required.
    pub fn with_systems_profile(mut self) -> Self {
        self.profile = Profile::Systems;
        self
    }

    /// Builder: Set Research profile for experimental features.
    ///
    /// Research profile enables dependent types, formal proofs, and linear types.
    /// Research profile code IS VBC-interpretable.
    pub fn with_research_profile(mut self) -> Self {
        self.profile = Profile::Research;
        self
    }

    /// Check if the current profile is VBC-interpretable.
    ///
    /// Systems profile is NOT interpretable (AOT only).
    pub fn is_vbc_interpretable(&self) -> bool {
        self.profile.is_vbc_interpretable()
    }
}

/// Get number of CPUs for parallel compilation
fn num_cpus() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
}

#[cfg(test)]
mod emit_mode_tests {
    use super::*;

    #[test]
    fn emit_mode_default_is_binary() {
        // Pin: the default emission mode produces an executable / linked
        // binary. Anything else is opt-in via the CLI's `--emit` flag.
        assert_eq!(EmitMode::default(), EmitMode::Binary);
    }

    #[test]
    fn emit_mode_variants_are_exhaustive() {
        // Pin: the EmitMode variant set is the contract surface that
        // build.rs:218-224 dispatches over and pipeline.rs gates on.
        // A refactor that drops one of these silently re-enables the
        // pre-fix "set the field but ignore it" inert-defense behaviour.
        // Each variant must round-trip through `with_emit_mode` so the
        // builder API stays in lockstep with the enum.
        for mode in [
            EmitMode::Binary,
            EmitMode::Assembly,
            EmitMode::LlvmIr,
            EmitMode::Bitcode,
            EmitMode::Object,
        ] {
            let opts = CompilerOptions::default().with_emit_mode(mode);
            assert_eq!(opts.emit_mode, mode);
        }
    }

    #[test]
    fn target_cpu_and_features_default_to_none() {
        // Pin: AOT pipeline relies on `None` to mean "fall back to
        // host detection". Defaulting to `Some("native")` or the
        // empty string would silently change the WASM-cross-build
        // path (which gets `"generic"` / `""` only when the override
        // is `None`).
        let opts = CompilerOptions::default();
        assert!(opts.target_cpu.is_none());
        assert!(opts.target_features.is_none());
    }

    #[test]
    fn target_cpu_and_features_round_trip() {
        // Pin: the field-shape contract — the build CLI populates
        // these from `manifest.llvm.{target_cpu, target_features}`,
        // and the AOT pipeline reads them back out via
        // `opts.target_cpu.as_ref().map(|t| t.as_str())`. A refactor
        // that drops or renames the fields silently re-enables the
        // pre-fix "manifest knob does nothing" inertness.
        let mut opts = CompilerOptions::default();
        opts.target_cpu = Some("znver3".into());
        opts.target_features = Some("+avx2,+fma".into());
        assert_eq!(opts.target_cpu.as_ref().map(|t| t.as_str()), Some("znver3"));
        assert_eq!(
            opts.target_features.as_ref().map(|t| t.as_str()),
            Some("+avx2,+fma")
        );
    }

    #[test]
    fn emit_mode_terminal_modes_distinct_from_binary() {
        // Pin: Assembly and Object are terminal modes that REPLACE the
        // executable as the final artifact (pipeline short-circuits before
        // linking). LlvmIr and Bitcode are additive — they emit alongside
        // the executable. This contract test pins the variant identity so
        // a later "merge LlvmIr/Bitcode into Assembly" simplification
        // doesn't accidentally collapse the additive vs terminal split.
        assert_ne!(EmitMode::Assembly, EmitMode::Binary);
        assert_ne!(EmitMode::Object, EmitMode::Binary);
        assert_ne!(EmitMode::Assembly, EmitMode::Object);
        assert_ne!(EmitMode::LlvmIr, EmitMode::Assembly);
        assert_ne!(EmitMode::Bitcode, EmitMode::Object);
    }

    // -------------------------------------------------------------------
    // meta() consolidation drift pins for the four enums in this file.
    //
    // Each pin closes one of these failure modes:
    //   * Round-trip drift: from_str(x.as_str()) != Some(x).
    //   * Variant coverage drift: a new variant lands without the
    //     parallel meta() arm — caught by ALL.len() pins.
    //   * Classification drift: use_smt / use_runtime / is_terminal
    //     would silently disagree with their reference matches!.
    // -------------------------------------------------------------------

    fn round_trip_unique<T, const N: usize>(
        kind: &str,
        all: [T; N],
        as_str: impl Fn(&T) -> &'static str,
        from_str: impl Fn(&str) -> Option<T>,
    ) where
        T: std::fmt::Debug + Copy + PartialEq,
    {
        for v in all.iter() {
            let s = as_str(v);
            assert_eq!(
                from_str(s),
                Some(*v),
                "{}: round-trip drift on {:?}",
                kind,
                v
            );
        }
        let mut seen: Vec<&'static str> = Vec::new();
        for v in all.iter() {
            let s = as_str(v);
            assert!(
                !seen.contains(&s),
                "{}: duplicate canonical name '{}'",
                kind,
                s
            );
            seen.push(s);
        }
        assert_eq!(seen.len(), N, "{}: ALL count mismatch", kind);
        assert!(
            from_str("__not_a_variant_string__").is_none(),
            "{}: from_str accepted a bogus name",
            kind
        );
    }

    #[test]
    fn output_format_round_trip_unique() {
        round_trip_unique(
            "OutputFormat",
            [OutputFormat::Human, OutputFormat::Json],
            |v| v.as_str(),
            OutputFormat::from_str,
        );
        assert_eq!(OutputFormat::ALL.len(), 2);
        // Default is Human (preserve historical CLI behaviour).
        assert_eq!(OutputFormat::default(), OutputFormat::Human);
    }

    #[test]
    fn verify_mode_round_trip_unique_and_classification() {
        round_trip_unique(
            "VerifyMode",
            [VerifyMode::Runtime, VerifyMode::Proof, VerifyMode::Auto],
            |v| v.as_str(),
            VerifyMode::from_str,
        );
        assert_eq!(VerifyMode::ALL.len(), 3);
        // use_smt / use_runtime classification — meta-derived
        // projections agree with hand-written reference matches!.
        for v in VerifyMode::ALL {
            let expected_smt =
                matches!(v, VerifyMode::Proof | VerifyMode::Auto);
            let expected_runtime =
                matches!(v, VerifyMode::Runtime | VerifyMode::Auto);
            assert_eq!(v.use_smt(), expected_smt, "VerifyMode::{:?}: use_smt", v);
            assert_eq!(
                v.use_runtime(),
                expected_runtime,
                "VerifyMode::{:?}: use_runtime",
                v
            );
            // Cross-cutting: Auto is the only mode with both true;
            // Runtime is the only one with use_runtime && !use_smt;
            // Proof is the only one with use_smt && !use_runtime.
            match v {
                VerifyMode::Runtime => {
                    assert!(v.use_runtime() && !v.use_smt())
                }
                VerifyMode::Proof => {
                    assert!(v.use_smt() && !v.use_runtime())
                }
                VerifyMode::Auto => {
                    assert!(v.use_smt() && v.use_runtime())
                }
            }
        }
        // Default is Auto (the safe-but-fast heuristic).
        assert_eq!(VerifyMode::default(), VerifyMode::Auto);
    }

    #[test]
    fn lto_mode_round_trip_unique_case_insensitive() {
        round_trip_unique(
            "LtoMode",
            [LtoMode::Thin, LtoMode::Full],
            |v| v.as_str(),
            LtoMode::from_str,
        );
        assert_eq!(LtoMode::ALL.len(), 2);
        // Case-insensitivity preserved from the legacy impl.
        assert_eq!(LtoMode::from_str("THIN"), Some(LtoMode::Thin));
        assert_eq!(LtoMode::from_str("Full"), Some(LtoMode::Full));
    }

    #[test]
    fn emit_mode_round_trip_unique_and_terminal_classification() {
        round_trip_unique(
            "EmitMode",
            [
                EmitMode::Binary,
                EmitMode::Assembly,
                EmitMode::LlvmIr,
                EmitMode::Bitcode,
                EmitMode::Object,
            ],
            |v| v.as_str(),
            EmitMode::from_str,
        );
        assert_eq!(EmitMode::ALL.len(), 5);

        // Terminal classification — meta-derived projections agree
        // with the legacy "Assembly/Object replace executable;
        // LlvmIr/Bitcode emit alongside" pin above.
        for v in EmitMode::ALL {
            let expected_terminal = matches!(
                v,
                EmitMode::Binary | EmitMode::Assembly | EmitMode::Object
            );
            assert_eq!(
                v.is_terminal(),
                expected_terminal,
                "EmitMode::{:?}: is_terminal drift",
                v
            );
        }
        // Exactly 3 terminal modes (Binary/Assembly/Object) and 2
        // additive modes (LlvmIr/Bitcode).
        assert_eq!(
            EmitMode::ALL.iter().filter(|v| v.is_terminal()).count(),
            3
        );
        assert_eq!(
            EmitMode::ALL.iter().filter(|v| !v.is_terminal()).count(),
            2
        );

        // Extension spot-pins. Binary's extension is the empty string
        // because the actual binary extension is platform-derived
        // (`""` on Unix, `"exe"` on Windows) — encoding it here would
        // tie this enum to a target.
        assert_eq!(EmitMode::Binary.extension(), "");
        assert_eq!(EmitMode::Assembly.extension(), "s");
        assert_eq!(EmitMode::LlvmIr.extension(), "ll");
        assert_eq!(EmitMode::Bitcode.extension(), "bc");
        assert_eq!(EmitMode::Object.extension(), "o");
    }
}
