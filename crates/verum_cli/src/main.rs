#![allow(clippy::all)]
#![allow(clippy::pedantic)]
#![allow(dead_code)]
#![allow(unexpected_cfgs)]
#![allow(unused_imports)]

// Force LLVM static libraries to be available at link time.
// On MSVC, transitive static lib dependencies are resolved in single-pass
// order — this direct reference ensures symbols remain available.
#[cfg(feature = "embedded-aot")]
extern crate verum_llvm_sys;

// Main entry point for the Verum language compiler

/// A compile that runs away takes the developer's machine with it:
/// `ulimit -v` does not work on macOS, so nothing outside the process
/// will stop it. The ceiling is generous enough that no ordinary build
/// can reach it, and a build that does gets a message naming its own
/// size instead of a frozen desktop. See `verum_common::memory_budget`.
#[global_allocator]
static ALLOC: verum_common::memory_budget::BudgetedAllocator =
    verum_common::memory_budget::BudgetedAllocator::new();

use clap::{CommandFactory, Parser, Subcommand};
use colored::Colorize;
use std::path::PathBuf;
use std::process;
use verum_common::{List, Text};

mod build_identity;
mod cache;
mod cog;
mod cog_manager;
mod commands;
mod config;
mod error;
mod feature_overrides;
mod native_worker;
mod verify_worker;
pub mod registry;
mod runtime_diagnostics;
mod script;
mod templates;
mod tier;
mod ui;

#[cfg(test)]
#[path = "../tests/fixtures/deferred_commands.rs"]
mod deferred_commands;

#[cfg(test)]
#[path = "../tests/fixtures/test_worker_commands.rs"]
mod test_worker_commands;

use commands::developer::{DeveloperTool, PinnedRuntime};
use error::{CliError, Result};

/// Only the public launcher can identify the current process as the runtime.
fn current_runtime() -> Result<PinnedRuntime> {
    // A launcher symlink may be retargeted during a long Studio session.
    let path = std::env::current_exe()?.canonicalize()?;
    Ok(PinnedRuntime::from_absolute(path)?)
}

#[derive(Parser)]
#[clap(
    name = "verum",
    version = env!("CARGO_PKG_VERSION"),
    about = "The Verum language compiler \u{2014} semantic honesty, cost transparency, zero-cost safety",
    // Industrial-grade help layout:
    //   * `term-width = 0` lets clap auto-detect the terminal width and use it
    //     in full, instead of capping at 100 cols (the default).  Long
    //     descriptions then wrap to the actual screen width without bleeding
    //     into the command-name column.
    //   * `max-term-width = 110` caps the description column on very wide
    //     screens so the description line doesn't run beyond a reading-
    //     comfortable width.
    //   * `disable-help-subcommand = true` hides the noisy auto-generated
    //     `help` subcommand from the catalogue (still reachable via
    //     `verum --help` and `verum <cmd> --help`).
    term_width = 0,
    max_term_width = 110,
    disable_help_subcommand = true,
    help_template = "\
{about-with-newline}
{usage-heading} {usage}

{all-args}{after-help}",
    after_help = "\
QUICK START
    verum new my_project --profile application   Create a new project
    verum build                                  Build the current project
    verum run                                    Build and run the current project
    verum run file.vr                            Run a single file (interpreter by default)
    verum run --interp file.vr                   Run via interpreter
    verum check file.vr                          Type-check without building
    verum studio .                              Open the graphical workspace

COMMANDS BY GROUP
    Project           new   init   clean   deps   tree   workspace   package   config
    Build & Run       build   run   check   test   bench   watch   profile
    Code Quality      fmt   lint   analyze   doc   audit
    Verification      verify   check-proof   elaborate-proof   proof-draft
                      proof-repair   proof-repl   llm-tactic   tactic
                      cert-replay   cache-closure   cubical   smt-info   smt-stats
    Interop           export   export-proofs   extract   import   foreign-import   doc-render
    Cog Distribution  cog   cog-registry   stdlib   vbc-version
    Diagnostics       doctor   diagnose   cache   info   version   explain   arch   benchmark
    Interactive/IDE   studio   repl   lsp   dap   hooks   completions

Run `verum <COMMAND> --help` for detailed help on any command.
"
)]
struct Cli {
    #[clap(subcommand)]
    command: Option<Commands>,

    /// Enable verbose output
    #[clap(short, long, global = true)]
    verbose: bool,

    /// Suppress non-essential output
    #[clap(short, long, global = true)]
    quiet: bool,

    /// Colour mode: auto / always / never
    #[clap(long, global = true, default_value = "auto", value_name = "MODE")]
    color: Text,

    /// Print the verification-architecture version stamp and exit
    ///
    /// The kernel constant `verum_kernel::VVA_VERSION` is the single source
    /// of truth — bump on every kernel-rule acceptance.
    #[clap(long = "vva-version")]
    vva_version: bool,
}

// Register the names and help text eagerly for script detection, then
// let clap build the arguments of the selected command during parsing.
#[derive(Subcommand)]
#[command(defer = true)]
enum Commands {

    /// Create a new Verum project
    #[command(display_order = 0)]
    New {
 /// Project name (used as directory name and cog name)
        name: String,

 /// Language profile controlling available features
        #[clap(
            short, long,
            value_name = "PROFILE",
            value_parser = ["application", "systems", "research"],
        )]
        profile: Option<String>,

 /// Project template to scaffold
        #[clap(
            short, long,
            default_value = "binary",
            value_parser = ["binary", "library", "web-api", "cli-app"],
        )]
        template: String,

 /// Create a library project (shorthand for --template library)
        #[clap(long)]
        lib: bool,

 /// Version control system to initialize
        #[clap(
            long,
            default_value = "git",
            value_parser = ["git", "none"],
        )]
        vcs: String,

 /// Create project at a custom path instead of ./<name>
        #[clap(long, value_name = "DIR")]
        path: Option<String>,
    },

    /// Initialise a Verum project in the current directory
    #[command(display_order = 1)]
    Init {
 /// Language profile controlling available features (required)
        #[clap(
            short, long,
            value_name = "PROFILE",
            required = true,
            value_parser = ["application", "systems", "research"],
        )]
        profile: String,

 /// Project template to scaffold
        #[clap(
            short, long,
            default_value = "binary",
            value_parser = ["binary", "library", "web-api", "cli-app"],
        )]
        template: String,

 /// Create a library project (shorthand for --template library)
        #[clap(long)]
        lib: bool,

 /// Overwrite existing verum.toml
        #[clap(long)]
        force: bool,

 /// Override project name (default: current directory name)
        #[clap(long, value_name = "NAME")]
        name: Option<String>,
    },

    /// Build the project (AOT compilation)
    #[command(display_order = 100)]
    Build {
 /// Optional path to project directory or .vr file
        #[clap(value_name = "PATH")]
        path: Option<Text>,
        #[clap(long, value_name = "NAME")]
        profile: Option<Text>,
 /// Reference mode: managed (~15ns), checked (0ns), mixed (smart)
        #[clap(
            long,
            value_name = "MODE",
            help = "Reference mode: managed|checked|mixed"
        )]
        refs: Option<Text>,
 /// Verification strategy controlling formal-verification behavior.
 ///
 /// Semantic strategies (backend-agnostic):
 /// runtime — runtime assertion only (no formal proof)
 /// static — type-level check only
 /// formal — balanced default (compiler picks best technique)
 /// fast — prefer speed over completeness
 /// thorough — maximum completeness (parallel strategies)
 /// certified — produce exportable proof certificate
 /// synthesize — synthesis problem (generate term from spec)
 ///
 /// Legacy values "none", "proof" are aliases for "runtime" and "formal".
        #[clap(
            long,
            value_name = "STRATEGY",
            help = "Verification strategy: runtime|static|formal|fast|thorough|certified|synthesize"
        )]
        verify: Option<Text>,

 /// Print SMT routing statistics after compilation.
        #[clap(long, help = "Show SMT solver routing telemetry after build")]
        smt_stats: bool,
        #[clap(short, long)]
        release: bool,
        /// LLVM target triple, e.g. thumbv7em-none-eabi or riscv32-unknown-elf.
        #[clap(long, value_name = "TRIPLE")]
        target: Option<Text>,
        /// LLVM CPU for the selected target, e.g. cortex-m4 or atmega328p.
        #[clap(long, value_name = "CPU")]
        target_cpu: Option<Text>,
        /// Comma-separated LLVM feature switches, e.g. --target-features=+m,+c.
        #[clap(long, value_name = "FEATURES", allow_hyphen_values = true)]
        target_features: Option<Text>,
        #[clap(short, long)]
        jobs: Option<usize>,
        #[clap(long)]
        keep_temps: bool,
        #[clap(long)]
        all_features: bool,
        #[clap(long)]
        no_default_features: bool,
        #[clap(long)]
        features: Option<Text>,
        #[clap(long)]
        timings: bool,

 // Advanced linking options
 /// Enable Link-Time Optimization: thin (fast) or full (slower, better)
        #[clap(long, value_name = "MODE", help = "LTO mode: thin|full")]
        lto: Option<Text>,

 /// Enable static linking (no runtime dependencies)
        #[clap(long, help = "Static linking for portable binary")]
        static_link: bool,

 /// Strip all symbols from output binary
        #[clap(long, help = "Strip symbols for smaller binary")]
        strip: bool,

 /// Strip debug info only (keep function names)
        #[clap(long, help = "Strip debug info only")]
        strip_debug: bool,

 /// Output assembly instead of binary
        #[clap(long, group = "terminal_emit", help = "Emit assembly (.s) file")]
        emit_asm: bool,

        /// Emit a relocatable object (.o) without startup code or linking.
        #[clap(
            long, group = "terminal_emit",
            conflicts_with_all = ["emit_asm", "emit_llvm", "emit_bc", "emit_vbc"]
        )]
        emit_obj: bool,

        /// Destination for --emit-obj or --emit-asm.
        #[clap(short = 'o', long, value_name = "FILE", requires = "terminal_emit")]
        output: Option<PathBuf>,

 /// Output LLVM IR instead of binary
        #[clap(long, help = "Emit LLVM IR (.ll) file")]
        emit_llvm: bool,

 /// Output LLVM bitcode for LTO
        #[clap(long, help = "Emit LLVM bitcode (.bc) file")]
        emit_bc: bool,

 /// Emit type metadata (.vtyp) file for separate compilation
        #[clap(long, help = "Emit type metadata (.vtyp) file")]
        emit_types: bool,

 /// Emit VBC bytecode dump (human-readable disassembly)
        #[clap(long, help = "Emit VBC bytecode dump (.vbc.txt)")]
        emit_vbc: bool,

 /// Windows PE subsystem. `console` (default) produces a
 /// standard CLI app that allocates a console window when
 /// launched. `gui` produces a Win32 GUI app — no console
 /// flashes on launch, suitable for desktop applications.
 /// Ignored on non-Windows targets. Overrides the manifest
 /// `[build].windows_subsystem` setting if present.
        #[clap(
            long,
            value_name = "MODE",
            help = "Windows subsystem: console|gui (Windows targets only)"
        )]
        windows_subsystem: Option<Text>,

 // Lint configuration options
 /// Treat all warnings as errors
        #[clap(long, help = "Treat all warnings as errors")]
        deny_warnings: bool,

 /// Treat missing intrinsics as errors (default: warnings)
        #[clap(long, help = "Missing intrinsics become errors")]
        strict_intrinsics: bool,

 /// Promote bug-class lenient skips (#110) to hard errors. When set,
 /// `compile_item_lenient` no longer demotes UndefinedFunction /
 /// WrongArgumentCount / TypeMismatch / NonExhaustivePattern to
 /// warn-level traces — they fail the build. Irreducible skips
 /// (FFI prototypes, unimplemented language features, GPU shaders)
 /// remain tolerated. Recommended for CI / release pipelines.
        #[clap(
            long,
            help = "Bug-class lenient skips become hard errors (#110 strict mode)"
        )]
        strict_codegen: bool,

        // Tracking: T0693.
        /// The process-wide escape hatch from strict-by-default.
        /// Silent degradations (monomorphisation fallback, signature
        /// drift, skipped bodies, const-zero call stubs) are build
        /// errors unless this is set; per-site `VERUM_STRICT_<SITE>=1`
        /// still forces one site strict for A/B measurement.
        #[clap(
            long,
            help = "Allow degraded builds: silent fallbacks warn instead of failing"
        )]
        lenient: bool,

 /// Set a lint to deny level (e.g., -D missing_intrinsic)
        #[clap(
            short = 'D',
            long = "deny",
            value_name = "LINT",
            help = "Deny a build lint (e.g. missing_intrinsic, missing_docs, missing_param_docs, doc_integrity). Repeat for multiple lints"
        )]
        deny_lint: Vec<Text>,

 /// Set a lint to warn level (e.g., -W missing_intrinsic)
        #[clap(short = 'W', long = "warn", value_name = "LINT")]
        warn_lint: Vec<Text>,

 /// Set a lint to allow level (e.g., -A missing_intrinsic)
        #[clap(short = 'A', long = "allow", value_name = "LINT")]
        allow_lint: Vec<Text>,

 /// Set a lint to forbid level (e.g., -F missing_intrinsic)
        #[clap(short = 'F', long = "forbid", value_name = "LINT")]
        forbid_lint: Vec<Text>,

 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

    /// Run a file (interpreter default) or a project (configured tier)
    #[command(display_order = 101)]
    Run {
 /// .vr file to run, project directory, or `-` to read from stdin.
        #[clap(value_name = "FILE")]
        file: Option<Text>,
 /// Evaluate an inline expression. The expression is wrapped in
 /// a `print(...)` so its value is shown; pass `-` instead for
 /// raw stdin without auto-print.
        #[clap(long, short = 'e', value_name = "EXPR", conflicts_with = "file")]
        eval: Option<String>,
        /// Resolve interpreted stdin (`-`) as this project file without writing it.
        #[clap(long, value_name = "PATH", requires = "file", conflicts_with_all = ["eval", "aot"])]
        stdin_filepath: Option<PathBuf>,
        /// Parsing policy for the stdin entry: source declarations or explicit scripting.
        #[clap(long, value_name = "MODE", requires = "stdin_filepath")]
        stdin_mode: Option<verum_common::source_mode::SourceMode>,
 /// Run via interpreter (overrides the project execution tier)
        #[clap(long, conflicts_with = "aot")]
        interp: bool,
 /// Compile to native and run (LLVM AOT)
        #[clap(long, conflicts_with = "interp")]
        aot: bool,
        #[clap(short, long)]
        release: bool,
        #[clap(flatten)]
        observation: tier::RunObservation,
        #[clap(last = true)]
        args: Vec<String>,

 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,

 /// Script-mode permission overrides. `--allow <scope>`,
 /// `--allow-all`, `--deny-all`. Applied on top of any
 /// `permissions = [...]` declaration in the script's
 /// frontmatter. No-op for non-script invocations.
        #[clap(flatten)]
        permission_flags: crate::script::permission_flags::PermissionFlags,
        #[clap(flatten)]
        runtime_report: crate::runtime_diagnostics::RuntimeReportArgs,
    },

    /// Run tests
    #[command(display_order = 103)]
    Test {
        #[clap(flatten)]
        child: commands::test::worker::Child,
 /// Substring match on test name (use `--exact` for equality).
        #[clap(long)]
        filter: Option<Text>,
        #[clap(short, long)]
        release: bool,
 /// Don't capture stdout/stderr of test binaries.
        #[clap(long)]
        nocapture: bool,
 /// Upper bound on parallel test jobs. Suites sharing a state directory
 /// share two slots. Use 1 to run serially.
        #[clap(long)]
        test_threads: Option<usize>,
 /// Enable code coverage instrumentation and report generation.
        #[clap(long)]
        coverage: bool,
 /// Run via interpreter (Tier 0, in-process).
        #[clap(long, conflicts_with = "aot")]
        interp: bool,
 /// Compile each test to native and spawn (Tier 1, default).
        #[clap(long, conflicts_with = "interp")]
        aot: bool,
 /// Presentation: pretty | terse | json (libtest convention),
 /// or a CI report: junit | tap | sarif.
 ///
 /// All six are implemented by `TestFormat::parse` and emit real
 /// output — the help listed the first three only, so the CI
 /// formats existed and were discoverable nowhere but the website.
        #[clap(long, value_name = "FMT", default_value = "pretty")]
        format: Text,
 /// Print discovered tests and exit without running them.
        #[clap(long)]
        list: bool,
 /// Run all tests, including @ignore'd.
        #[clap(long, conflicts_with = "ignored")]
        include_ignored: bool,
 /// Run ONLY @ignore'd tests.
        #[clap(long)]
        ignored: bool,
 /// Require filter to match the full test name.
        #[clap(long)]
        exact: bool,
 /// Skip tests whose name contains this pattern (repeatable).
        #[clap(long)]
        skip: Vec<Text>,

 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

    /// Run benchmarks
    #[command(display_order = 104)]
    Bench {
 /// Substring match on bench name.
        #[clap(long)]
        filter: Option<Text>,
 /// Save current run as a named baseline (target/bench/NAME.json).
        #[clap(long, value_name = "NAME")]
        save_baseline: Option<Text>,
 /// Diff against a previously saved baseline.
        #[clap(long, value_name = "NAME")]
        baseline: Option<Text>,
 /// Run each @bench via interpreter (Tier 0, in-process, no spawn).
        #[clap(long, conflicts_with = "aot")]
        interp: bool,
 /// Compile each @bench to a native driver and spawn (Tier 1, default).
        #[clap(long, conflicts_with = "interp")]
        aot: bool,
 /// Warm-up budget in seconds before timed samples.
        #[clap(long, value_name = "SECS", default_value = "3.0")]
        warm_up_time: f64,
 /// Measurement budget in seconds (terminates after min-samples).
        #[clap(long, value_name = "SECS", default_value = "5.0")]
        measurement_time: f64,
 /// Lower bound on samples per bench (ignored if --sample-size set).
        #[clap(long, value_name = "N", default_value = "10")]
        min_samples: usize,
 /// Upper bound on samples per bench (or fixed count with --sample-size).
        #[clap(long, value_name = "N", default_value = "100")]
        max_samples: usize,
 /// Run exactly this many samples, skipping time-budget logic.
        #[clap(long, value_name = "N")]
        sample_size: Option<usize>,
 /// Percent change below which a diff vs baseline is "noise".
        #[clap(long, value_name = "PCT", default_value = "2.0")]
        noise_threshold: f64,
 /// Output format: table | json | csv | markdown.
        #[clap(long, value_name = "FMT", default_value = "table")]
        format: Text,

 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

    /// Type-check without building
    #[command(display_order = 102)]
    Check {
 /// Optional path to project directory or .vr file
        #[clap(value_name = "PATH")]
        path: Option<Text>,
        #[clap(long)]
        workspace: bool,
 /// Only parse, don't type check (for VCS parse-pass tests)
        #[clap(long)]
        parse_only: bool,
        /// Permit top-level statements in the selected entry file.
        #[clap(long, requires = "path", conflicts_with = "workspace")]
        script: bool,

 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

    /// Re-verify a proof certificate via the kernel
    #[command(display_order = 301)]
    CheckProof {
 /// Path to the `.vproof` certificate file.
        #[clap(value_name = "FILE")]
        file: Text,

 /// **Meta-mode universe lift** (#158 V2 — kernel reflection).
 /// Re-runs the kernel with every `Universe(n)` interpreted as
 /// `Universe(n + LIFT)`. Equivalent to running the proof at a
 /// strictly stronger universe, which is what Gödel's 2nd
 /// Incompleteness Theorem demands for self-soundness claims.
 ///
 /// `--meta-mode` (no value) is equivalent to `--meta-lift 1`.
 ///
 /// Soundness invariant: a closed certificate accepts at lift 0
 /// iff it accepts at any lift k > 0 (universe-cumulativity:
 /// HTT 1.4, U_n ⊂ U_{n+1}). Disagreements indicate either a
 /// shift-implementation bug or an unsound universe-identity
 /// dependence in the proof structure.
 ///
 /// Use case: `verum check-proof foo.vproof --meta-mode` to
 /// confirm a proof survives meta-level interpretation; useful
 /// as a sanity check before publishing.
        #[clap(long, conflicts_with = "meta_lift")]
        meta_mode: bool,

 /// Explicit universe-lift level for meta-mode (#158 V2).
 /// `--meta-lift 0` is identical to default; higher values
 /// run the kernel at progressively stronger universes.
        #[clap(long, value_name = "LIFT")]
        meta_lift: Option<u32>,
    },

    /// Elaborate theorems into kernel-checkable certificates
    #[command(display_order = 302)]
    ElaborateProof {
 /// Path to the `.vr` source file.
        #[clap(value_name = "FILE")]
        file: Text,
 /// Output directory for emitted `.vproof` files. Default:
 /// `<source-dir>/elaborated/`.
        #[clap(long, value_name = "DIR")]
        output_dir: Option<Text>,
 /// Exit 0 even when zero certificates were produced (all
 /// theorems skipped). Without this flag an all-skip run is an
 /// error: an empty success is indistinguishable from an
 /// unwired gate, and reads as a pass in CI.
        #[clap(long)]
        allow_empty: bool,
    },

    #[command(flatten)]
    LocalVerbose(LocalVerboseCommands),

    /// Static analysis suite
    #[command(display_order = 201)]
    Lint {
        /// Inspect saved workspace sources and emit a revision-bound JSON report with reviewed edits.
        #[clap(long, conflicts_with_all = ["fix", "deny_warnings", "list_rules", "list_groups", "explain", "validate_config", "format", "since", "new_only_since", "severity", "no_cache", "clean_cache", "baseline", "no_baseline", "write_baseline", "max_warnings", "watch", "watch_clear"])]
        inspect: bool,
 /// Apply auto-fixes where available; honours [lint.policy].auto_fix.
        #[clap(long)]
        fix: bool,
 /// Treat warnings as errors (CI gate).
        #[clap(long)]
        deny_warnings: bool,
 /// Print every known built-in lint rule and exit.
        #[clap(long)]
        list_rules: bool,
 /// Print every known lint group (`verum::strict`,
 /// `verum::nursery`, etc.) and the rules they include.
        #[clap(long)]
        list_groups: bool,
 /// Print extended documentation for one rule and exit.
        #[clap(long, value_name = "RULE")]
        explain: Option<Text>,
 /// Open the rule's online documentation page in the system
 /// browser. Requires `--explain RULE`.
        #[clap(long, requires = "explain")]
        open: bool,
 /// Run only config-validator; exits 0 / non-zero. Useful in pre-commit hooks.
        #[clap(long)]
        validate_config: bool,
 /// Output format: pretty (default) | json | github-actions.
        #[clap(long, value_name = "FMT", default_value = "pretty")]
        format: Text,
 /// Apply named profile from `[lint.profiles.<name>]`. Falls
 /// back to `$VERUM_LINT_PROFILE` env var.
        #[clap(long, value_name = "NAME")]
        profile: Option<Text>,
 /// Lint only files changed since the given git ref. Calls
 /// `git diff --name-only <REF>...HEAD -- '*.vr'`.
        #[clap(long, value_name = "GIT_REF")]
        since: Option<Text>,
 /// Report only NEW issues introduced since GIT_REF.
 /// Differs from `--since`: --since lints changed FILES (and
 /// reports every issue in them, including pre-existing).
 /// --new-only-since lints HEAD and REF, then reports issues
 /// present in HEAD but absent from REF. Mutually exclusive
 /// with --since.
        #[clap(long, value_name = "GIT_REF", conflicts_with = "since")]
        new_only_since: Option<Text>,
 /// Filter to issues at this level or higher: error | warn | info | hint.
        #[clap(long, value_name = "LEVEL")]
        severity: Option<Text>,
 /// Worker thread count for the parallel file scanner. `0`
 /// falls back to a sequential single-threaded run (useful
 /// for debugging non-deterministic output). The default is
 /// `rayon::current_num_threads()`, which honours
 /// `RAYON_NUM_THREADS` if set.
        #[clap(long, value_name = "N")]
        threads: Option<usize>,
 /// Bypass the per-file digest cache. Forces every file to
 /// re-lint on this run; useful when you suspect the cache
 /// is stale or you want a clean reproduction of CI output.
        #[clap(long)]
        no_cache: bool,
 /// Wipe the lint cache (`target/lint-cache/`) and exit
 /// without running any rules.
        #[clap(long)]
        clean_cache: bool,
 /// Read suppressions from FILE (default
 /// `.verum/lint-baseline.json` if present). Issues that match
 /// a baseline entry are silenced. Use to adopt strict rules
 /// incrementally on legacy code.
        #[clap(long, value_name = "FILE")]
        baseline: Option<Text>,
 /// Disable baseline lookup for this run, even if the
 /// default `.verum/lint-baseline.json` exists.
        #[clap(long)]
        no_baseline: bool,
 /// Snapshot the current run's issue set to FILE (or to the
 /// default baseline path) and exit 0 even if there are
 /// issues. Use to seed or refresh the baseline.
        #[clap(long)]
        write_baseline: bool,
 /// Fail the run when more than N warnings are emitted (after
 /// severity_map / per-file overrides / --severity / baseline
 /// filtering). `0` is equivalent to `--deny-warnings`. Errors
 /// always fail the run regardless of N.
        #[clap(long, value_name = "N")]
        max_warnings: Option<usize>,
 /// Watch the project for changes and re-lint affected files.
 /// The first run lints everything; subsequent runs use the
 /// per-file cache so untouched files cost ~nothing. Press
 /// Ctrl-C to exit.
        #[clap(long)]
        watch: bool,
 /// When `--watch` is set, clear the screen between runs so
 /// stale output doesn't pile up. No effect without `--watch`.
        #[clap(long)]
        watch_clear: bool,

 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

    /// Generate public API documentation from the current project's src/ tree in target/doc
    #[command(display_order = 203)]
    Doc {
        /// Open the generated index after a successful run
        #[clap(long)]
        open: bool,
        /// Include private items and write to target/doc-private instead of target/doc
        #[clap(long)]
        document_private_items: bool,
        /// Document only the current project (the default)
        #[clap(long)]
        no_deps: bool,
        /// Output format for the index and module pages
        #[clap(long, value_name = "html|markdown|md|json", default_value = "html")]
        format: Text,
        /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

    /// Remove build artifacts
    #[command(display_order = 2)]
    Clean {
        #[clap(long)]
        all: bool,
    },

    /// Read the Shape manifest embedded in a Verum AOT binary —
    /// what the artifact may do, without sources.
    #[command(display_order = 609)]
    Inspect {
        /// The binary to inspect.
        binary: std::path::PathBuf,
        /// Print the raw manifest JSON.
        #[clap(long)]
        json: bool,
    },

    /// Serve the machine-facing Agent Protocol over stdio
    /// (JSON-RPC, Content-Length framing; stdout is frames-only).
    #[command(display_order = 608)]
    Serve {
        /// Start the agent protocol server (the only mode in v1).
        #[clap(long)]
        agent: bool,
    },

    /// Run the program twice (interpreter and AOT) and compare raw stdout.
    /// Exit 3 if either execution fails or the outputs differ.
    #[command(name = "diff-tiers", display_order = 607)]
    DiffTiers {
        /// The `.vr` program to judge.
        file: std::path::PathBuf,
        /// Machine-readable report (append-only schema).
        #[clap(long)]
        json: bool,
    },

    /// Inspect / export / clean crash reports
    #[command(display_order = 601)]
    #[clap(subcommand)]
    Diagnose(commands::diagnose::DiagnoseCommands),

    /// Manage the script-mode VBC cache
    #[command(display_order = 602)]
    #[clap(subcommand)]
    Cache(commands::cache::CacheCommands),

    /// Run installation health check
    #[command(display_order = 600)]
    Doctor(commands::doctor::DoctorArgs),

    /// Watch for changes and rebuild or re-run a standalone script
    #[command(display_order = 105)]
    Watch {
        /// Command (`build`, `test`, `run`) for a project, or path to a `.vr` script
        #[clap(default_value = "build")]
        command: Text,
        /// Clear screen before each run
        #[clap(long)]
        clear: bool,
        /// Compile and run watched script with Tier-1 AOT instead of interpreter
        #[clap(long)]
        aot: bool,
        /// Arguments forwarded to the watched script (after `--`)
        #[clap(last = true)]
        args: Vec<String>,
    },

    /// Manage git hooks for the current project
    #[command(display_order = 705)]
    #[clap(subcommand)]
    Hooks(HooksCommands),

    /// Manage dependencies
    #[command(display_order = 3)]
    #[clap(subcommand)]
    Deps(DepsCommands),

    /// Start interactive REPL
    #[command(display_order = 700)]
    Repl {
 /// Optional file to preload
        #[clap(long)]
        preload: Option<Text>,
        #[clap(long)]
        skip_verify: bool,
 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

    /// Open Verum Studio (local or remote-node graphical language workspace)
    #[command(display_order = 700, visible_alias = "playground")]
    Studio {
        /// Workspace directory
        #[clap(default_value = ".")]
        workspace: PathBuf,
        /// Bind interface IP or hostname (default: 127.0.0.1; use 0.0.0.0, ::, or a LAN/VPN IP for remote nodes)
        #[clap(long, env = "VERUM_STUDIO_HOST", default_value = "127.0.0.1")]
        host: String,
        /// Listen port (zero selects an available port)
        #[clap(long, default_value_t = 0)]
        port: u16,
        /// Explicit public origin(s) for remote-node or HTTPS reverse-proxy hosting (e.g. https://studio.node1.example.com)
        #[clap(long = "public-origin", env = "VERUM_STUDIO_PUBLIC_ORIGIN", value_delimiter = ',')]
        public_origins: Vec<String>,
        /// Optional pre-shared session token (>= 24 chars; generates a 256-bit token if omitted)
        #[clap(long, env = "VERUM_STUDIO_TOKEN")]
        token: Option<String>,
        /// Codex CLI with app-server support
        #[clap(long, default_value = "codex")]
        codex: PathBuf,
        /// Antigravity CLI with Agent Client Protocol support
        #[clap(long, default_value = "agy")]
        agy: PathBuf,
        /// Isolated Verum source proof worker
        #[clap(long, default_value = "verum-source-replay")]
        proof: PathBuf,
    },

    /// Inspect a VBC module header or search a VBC archive
    #[command(display_order = 503)]
    #[clap(name = "vbc-version")]
    VbcVersion {
        /// A .vbc file for header inspection or a .vbca for archive queries.
        #[clap(value_name = "ARCHIVE")]
        archive: std::path::PathBuf,
        /// Emit the .vbc header in single-line key=value form.
        #[clap(long, group = "vbc_mode")]
        raw: bool,

        /// Dump the bytecode of every function whose name contains this substring.
        #[clap(long, value_name = "SUBSTRING", group = "vbc_mode")]
        dump_fn: Option<String>,

        /// Resolve a string id (e.g. CallM's method-id operand) to its
        /// name in every module that has one.
        #[clap(long, value_name = "ID", group = "vbc_mode")]
        string: Option<u32>,

        /// Search each module's string table for a substring and report matches as JSON.
        #[clap(long, value_name = "TEXT", group = "vbc_mode")]
        find_strings: Option<String>,
    },

    /// Manage cog packages (build / publish / install)
    #[command(display_order = 6)]
    #[clap(subcommand)]
    Package(PackageCommands),

    /// Measure compiler work and inspect the static CBGR cost model
    #[command(display_order = 106)]
    Profile {
        /// Check this source file, or the current cog when omitted
        #[clap(value_name = "FILE")]
        file: Option<Text>,
        /// Estimate CBGR costs of source functions
        #[clap(long)]
        memory: bool,
        /// Measure elapsed compiler time and recorded phases
        #[clap(long)]
        cpu: bool,
        /// Inspect the compiler's retained CBGR analysis entries
        #[clap(long)]
        cache: bool,
        /// Include compiler phase measurements
        #[clap(long)]
        compilation: bool,
        /// Include all available sections from a single check
        #[clap(long, conflicts_with_all = ["memory", "cpu", "cache", "compilation"])]
        all: bool,
        /// Percentage of modeled CBGR cost used to flag a function
        #[clap(long, default_value = "5.0")]
        hot_threshold: f64,
        /// Select source functions by exact bare or qualified name
        #[clap(long, value_name = "NAMES", value_delimiter = ',')]
        functions: Vec<Text>,
        /// Display unit for compiler timings
        #[clap(long, value_enum, default_value = "us")]
        precision: commands::profile::TimeUnit,
        /// Write the JSON report to a file
        #[clap(short, long, value_name = "PATH")]
        output: Option<PathBuf>,
        /// Emit a single JSON document on stdout
        #[clap(long)]
        json: bool,
        /// Highlight functions whose modeled cost exceeds the threshold
        #[clap(long)]
        suggest: bool,
    },

    /// Run formal verification
    #[command(display_order = 300)]
    Verify {
 /// Optional .vr file to verify
        #[clap(value_name = "FILE")]
        file: Option<Text>,
        #[clap(long, short = 'm', default_value = "proof")]
        mode: Text,
        /// Report analysis, proof preparation and verification times.
        /// Use --export to also save the report as JSON.
        #[clap(long)]
        profile: bool,
        /// Show timed contract clauses and body checks, including failed attempts.
        /// Implies --profile. Use --export to include these rows in the JSON report.
        #[clap(long)]
        profile_obligation: bool,
 /// Emit verification diagnostics in Language Server Protocol
 /// format (one JSON `Diagnostic` per line, newline-delimited)
 /// on stdout instead of the human-readable report. Intended
 /// for IDE integrations that pipe `verum verify` through a
 /// JSON-RPC adapter. Implies no human output on stdout;
 /// errors still go to stderr. See
 /// `docs/verification/cli-workflow.md §13`.
        #[clap(long)]
        lsp_mode: bool,
 /// Dump every verification query the verifier generates to the
 /// given directory. One file per obligation, named
 /// `<function>-<obligation-idx>.smt2`. Intended for diagnosing
 /// why an obligation timed out on a specific goal.
 /// The verifier still runs normally; dumping is a
 /// side-effect. Docs: `docs/verification/cli-workflow.md §14`.
        #[clap(long, value_name = "DIR")]
        dump_smt: Option<std::path::PathBuf>,
 /// Read an SMT-LIB 2 file from disk and dispatch it to the
 /// configured solver; print `sat` / `unsat` / `unknown` on
 /// stdout. Used to replay a dumped query (from
 /// `--dump-smt`) against a different solver / timeout /
 /// backend configuration. Incompatible with `FILE` — when
 /// `--check-smt-formula` is set the positional FILE is
 /// ignored.
        #[clap(long, value_name = "SMT_FILE")]
        check_smt_formula: Option<std::path::PathBuf>,
 /// Log every verification engine command / response to stderr as it
 /// happens. Useful for diagnosing protocol-level verification traces.
 /// One line per send/recv, prefixed with `[→]` / `[←]`.
        #[clap(long)]
        solver_protocol: bool,
 /// Fail the build if total verification time exceeds this budget.
 /// Accepts human-readable durations: `120s`, `2m`, `90`, `1h`.
        #[clap(long, value_name = "DURATION")]
        budget: Option<Text>,
 /// Export the profile report as JSON to the given path (implies `--profile`).
 /// Intended for CI/CD integration and trend tracking.
        #[clap(long, value_name = "PATH")]
        export: Option<PathBuf>,
 /// URL of a distributed verification cache (e.g. `s3://bucket/path`).
 /// Reads/writes proof results so that CI reuses proofs across runs.
        #[clap(long, value_name = "URL")]
        distributed_cache: Option<Text>,
        #[clap(long)]
        show_cost: bool,
        #[clap(long)]
        compare_modes: bool,
        /// Verification routing mode (`auto`, `portfolio`, `capability`).
        #[clap(long, default_value = "auto")]
        solver: Text,
 /// Named `[verify.profiles.<name>]` profile from `verum.toml`
 /// to apply. Profile fields inherit from the base `[verify]`
 /// block; CLI flags still win over both. Unknown profile name
 /// surfaces as a warning and falls back to the base block
 /// (the downstream merge layer is tolerant). See
 /// `docs/verification/cli-workflow.md §9`.
        #[clap(long, value_name = "NAME")]
        verify_profile: Option<Text>,
 /// Preferred proof certificate format when the `Certified` strategy
 /// exports proof traces (`verum-native`, `canonical`, or `alethe`).
 /// Defaults to `verum-native`. Only affects certificate export; does
 /// not change which internal engine discharges an obligation.
        #[clap(long, value_name = "FORMAT", default_value = "verum-native")]
        smt_proof_preference: Text,
 // Default 120s: generous enough for induction and coinduction
 // proofs on realistic programs; too-short default (30s) was
 // causing spurious timeouts on legitimate verifications.
        #[clap(long, default_value = "120")]
        timeout: u64,
        #[clap(long)]
        cache: bool,
        #[clap(long)]
        interactive: bool,
 /// Launch the interactive-tactic REPL after loading. Unlike
 /// plain `--interactive`, this drops straight into a tactic
 /// console (Ltac2-style): the current goal is printed, the
 /// user enters tactics one at a time, and the prompt updates
 /// with the resulting sub-goals. Useful for proof
 /// debugging. See `docs/verification/tactic-dsl.md §9.2`.
        #[clap(long)]
        interactive_tactic: bool,
 /// Limit verification to functions whose source has changed
 /// since the given git reference. Accepts any `git`-parseable
 /// ref: `HEAD~1`, `HEAD~5`, `main`, `abc123`, … The diff is
 /// computed against the current working tree; only functions
 /// whose body lines fall in the changed range are verified.
 /// Use in CI: `verum verify --diff origin/main` verifies only
 /// what a PR changed. Docs: `docs/verification/cli-workflow.md §11`.
        #[clap(long, value_name = "GIT_REF")]
        diff: Option<Text>,
        #[clap(long)]
        function: Option<Text>,
 /// Enable the per-theorem closure-hash incremental
 /// verification cache (#79). When set, theorem proofs whose
 /// closure hash is in the cache and whose cached verdict was
 /// Ok are skipped without invoking the SMT / kernel re-check.
 /// Cache root defaults to
 /// `<input.parent>/target/.verum_cache/closure-hashes/`;
 /// override with `--closure-cache-root <PATH>`.
        #[clap(long)]
        closure_cache: bool,

 /// Override the closure-cache root directory. Implies
 /// `--closure-cache` if set. Standard CI use is to point
 /// this at a shared NFS path so multiple agents reuse cached
 /// verdicts.
        #[clap(long, value_name = "PATH")]
        closure_cache_root: Option<PathBuf>,

 /// Route every `@verify(strategy)` obligation through the
 /// typed 13-strategy ladder dispatcher
 /// (`verum_verification::ladder_dispatch::DefaultLadderDispatcher`)
 /// and emit the per-theorem verdict (Closed / Open /
 /// DispatchPending / Timeout) plus a totals summary. Exits
 /// non-zero on any Open / Timeout verdict (real verification
 /// failure); DispatchPending is advisory because the V0 ladder
 /// only implements the 2 coarsest strategies. Use
 /// `--ladder-format=json` for CI / IDE consumption.
        #[clap(long)]
        ladder: bool,
 /// Output format for `--ladder`: `plain` (default) or `json`.
        #[clap(long, value_name = "FORMAT", default_value = "plain")]
        ladder_format: Text,
    },

    /// Static analysis (legacy alias)
    #[command(display_order = 202)]
    Analyze {
        #[clap(long)]
        escape: bool,
        #[clap(long)]
        context: bool,
        #[clap(long)]
        refinement: bool,
        #[clap(long)]
        all: bool,
    },

    /// Explain error codes
    #[command(display_order = 605)]
    Explain {
 /// Error code to explain (e.g., E0312 or 0312)
        code: Text,
        #[clap(long)]
        no_color: bool,
    },

    /// Display compiler information
    #[command(display_order = 603)]
    Info {
        #[clap(long)]
        features: bool,
        #[clap(long)]
        llvm: bool,
        #[clap(long)]
        all: bool,
    },

    /// Start Debug Adapter Protocol server
    #[command(display_order = 704)]
    Dap {
 /// Transport mode: stdio (default), socket
        #[clap(long, value_name = "TRANSPORT", default_value = "stdio")]
        transport: Text,
 /// Port for socket transport (required when transport=socket)
        #[clap(long, value_name = "PORT")]
        port: Option<u16>,
 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

    /// Start Language Server Protocol server
    #[command(display_order = 703)]
    Lsp {
 /// Transport mode: stdio (default), socket, pipe
        #[clap(long, value_name = "TRANSPORT", default_value = "stdio")]
        transport: Text,
 /// Port for socket transport (required when transport=socket)
        #[clap(long, value_name = "PORT")]
        port: Option<u16>,
 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

    /// Draft proof obligations from a Verum source file
    #[command(display_order = 303)]
    ProofDraft {
 /// Theorem name (the proof body's owner — used for diagnostic
 /// labelling and history attribution).
        #[clap(long)]
        theorem: String,

 /// The focused goal's proposition rendering (what needs to be
 /// proved). Pipe via stdin with `--goal -` for multi-line
 /// goals.
        #[clap(long)]
        goal: String,

 /// Available lemmas in scope as `name:::signature` lines (one
 /// per `--lemma` flag, repeatable). Or use `--lemmas-from
 /// <file>` to load a `\n`-separated list from a file.
        #[clap(long, value_name = "NAME:::SIGNATURE")]
        lemma: Vec<String>,

 /// Maximum number of suggestions to emit.
        #[clap(long, default_value = "5")]
        max: usize,

 /// Output format: `plain` or `json`.
        #[clap(long, default_value = "plain")]
        format: String,
    },

    /// Suggest repairs for failing proofs
    #[command(display_order = 304)]
    ProofRepair {
 /// Failure-kind tag — see command help for the full set.
        #[clap(long)]
        kind: String,

 /// Per-kind structured fields as `key=value`. Repeatable.
 /// Required keys differ per kind; missing required keys
 /// surface as an InvalidArgument error naming the missing key.
        #[clap(long, value_name = "KEY=VALUE")]
        field: Vec<String>,

 /// Maximum number of suggestions to emit.
        #[clap(long, default_value = "5")]
        max: usize,

 /// Output format: `plain` or `json`.
        #[clap(long, default_value = "plain")]
        format: String,
    },

    /// Import theorems from Coq / Lean / Isabelle / Mizar
    #[command(display_order = 404)]
    ForeignImport {
 /// Foreign system: coq / rocq / lean4 / lean / mathlib /
 /// mizar / isabelle / hol.
        #[clap(long)]
        from: String,

 /// Source file to parse.
        #[clap(value_name = "FILE")]
        file: PathBuf,

 /// Write rendered output to this path instead of stdout.
        #[clap(long)]
        out: Option<PathBuf>,

 /// Output format: `skeleton` (default — emit `.vr` source),
 /// `json` (structured payload for tooling), `summary`
 /// (human-readable list).
        #[clap(long, default_value = "skeleton")]
        format: String,
    },

    /// Cubical / HoTT primitive catalogue
    #[command(display_order = 310)]
    Cubical {
        #[clap(subcommand)]
        sub: CubicalSub,
    },

    /// Cog distribution registry operations
    #[command(display_order = 501)]
    CogRegistry {
        #[clap(subcommand)]
        sub: CogRegistrySub,
    },

    /// Inspect SMT certificates and request independent replay
    #[command(display_order = 308)]
    CertReplay {
        #[clap(subcommand)]
        sub: CertReplaySub,
    },

    /// Continuous benchmarking vs other proof systems
    #[command(display_order = 607)]
    Benchmark {
        #[clap(subcommand)]
        sub: BenchmarkSub,
    },

    /// Live proof REPL with stepwise tactic feedback
    #[command(display_order = 305)]
    ProofRepl {
        #[clap(subcommand)]
        sub: ProofReplSub,
    },

    /// LCF-style fail-closed LLM tactic proposer
    #[command(display_order = 306)]
    LlmTactic {
        #[clap(subcommand)]
        sub: LlmTacticSub,
    },

    /// Auto-paper documentation generator
    #[command(display_order = 405)]
    DocRender {
        #[clap(subcommand)]
        sub: DocRenderSub,
    },

    /// Closure-hash incremental verification cache
    #[command(display_order = 309)]
    CacheClosure {
        #[clap(subcommand)]
        sub: CacheClosureSub,
    },

    /// Tactic combinator catalogue surface
    #[command(display_order = 307)]
    Tactic {
        #[clap(subcommand)]
        sub: TacticSub,
    },

    /// Audit framework axioms / dependencies
    #[command(display_order = 204)]
    Audit {
 /// Show vulnerability details
        #[clap(long)]
        details: bool,
 /// Only check direct dependencies
        #[clap(long)]
        direct_only: bool,
 /// Enumerate the trusted-framework-axiom boundary of this project.
 /// Prints every `@framework(name, "citation")` marker found in
 /// .vr sources, grouped by framework. Exits non-zero if any
 /// malformed `@framework(...)` attribute is found.
        #[clap(long)]
        framework_axioms: bool,

 /// Enumerate the 18 primitive inference rules implemented by
 /// `verum_kernel`. Useful for auditors verifying the kernel's
 /// trust boundary corresponds to its documented rule set.
        #[clap(long)]
        kernel_rules: bool,

 /// Run the kernel re-check (K-Refine-omega / K-Universe-Ascent /
 /// K-Eps-Mu / K-Round-Trip) against every theorem-shaped +
 /// axiom + function declaration in the project, surfacing
 /// per-name admitted / rejected outcomes. Useful as a fast
 /// first gate in CI pipelines before the verifier dispatcher
 /// runs. Exits non-zero on any rejection. (#122)
        #[clap(long)]
        kernel_recheck: bool,

 /// Run the kernel-soundness corpus check.
 /// Verifies the Rust-side rule list matches the .vr corpus's
 /// declared rule count, enumerates per-rule proved / admitted
 /// status, and emits parallel Coq + Lean theory files into
 /// `target/audit-reports/kernel-soundness/` for independent
 /// re-checking. Exits non-zero only on Rust↔.vr drift;
 /// admitted lemmas are accountability surface, not failures.
        #[clap(long = "kernel-soundness")]
        kernel_soundness: bool,

 /// Render the trust-extension report. Walks the
 /// kernel-soundness corpus and emits a per-rule snapshot
 /// classifying every rule as `proved`, `discharged-by-framework`
 /// or `admitted`.  The `admitted` bucket is empty today;
 /// non-zero count signals a regression that re-introduced an
 /// open meta-theory dependency.  Output: console summary +
 /// `target/audit-reports/trust-extension/report.json` (always
 /// JSON, regardless of `--format`; the JSON file is the canonical
 /// CI artefact).
        #[clap(long = "trust-extension-report")]
        trust_extension_report: bool,

 /// Run the external-prover replay gate. Drives the kernel-
 /// soundness corpus through Lake (Lean 4) and `coqc` (Rocq /
 /// Coq), capturing per-backend pass / sorry-only / hard-error
 /// verdict. Distinguishes:
 ///
 /// * **clean** — backend re-elaborates without errors and the
 ///   only diagnostics are honest IOUs (`sorry` / `Admitted`)
 ///   that match the corpus's declared admit list.
 /// * **iou-only** — same as clean, but the diagnostic count
 ///   matches the admit-list count; surfaces accidental admit
 ///   leakage if the count drifts.
 /// * **hard-error** — backend rejected the export with a
 ///   real type / parse / scoping error. This is the load-bearing
 ///   regression surface. Exits non-zero in `--strict` mode.
 ///
 /// Tools auto-detected on `$PATH`; absence is reported as
 /// `not_available` (does not fail the gate unless `--strict`).
 /// Backend selection: `--backend lean|coq|all` (default `all`).
 ///
 /// Output: `target/audit-reports/external-prover-replay.json`.
        #[clap(long = "external-prover-replay")]
        external_prover_replay: bool,

 /// Backend filter for `--external-prover-replay`. Accepts
 /// `lean`, `coq`, or `all` (default). Repeatable.
        #[clap(long = "backend", value_name = "BACKEND")]
        external_prover_backend: Vec<String>,

 /// Strict mode for `--external-prover-replay`. Fails the gate
 /// on hard-errors AND on any backend reporting `not_available`.
 /// Use in CI where every backend must be installed.
        #[clap(long = "strict", requires = "external_prover_replay")]
        external_prover_strict: bool,

 /// Run the **differential Lean-checker** replay.  Generates
 /// a battery of certificates, runs each through the Rust kernel
 /// (`Certificate::verify`) and the Lean ReferenceChecker
 /// (`VerumKernel.verifyCertificate`), compares verdicts cert-by-
 /// cert.  Any disagreement is a load-bearing bug in *one* of the
 /// two implementations and exits non-zero.
 ///
 /// Output: `target/audit-reports/differential-lean/{battery,agreement}.json`.
        #[clap(long = "differential-lean-checker")]
        differential_lean_checker: bool,

 /// kernel_v0 roster audit.
 /// Walks the canonical 10-rule kernel_v0 manifest and the
 /// `core/verify/kernel_v0/rules/` directory on disk.
 /// Reports per-rule (Proved / Admitted with IOU) and the
 /// proved-vs-admitted split. Exits non-zero on
 /// manifest↔filesystem drift (missing or orphan source
 /// files). Output:
 /// `target/audit-reports/kernel-v0-roster.json`.
        #[clap(long = "kernel-v0-roster")]
        kernel_v0_roster: bool,

 /// dependent-theorems query. Given an axiom
 /// name, walks the workspace apply-graph and lists every
 /// theorem whose transitive proof depends on the axiom.
 /// Mathematician-facing utility — when an axiom rejects or
 /// is admitted under audit, "which of my theorems lose
 /// their discharge?" is answered without manual dependency
 /// tracing. Output:
 /// `target/audit-reports/dependent-theorems-<axiom>.json`.
        #[clap(long = "dependent-theorems", value_name = "AXIOM")]
        dependent_theorems: Option<String>,

 /// Codegen-pass kernel-discharge attestation audit
 /// (CompCert-style verified compilation).
 /// Walks the canonical 6-pass codegen manifest from
 /// `verum_kernel::codegen_attestation` and reports per-pass
 /// status (Discharged / AdmittedWithIOU / NotYetAttested).
 /// Each pass entry carries its semantic invariant + the
 /// concrete proof obligation that would discharge it.
 /// Foundation surface: V0 has every entry NotYetAttested;
 /// future per-pass discharge work flips entries individually.
 /// Output: `target/audit-reports/codegen-attestation.json`.
        #[clap(long = "codegen-attestation")]
        codegen_attestation: bool,

 /// Differential-kernel cross-implementation audit
 /// (Rust↔Verum self-hosted kernel agreement).
 /// Runs every kernel_v0 rule's canonical certificate through
 /// the Rust trusted base (`verum_kernel::proof_checker`) AND
 /// the Verum-self-hosted kernel (`core/verify/kernel_v0/`).
 /// Reports per-rule agreement (`both_accept` / `both_reject` /
 /// `disagreement` / `not_yet_self_hosting`). Exits non-zero
 /// on any disagreement; `not_yet_self_hosting` is observability
 /// (current state — Verum side awaits parser-blocker fix).
 /// Output: `target/audit-reports/differential-kernel.json`.
        #[clap(long = "differential-kernel")]
        differential_kernel: bool,

 /// Run the differential-kernel fuzz audit. Mutation-based
 /// property fuzzing: takes the canonical-certificate roster,
 /// applies structural mutations (universe lifts, subterm
 /// swaps, binder rewrites, application injections), runs every
 /// mutant through every registered kernel. The property
 /// invariant is that every mutant produces a unanimous
 /// agreement; any disagreement is a kernel-implementation
 /// bug and exits non-zero. Bounded deterministic campaign
 /// (default 500 iterations, fixed seed) — disagreements are
 /// reproducible across runs.
 /// Output: `target/audit-reports/differential-kernel-fuzz.json`.
        #[clap(long = "differential-kernel-fuzz")]
        differential_kernel_fuzz: bool,

 /// Run the reflection-tower audit. Walks every level in the
 /// ordinal-indexed meta-soundness tower (REF^0 through REF^4
 /// plus the REF^ω limit), reports per-level discharge verdict
 /// and citation (Gödel 1931 + Feferman 1989, Pohlers 2009,
 /// Beklemishev 2003, Schütte 1965, Feferman 1962). Auto-derives
 /// the minimum reflection level required by the current
 /// kernel-rule roster from per-rule footprint enumeration. Exits
 /// non-zero if any finite level fails to discharge.
 /// Output: `target/audit-reports/reflection-tower.json`.
        #[clap(long = "reflection-tower")]
        reflection_tower: bool,

 /// Run the ATS-V Architectural Type System discharge audit.
 /// Walks the kernel-side architectural intrinsic registry
 /// (capability discipline, boundary check, composition algebra,
 /// lifecycle integrity, foundation consistency, anti-pattern
 /// catalog, CVE-closure, end-to-end soundness witness) and
 /// reports stable RFC error codes ATS-V-AP-001..010 from the
 /// canonical anti-pattern catalog (10 patterns; 22
 /// discharge obligations remaining).
 /// Output: `target/audit-reports/arch-discharges.json`.
        #[clap(long = "arch-discharges")]
        arch_discharges: bool,

 /// ATS-V Counterfactual reasoning audit. Runs the
 /// counterfactual reasoning engine over a synthetic
 /// `CounterfactualPair` battery (one per canonical
 /// `ArchProposition` × baseline metric set) against the
 /// default Shape, exercising every entry in the engine's
 /// dispatch table. Verifies the engine's per-arm soundness
 /// contracts (HoldsBoth/HoldsBaseOnly/...) at audit time and
 /// surfaces the comparative report as JSON. Output:
 /// `target/audit-reports/counterfactual.json`.
        #[clap(long = "counterfactual")]
        counterfactual: bool,

 /// ATS-V Adjunction analyzer audit. Runs the
 /// adjunction analyzer over a synthetic battery covering each
 /// of the four canonical adjunctions (Inline⊣Extract /
 /// Specialise⊣Generalise / Decompose⊣Compose /
 /// Strengthen⊣Weaken) plus a chain composition pin and a
 /// failure case. Verifies recogniser soundness +
 /// preservation/gain coverage at audit time. Output:
 /// `target/audit-reports/adjunctions.json`.
        #[clap(long = "adjunctions")]
        adjunctions: bool,

 /// ATS-V Yoneda-equivalence checker audit. Per
 /// spec §20.7 + §23, two architectures are equivalent iff
 /// every Observer in the canonical roster (EndUser /
 /// PeerCog / Stakeholder / Auditor / Adversary) projects
 /// the same observation. Runs a synthetic battery covering
 /// identity (trivially equivalent), per-observer
 /// distinguishability cases (Auditor sees foundation,
 /// Adversary sees network, EndUser sees exposes), and the
 /// trivially-safe refactoring entry. Output:
 /// `target/audit-reports/yoneda.json`.
        #[clap(long = "yoneda")]
        yoneda: bool,

        /// ATS-V `@arch_module(...)` adoption coverage audit. Walks
        /// every `.vr` file in the project + stdlib, reports which
        /// modules carry `@arch_module(...)` declarations vs. the
        /// total module count, and surfaces a per-module status list
        /// as JSON. Observability gate — does not fail the build;
        /// coverage grows incrementally per spec §17.5 backward-
        /// compat. Output: `target/audit-reports/arch-coverage.json`.
        #[clap(long = "arch-coverage")]
        arch_coverage: bool,

        /// ATS-V whole-corpus cross-cog architectural analysis.
        /// Walks every `@arch_module(...)`-annotated `.vr` file in
        /// the project + stdlib, builds the global cog → mounts
        /// graph, populates each cog's `DiagnosticContext` with
        /// `composed_foundations` + `composes_graph` edges, then
        /// runs the canonical 32-pattern checker.  Activates AP-003
        /// DependencyCycle and AP-005 FoundationDrift on real
        /// cross-cog architecture.  Output:
        /// `target/audit-reports/arch-corpus.json`.
        #[clap(long = "arch-corpus")]
        arch_corpus: bool,

 /// Run the bridge-discharge audit.
 /// Walks every `apply kernel_*_strict(args)` invocation in the
 /// corpus's proof bodies and replays each literal-arg call
 /// through `verum_kernel::dispatch_intrinsic`. Reports
 /// per-bridge: callsite count, literal vs non-literal split,
 /// dispatcher decisions, and the count of false discharges
 /// (cases where the dispatcher rejected the args). Exits
 /// non-zero on any false discharge or on bridges cited
 /// without a dispatcher entry. This is the observability
 /// layer for L4 promotion; the elaborator-time wiring that
 /// makes the verdict load-bearing at compile time is separate.
        #[clap(long = "bridge-discharge")]
        bridge_discharge: bool,

        /// Stdlib layer-classification audit (Phase 1 of the
        /// precompiled-stdlib epic). Walks every `.vr` file in the
        /// embedded stdlib archive, classifies each module as one of
        /// `runtime` / `proof` / `meta` based on the items it declares,
        /// and reports per-module + per-subtree counts plus a list of
        /// mixed-layer modules that need explicit `@layer(...)` or a
        /// file split before Phase 2 (directory refactor). Read-only
        /// audit — does not modify any source. Output:
        /// `target/audit-reports/stdlib-layers.{md,json}`.
        #[clap(long = "stdlib-layers")]
        stdlib_layers: bool,

        /// Proof-archive verification audit (Phase 8 of the
        /// precompiled-stdlib epic). Decodes the embedded VBC
        /// archive's `theorems` table, resolves each discharge
        /// receipt to its body in `~/.verum/cert-store/`, runs the
        /// kernel-only structural re-check (blake3 integrity +
        /// schema-version gate), caches per-theorem verdicts in
        /// `~/.verum/replay-cache/<compiler-version>/`, and prints
        /// a per-theorem report. Read-only audit — does not modify
        /// any source. Exits non-zero on `rejected` or `error`
        /// theorem verdicts; `not_discharged` and `inconclusive`
        /// are observability and don't fail the build.
        #[clap(long = "proof-archive")]
        proof_archive: bool,

 /// Run the runtime ν-monotonicity drive.
 /// For every theorem-shaped item with a `@verify(<strategy>)`
 /// annotation, dispatches the obligation at every backbone
 /// strategy from `Runtime` up to and including the declared
 /// strategy, then verifies the strict-ν-monotonicity
 /// invariant: `Closes` at any strategy `S_strict` MUST imply
 /// `Closes` at every coarser backbone strategy `S_coarser ≤
 /// S_strict`. Exits non-zero on any inversion. This is the
 /// architectural promise the verification ladder makes by
 /// design — this audit keeps the promise honest at runtime
 /// across the live corpus.
        #[clap(long = "ladder-monotonicity")]
        ladder_monotonicity: bool,

 /// Run the cross-format roundtrip audit.
 /// Walks every `@theorem`/`@lemma`/`@corollary` in the
 /// project, emits per-theorem `.v` (Coq) and `.lean` (Lean 4)
 /// files into `target/audit-reports/cross-format-roundtrip/`,
 /// and invokes `coqc` / `lean` against each emitted file.
 /// Aggregates per-theorem foreign-tool verdicts. Exits
 /// non-zero only when an AVAILABLE foreign tool reports a
 /// real failure on at least one emitted file. Hosts without
 /// the foreign tools installed get `tool_missing`
 /// observability without failing the gate.
        #[clap(long = "cross-format-roundtrip")]
        cross_format_roundtrip: bool,

 /// Force docker backend for the cross-format gate.
 /// Without this flag the gate uses host PATH-resolved coqc/lean,
 /// surfacing `tool_missing` if absent. With `--docker`, foreign
 /// tools run inside their canonical container images
 /// (coqorg/coq:8.18.0-flambda, leanprovercommunity/lean4:4.5.0
 /// by default; override via VERUM_DOCKER_IMAGE_COQ /
 /// VERUM_DOCKER_IMAGE_LEAN env vars). Each emitted .v / .lean
 /// file is mounted read-only into the container, the foreign
 /// tool runs against it, and the verdict surfaces as
 /// `passed`/`failed` instead of `tool_missing`. Equivalent to
 /// setting `VERUM_FOREIGN_TOOL_BACKEND=docker`.
        #[clap(long = "docker")]
        docker: bool,

 /// Verify the canonical proof-term certificate library (#157
 /// follow-up). Walks `core/verify/proof_term_examples/*.vproof`
 /// (or any directory pointed at by `VERUM_PROOF_TERM_EXAMPLES`),
 /// runs `proof_checker::Certificate::verify()` on each, exits
 /// non-zero on any rejection. This is the trust-base
 /// regression suite — the canonical proofs (identity,
 /// polymorphic identity, K combinator, transitivity) that
 /// every kernel implementation claiming Verum compatibility
 /// must accept.
        #[clap(long = "proof-term-library")]
        proof_term_library: bool,

 /// Verify provenance signatures on emitted cross-format files
 /// (#174). Walks the corpus, recomputes each theorem's
 /// expected `verum_signature` header, and compares it to the
 /// signature actually present in
 /// `target/audit-reports/cross-format-roundtrip/{coq,lean}/*`.
 /// Exits non-zero on any mismatch. Reproducibility primitive:
 /// a third-party reviewer pulls the published .v / .lean files
 /// out of supplementary material and runs this gate to confirm
 /// the files were emitted by the named kernel version against
 /// the named corpus state.
        #[clap(long = "signatures")]
        signatures: bool,

 /// Run the kernel-soundness IOU dashboard. Enumerates
 /// every kernel rule whose
 /// soundness lemma is admitted with an IOU reason in
 /// `core/verify/kernel_soundness/`; groups by RuleCategory
 /// (Structural / Cubical / Refinement / Quotient / Inductive /
 /// SmtAxiom / Diakrisis); emits structured JSON + plain summary.
 /// Drives discharge prioritisation: high-priority admits surface
 /// at the top. This is the metric-driven foundation for the
 /// path to "constructively verified from first principles" —
 /// each admit closed shrinks Verum's trusted base.
        #[clap(long = "soundness-iou")]
        soundness_iou: bool,

 /// Run configured audit gates and record current execution diagnostics.
 /// The bundle carries a fresh run ID and executable hash; it does not import
 /// legacy report files as current evidence. `checks_passed` describes gate
 /// execution. `l4_load_bearing` remains false: no aggregate proof is asserted.
        #[clap(long = "bundle")]
        bundle: bool,

 /// Run the apply-graph transitive bridge-discharge audit.
 /// Walks every theorem in the
 /// project and classifies its TRANSITIVE apply-chain leaves
 /// — each `apply <symbol>(args)` resolves through the
 /// workspace symbol table to its body; the recursion
 /// terminates at axiom leaves classified as
 /// `kernel_strict` / `framework_axiom` / `placeholder_axiom`
 /// / `unresolved`. This is the load-bearing complement to
 /// `--bridge-discharge` (which only checks the immediate
 /// apply): `--apply-graph` follows the chain across `_full`
 /// forms and stdlib delegates so a placeholder leak deep in
 /// the chain surfaces. Exits non-zero when any theorem's
 /// composition has `placeholder_axiom > 0` or
 /// `unresolved > 0` — those theorems are not yet L4 load-
 /// bearing.
        #[clap(long = "apply-graph")]
        apply_graph: bool,

 /// Enumerate the ε-distribution (Actic / DC coordinate) of the
 /// corpus — the dual of `--framework-axioms`. Prints every
 /// `@enact(epsilon = "...")` marker grouped by ε-primitive
 /// . Exits non-zero if any malformed marker is
 /// found (unknown primitive or missing `epsilon = ...` arg).
        #[clap(long)]
        epsilon: bool,

        /// Report framework labels, their maximum, and the contribution of
        /// @verify. Unknown frameworks and meta-classifiers have no numeric
        /// label. A label does not prove the minimum depth of a judgment.
        ///
        /// Bare `verum audit` includes this report unless --no-coord is set.
        /// Use --coord alone to skip the dependency audit. JSON schema 3.
        #[clap(long)]
        coord: bool,

 /// skip the per-theorem coord audit
 /// that bare `verum audit` runs by default. Honoured only
 /// in the default (no-specific-audit-flag) dispatch path —
 /// other specific audit modes ignore it.
        #[clap(long)]
        no_coord: bool,

 /// Articulation Hygiene audit: walk every type and function
 /// declaration, classify each self-referential surface form
 /// against the hygiene table, and report the (Φ, κ, t)
 /// factorisation for each. Detects inductive, coinductive,
 /// higher-inductive, newtype, @recursive, and @corecursive
 /// surfaces.
        #[clap(long)]
        hygiene: bool,

 /// Articulation Hygiene strict enforcement: walk every
 /// top-level free function body and reject raw `self`
 /// occurrences with `E_HYGIENE_UNFACTORED_SELF`. Methods
 /// (functions with a self-receiver param) are skipped —
 /// `self` is bound there. Exits non-zero on any violation;
 /// safe to wire into CI.
        #[clap(long)]
        hygiene_strict: bool,

 /// OWL 2 classification hierarchy audit: walk every
 /// Owl2*Attr in the project, build the
 /// classification graph (subclass closure + equivalence
 /// partition + disjointness pairs + property characteristics
 /// + has-key constraints), detect cycles and disjoint /
 /// subclass conflicts, and emit a graph-aware report. Exits
 /// non-zero on any cycle or violation.
        #[clap(long)]
        owl2_classify: bool,

 /// Framework-compatibility audit walk every
 /// `@framework(corpus, ...)` marker in the project, collect
 /// the distinct corpus identifiers, and check the well-known
 /// incompatibility matrix (uip ⊥ univalence, anti_classical
 /// ⊥ classical_lem, etc.). Each match prints the conflict
 /// reason + literature citation. Exits non-zero if any
 /// incompatible pair is found — the project's axiom bundle
 /// would derive False, breaking every theorem.
        #[clap(long)]
        framework_conflicts: bool,

 /// foundation-profiles audit:
 /// classify every `@framework(<name>, "<citation>")` marker
 /// by its underlying logical foundation (ZFC family / MLTT
 /// / HoTT / Cubical / CIC) using the `verum_kernel::
 /// foundation_profile::FoundationDistribution` analyzer.
 /// Reports per-foundation citation counts, lists unresolved
 /// framework names, and detects cross-foundation conflicts
 /// (UIP ⊥ univalence). Exits non-zero on any conflict.
 ///
 /// Output: `target/audit-reports/foundation-profiles.json`.
        #[clap(long)]
        foundation_profiles: bool,

 /// accessibility audit (item 4):
 /// walk every `@enact(...)` / EpsilonOf marker in the
 /// project, cross-reference against `@accessibility(λ)`
 /// annotations (per Diakrisis Axi-4 λ-accessibility
 /// premise), and surface any unannotated EpsilonOf site.
 /// Exit non-zero when at least one missing annotation is
 /// found (CI gate). This closes the Axi-4 defect from
 /// by making the framework-author's
 /// accessibility certification a checkable invariant.
        #[clap(long)]
        accessibility: bool,

 /// 108.T round-trip audit: for every theorem citing the
 /// AC/OC duality (Diakrisis 108.T) or its `core.theory_interop.
 /// bridges.oc_dc_bridge` round-trip, classify the canonical
 /// round-trip status as Decidable / SemiDecidable / Undecidable
 /// per the operational coherence layer. Emits one entry per
 /// theorem to `audit-reports/round-trip.json`. Finitely-
 /// axiomatized theorems must be 100% Decidable to clear the
 /// corpus acceptance gate (T5.2).
        #[clap(long)]
        round_trip: bool,

 /// Operational coherence audit: for every `@verify(coherent)`
 /// or `@verify(coherent_static / coherent_runtime)` theorem,
 /// validate the bidirectional α-cert ⟺ ε-cert correspondence
 /// per the Coherent verification rule family. Emits one entry
 /// per theorem to `audit-reports/coherent.json`. Currently
 /// reports a Status::Pending verdict pending the full coherent-
 /// rule kernel implementation (T2.2); the audit surface itself
 /// is stable so CI dashboards can pre-wire it.
        #[clap(long)]
        coherent: bool,

        /// Classify declared framework labels and verification annotations.
        /// Unclassified citations are counted separately. A declaration
        /// with @verify but no @framework citation fails the audit.
        /// This is a metadata check. JSON schema 2.
        #[clap(long)]
        coord_consistency: bool,

 /// Framework-soundness audit (M4.A): walks every
 /// `public axiom` in the project and classifies its
 /// proposition (the parser's requires-AND-ensures
 /// conjunction) as `sound` (has propositional content) or
 /// `trivial-placeholder` (just `true` literal).
 ///
 /// Mirrors the kernel-side K-FwAx
 /// `SubsingletonRegime::ClosedPropositionOnly` gate at
 /// corpus-audit time. Emits to
 /// `audit-reports/framework-soundness.json` (schema_v=1) +
 /// non-zero exit if any axiom is misclassified.
        #[clap(long)]
        framework_soundness: bool,

 /// HTT (Lurie 2009) mechanisation roadmap audit. Emits
 /// per-section coverage table sourced from
 /// `verum_kernel::mechanisation_roadmap::htt_roadmap()`.
 /// Each entry has status Mechanised / Partial / AxiomCited /
 /// Pending plus the kernel module(s) that discharge it.
        #[clap(long)]
        htt_roadmap: bool,

 /// Adámek-Rosický 1994 mechanisation roadmap audit. Emits
 /// per-section coverage table sourced from
 /// `verum_kernel::mechanisation_roadmap::adamek_rosicky_roadmap()`.
        #[clap(long)]
        ar_roadmap: bool,

 /// Cross-format CI hard gate audit. Lists the four
 /// required export formats (Coq, Lean4, Isabelle, Dedukti)
 /// with their replay commands per
 /// `verum_kernel::cross_format_gate::format_replay_command`.
        #[clap(long)]
        cross_format: bool,

 /// Kernel intrinsic dispatch audit. Lists every kernel_*
 /// dispatcher backing a `kernel_*` axiom in
 /// `core/proof/kernel_bridge.vr`. Used to verify the
 /// Verum-side bridge ↔ Rust-side kernel-function coupling
 /// is complete.
        #[clap(long)]
        kernel_intrinsics: bool,

 /// Kernel-discharged-axioms audit. Walks every
 /// `@kernel_discharge("<intrinsic>")` attribute in the
 /// project, verifies the cited dispatcher name appears in
 /// `verum_kernel::intrinsic_dispatch::available_intrinsics()`.
 /// Exits non-zero on any unmatched citation. Surfaces the
 /// trusted-base-shrinkage cross-link in machine-checkable form.
        #[clap(long)]
        kernel_discharged_axioms: bool,

 /// Attribute-registry export. Emits every attribute the compiler
 /// actually knows, with its targets and arity. The registry was
 /// previously unreadable from outside the compiler, which is how
 /// documentation came to teach an attribute (`@logic`) that no
 /// parser, grammar or registry entry ever defined. Consumers —
 /// docs checks, editor tooling, linters — can now derive the set
 /// instead of restating it.
        #[clap(long)]
        attribute_registry: bool,

 /// Verify-ladder audit. Walks every `@verify(strategy)`
 /// annotation, projects to its ν-ordinal, classifies dispatch
 /// status (implemented / fallback / pending), and verifies the
 /// strict-ν-monotonicity invariant. Exits non-zero on any
 /// monotonicity violation.
        #[clap(long)]
        verify_ladder: bool,

 /// Manifest-coverage audit (#290): enumerate every
 /// `Verum.toml` manifest field, report its wiring status
 /// (load-bearing / partial / forward-looking), and emit a
 /// JSON report at `target/audit-reports/manifest-coverage.json`.
 /// Load-bearing inert-defense gate: any future PR that adds
 /// a manifest field without wiring it produces a
 /// `forward-looking` row pointing at the closure follow-up
 /// task. CI consumers can grep `is_wired:false` rows to
 /// know what's pending.
        #[clap(long = "manifest-coverage")]
        manifest_coverage: bool,

 /// MLS-coverage audit (#296): walk the project's .vr files
 /// counting classified functions, classified parameters,
 /// `@declassify` boundaries, and sink-context consumers
 /// (Logger / FS / Network / etc.). Emits JSON to
 /// `target/audit-reports/mls-coverage.json`. Useful for
 /// security-review dashboards and CI gates that track
 /// classification growth in regulated-environment codebases.
        #[clap(long = "mls-coverage")]
        mls_coverage: bool,

        /// Inventory top-level proofs and axioms by syntax. This does not
        /// replay certificates or determine trusted dependencies. With
        /// --format json, print the inventory to stdout. Exit nonzero on
        /// parse failures or rejected declarations.
        #[clap(long)]
        proof_honesty: bool,

 /// Bridge-admit footprint audit (M-EXPORT V2 / K-Round-Trip):
 /// walk every public theorem / lemma / corollary, lift the
 /// proof body to a CoreTerm, run
 /// `verum_kernel::round_trip::enumerate_bridge_admits`, and
 /// emit a per-theorem footprint of which Diakrisis preprint
 /// admits the proof relies on (16.10 confluence, 16.7
 /// quotient canonical-rep, 14.3 cohesive-adjunction unit/counit).
 ///
 /// Empty footprint = decidable corpus. Non-empty = trusted-
 /// boundary surface: external reviewers see every reliance
 /// on a preprint-blocked result without re-walking the
 /// kernel by hand. Schema_v=1 JSON when --format json.
        #[clap(long)]
        bridge_admits: bool,

 /// Output format for the audit report: `plain` (default, human-
 /// readable) or `json` (machine-parseable, stable schema).
 ///
 /// The `json` format is suitable for CI dashboards and
 /// supply-chain enforcement — e.g. fail the build if a PR
 /// introduces a new framework-axiom dependency.
        #[clap(long, value_name = "FORMAT", default_value = "plain")]
        format: String,
    },

    /// Export typed IR or an ontology; unsupported foreign proof targets fail before writing
    #[command(display_order = 400)]
    Export {
 /// Target format: `typed-ir` (versioned typed AST) or `owl2-fs`
 /// (ontology). Foreign proof targets `dedukti`, `coq`, `lean`,
 /// `agda`, and `metamath` are recognized but rejected: exact
 /// statement-preserving proof translation is unavailable.
        #[clap(long, value_name = "FORMAT")]
        to: String,
 /// Required source file for `typed-ir`. Ontology export walks
 /// the project and does not use this argument.
        #[clap(value_name = "FILE")]
        input: Option<std::path::PathBuf>,
 /// Output file path. Defaults to `<source>.vtir` for typed IR
 /// or `certificates/owl2-fs/export.ofn` for the ontology.
        #[clap(long, short, value_name = "PATH")]
        output: Option<std::path::PathBuf>,
 /// Emit an ontology provenance sidecar at
 /// `<output>.provenance.json`. Provenance records attribution,
 /// not a checked theorem. This flag does not enable foreign
 /// proof export and is not used by `typed-ir`.
        #[clap(long)]
        with_provenance: bool,
    },

    /// Alias for `export`, with the same format restrictions and proof refusal
    #[command(display_order = 401)]
    ExportProofs {
 /// Target: `typed-ir` or `owl2-fs`. Foreign proof targets
 /// `dedukti`, `coq`, `lean`, `agda`, and `metamath` fail before
 /// creating or replacing output files.
        #[clap(long, value_name = "FORMAT")]
        to: String,
 /// Required source file for `typed-ir`; unused by ontology export.
        #[clap(value_name = "FILE")]
        input: Option<std::path::PathBuf>,
 /// Output file path. Defaults to `<source>.vtir` for typed IR
 /// or `certificates/owl2-fs/export.ofn` for the ontology.
        #[clap(long, short, value_name = "PATH")]
        output: Option<std::path::PathBuf>,
 /// Emit ontology provenance, not proof authority. Does not
 /// enable unsupported formats; unused by `typed-ir`.
        #[clap(long)]
        with_provenance: bool,
    },

    /// Extract executable programs from constructive proofs
    #[command(display_order = 402)]
    Extract {
 /// Optional explicit input `.vr` path. When absent, all `.vr`
 /// files under the project's manifest directory are scanned.
        input: Option<std::path::PathBuf>,
 /// Output directory (defaults to `extracted/`).
        #[clap(long, short, value_name = "PATH")]
        output: Option<std::path::PathBuf>,
    },

    /// Import knowledge-base formats (e.g. OWL 2)
    #[command(display_order = 403)]
    Import {
 /// Source format: `owl2-fs` (also `ofn`).
        #[clap(long, value_name = "FORMAT")]
        from: String,
 /// Input path. Required.
        input: std::path::PathBuf,
 /// Output `.vr` path (defaults to `<input>.vr`).
        #[clap(long, short, value_name = "PATH")]
        output: Option<std::path::PathBuf>,
    },

    /// Display the dependency tree
    #[command(display_order = 4)]
    Tree {
 /// Show duplicate dependencies
        #[clap(long)]
        duplicates: bool,
 /// Maximum depth to display
        #[clap(long)]
        depth: Option<usize>,
    },

    /// Manage the workspace
    #[command(display_order = 5)]
    #[clap(subcommand)]
    Workspace(WorkspaceCommands),

    /// Stdlib precompile / inspection
    #[command(display_order = 502)]
    Stdlib {
        #[clap(subcommand)]
        sub: StdlibSub,
    },

    /// Cog precompile / inspection
    #[command(display_order = 500)]
    Cog {
        #[clap(subcommand)]
        sub: CogSub,
    },

    /// Generate shell completion scripts
    #[command(display_order = 706)]
    Completions {
 /// Shell to generate completions for.
        #[clap(value_enum)]
        shell: clap_complete::Shell,
    },

    /// Show the resolved language-feature set
    #[command(display_order = 7)]
    Config {
        #[clap(subcommand)]
        command: ConfigCommands,
    },

    /// Show formal-verification engine capabilities
    #[command(display_order = 311)]
    #[clap(name = "smt-info")]
    SmtInfo {
 /// Output as machine-readable JSON instead of human-readable text.
        #[clap(long)]
        json: bool,
    },

    /// Show recent verification routing statistics
    #[command(display_order = 312)]
    #[clap(name = "smt-stats")]
    SmtStats {
 /// Output as JSON instead of formatted report.
        #[clap(long)]
        json: bool,
 /// Reset statistics after printing.
        #[clap(long)]
        reset: bool,
    },

    /// ATS-V Architectural Type System operations
    #[command(display_order = 606)]
    Arch {
        #[clap(subcommand)]
        cmd: ArchCommands,
    },
}

// These two commands have a long-only --verbose that shadows the
// global -v/--verbose. Clap propagates globals before invoking a deferred
// argument builder, so their local definitions must exist at registration.
#[derive(Subcommand)]
#[command(defer = false)]
enum LocalVerboseCommands {
    /// Format source code
    #[command(display_order = 200)]
    Fmt {
        #[clap(long)]
        check: bool,
        #[clap(long)]
        verbose: bool,
 /// Read source from stdin and write the formatted output to
 /// stdout. The standard editor format-on-save plumbing
 /// (rustfmt, gofmt, prettier, ruff format -). Mutually
 /// exclusive with `--check`.
        #[clap(long)]
        stdin: bool,
 /// Filename hint for stdin mode — used for diagnostics and
 /// future config resolution. The file at this path is *not*
 /// read.
        #[clap(long, value_name = "PATH")]
        stdin_filename: Option<Text>,
 /// Worker thread count for the parallel file scanner. `0`
 /// = sequential. Default uses `rayon::current_num_threads()`.
        #[clap(long, value_name = "N")]
        threads: Option<usize>,
 /// Behaviour when a file fails to parse:
 /// - `fallback` (default): silently apply whitespace
 /// normalisation; warn.
 /// - `skip`: leave the file untouched; warn.
 /// - `error`: leave the file untouched; fail the run.
        #[clap(long, value_name = "MODE")]
        on_parse_error: Option<Text>,
 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

    /// Show version information
    #[command(display_order = 604)]
    Version {
        #[clap(long)]
        verbose: bool,
    },
}

#[derive(Subcommand)]
enum ArchCommands {
    /// Answer "what may the code at this path do?" — the inferred
    /// capability surface (row-solved, transitive), the
    /// `@arch_module` pin, and the two-direction judgment between
    /// them. `--json` is the append-only machine contract
    /// for coding agents (the ask → patch → diff cycle).
    Query {
        /// Path to a `.vr` file to query.
        #[clap(long = "at", value_name = "FILE")]
        at: std::path::PathBuf,
        /// Emit the machine-readable JSON report.
        #[clap(long)]
        json: bool,
    },
 /// Show structured architectural type information for a cog.
 /// Per spec §32.4: outputs `Shape` + anti-pattern violations
 /// + suggestions in human-friendly plain text or
 /// machine-readable JSON.
 ///
 /// In (current), without ATS-V phase wiring, the
 /// command returns the default Shape with the canonical
 /// anti-pattern catalog roster. After , it consumes
 /// the cog's actual `@arch_module(...)` declaration and runs
 /// per-cog dispatch.
    Explain {
 /// Cog or module path to explain. Currently a stub
 /// argument — wiring resolves it against the
 /// project's cog graph.
        cog: Option<String>,
 /// Output format: `plain` (human) or `json` (agent).
        #[clap(long, default_value = "plain")]
        format: String,
    },
 /// List the canonical anti-pattern catalog with stable RFC
 /// codes ATS-V-AP-NNN. Equivalent to `verum audit
 /// --arch-discharges` filtered to the catalog table.
    Catalog {
 /// Output format: `plain` (human) or `json` (agent).
        #[clap(long, default_value = "plain")]
        format: String,
 /// Filter to MTAC patterns only (AP-027..032).
        #[clap(long)]
        mtac_only: bool,
 /// Filter by season (1 or 2).
        #[clap(long, value_name = "N")]
        season: Option<u8>,
    },
 /// Check ATS-V architectural type invariants on a .vr file.
 /// end-to-end: parses the file, walks every module
 /// declaration, extracts @arch_module(...) attributes, runs
 /// the canonical 32-pattern catalog, and reports violations.
 /// Per spec §11.4 — backward-compat: modules без аннотации
 /// pass vacuously (default Shape).
    Check {
 /// Path to a .vr file (or `-` for stdin).
        file: String,
 /// Output format: `plain` (human) or `json` (agent).
        #[clap(long, default_value = "plain")]
        format: String,
 /// Strict mode: warnings → errors, missing CVE-closure → error.
        #[clap(long)]
        strict: bool,
    },
}

#[derive(Subcommand)]
enum ConfigCommands {
 /// Print the resolved feature set (human-readable or JSON).
    Show {
 /// Emit machine-readable JSON.
        #[clap(long)]
        json: bool,

 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },

 /// Validate verum.toml without building — check for invalid values,
 /// inconsistent combinations, and typos.
    Validate {
 /// Language-feature overrides (applied on top of verum.toml).
        #[clap(flatten)]
        feature_overrides: feature_overrides::LanguageFeatureOverrides,
    },
}

#[derive(Subcommand)]
enum CubicalSub {
 /// List every primitive with a one-line semantics summary.
 /// Optional `--category` filters to one of: identity / path_ops /
 /// induction / transport / composition / glue / universe.
    Primitives {
        #[clap(long)]
        category: Option<String>,
        #[clap(long, default_value = "plain")]
        output: String,
    },
 /// Full structured doc for a single primitive.
    Explain {
        name: String,
        #[clap(long, default_value = "plain")]
        output: String,
    },
 /// List every computation / reduction rule.
    Rules {
        #[clap(long, default_value = "plain")]
        output: String,
    },
 /// Parse + validate a face formula (e.g. `i = 0 ∧ j = 1`).
    Face {
        formula: String,
        #[clap(long, default_value = "plain")]
        output: String,
    },
}

#[derive(Subcommand)]
enum CogRegistrySub {
    Publish {
        #[clap(long, value_name = "FILE")]
        manifest: PathBuf,
        #[clap(long, value_name = "DIR")]
        root: Option<PathBuf>,
        #[clap(long, value_name = "ID", default_value = "local")]
        registry_id: String,
        #[clap(long, default_value = "plain")]
        output: String,
    },
    Lookup {
        #[clap(long)]
        name: String,
        #[clap(long)]
        version: String,
        #[clap(long, value_name = "DIR")]
        root: Option<PathBuf>,
        #[clap(long, value_name = "ID", default_value = "local")]
        registry_id: String,
        #[clap(long, default_value = "plain")]
        output: String,
    },
    Search {
        #[clap(long, value_name = "SUBSTRING")]
        name: Option<String>,
        #[clap(long, value_name = "DOI")]
        paper_doi: Option<String>,
        #[clap(long, value_name = "TAG")]
        framework: Option<String>,
        #[clap(long, value_name = "NAME")]
        theorem: Option<String>,
        #[clap(long, value_name = "KIND")]
        require_attestation: Option<String>,
        #[clap(long, value_name = "DIR")]
        root: Option<PathBuf>,
        #[clap(long, value_name = "ID", default_value = "local")]
        registry_id: String,
        #[clap(long, default_value = "plain")]
        output: String,
    },
    Verify {
        #[clap(long)]
        name: String,
        #[clap(long)]
        version: String,
        #[clap(long, value_name = "DIR")]
        root: Option<PathBuf>,
        #[clap(long, value_name = "ID", default_value = "local")]
        registry_id: String,
        #[clap(long, default_value = "plain")]
        output: String,
    },
    Consensus {
        #[clap(long)]
        name: String,
        #[clap(long)]
        version: String,
 /// Repeatable: each mirror is a separate registry root.
        #[clap(long, value_name = "DIR")]
        mirror: Vec<PathBuf>,
        #[clap(long, default_value = "plain")]
        output: String,
    },
 /// Seed an in-process registry with a demo cog and dump its
 /// metadata. Useful for the docs generator + tutorial walks.
    SeedDemo {
        #[clap(long, default_value = "plain")]
        output: String,
    },
}

#[derive(Subcommand)]
enum CertReplaySub {
    Replay {
        #[clap(long)]
        backend: String,
 /// Read the cert from a JSON file (preferred for real
 /// proofs). Mutually exclusive with `--format` /
 /// `--theory` / `--conclusion` / `--body`.
        #[clap(long, value_name = "FILE")]
        cert: Option<PathBuf>,
 /// Inline cert: format tag.
        #[clap(long, default_value = "")]
        format: String,
 /// Inline cert: SMT-LIB theory.
        #[clap(long, default_value = "")]
        theory: String,
 /// Inline cert: theorem-shaped conclusion.
        #[clap(long, default_value = "")]
        conclusion: String,
 /// Inline cert: raw cert body.
        #[clap(long, default_value = "")]
        body: String,
        #[clap(long, default_value = "plain")]
        output: String,
    },
    CrossCheck {
 /// Replay verifier to invoke. Repeatable. When omitted, runs
 /// every configured verification replay engine plus the always-on
 /// kernel-only baseline.
        #[clap(long, value_name = "NAME")]
        backend: Vec<String>,
        #[clap(long, value_name = "FILE")]
        cert: Option<PathBuf>,
        #[clap(long, default_value = "")]
        format: String,
        #[clap(long, default_value = "")]
        theory: String,
        #[clap(long, default_value = "")]
        conclusion: String,
        #[clap(long, default_value = "")]
        body: String,
 /// Require every requested replay to accept. Structural inspection,
 /// absent adapters and missing tools never establish proof authority.
        #[clap(long)]
        require_consensus: bool,
        #[clap(long, default_value = "plain")]
        output: String,
    },
    Formats {
        #[clap(long, default_value = "plain")]
        output: String,
    },
    Backends {
        #[clap(long, default_value = "plain")]
        output: String,
    },
}

#[derive(Subcommand)]
enum BenchmarkSub {
 /// Run the suite against a single system and emit raw results.
    Run {
        #[clap(long)]
        system: String,
        #[clap(long, default_value = "default")]
        suite_name: String,
        #[clap(long, value_name = "NAME")]
        theorem: Vec<String>,
        #[clap(long, default_value = "plain")]
        format: String,
    },
 /// Run the suite against multiple systems and emit a
 /// comparison matrix. Without any `--system` flag, runs all
 /// five canonical systems.
    Compare {
        #[clap(long, value_name = "NAME")]
        system: Vec<String>,
        #[clap(long, default_value = "default")]
        suite_name: String,
        #[clap(long, value_name = "NAME")]
        theorem: Vec<String>,
        #[clap(long, default_value = "plain")]
        format: String,
    },
 /// List every supported metric with its `higher_is_better`
 /// direction.
    Metrics {
        #[clap(long, default_value = "plain")]
        format: String,
    },
}

#[derive(Subcommand)]
enum ProofReplSub {
 /// Run a batch of REPL commands non-interactively. Commands
 /// can come from a file (`--commands`) and / or repeated
 /// `--cmd` flags; both are concatenated in CLI order.
 ///
 /// Command-script syntax (one per line):
 /// - `apply <tactic>` — apply a tactic. Bare lines are
 /// also treated as `apply <line>`.
 /// - `undo` / `redo` / `status` / `show-goals` /
 /// `show-context` / `visualise` — REPL navigation.
 /// - `hint` (default 5) / `hint <N>` — proposed next steps.
 /// - `# comment` — skipped.
 /// - blank line — skipped.
    Batch {
        #[clap(long)]
        theorem: String,
        #[clap(long)]
        goal: String,
 /// Lemmas in scope (`name:::signature[:::lineage]`,
 /// repeatable).
        #[clap(long, value_name = "NAME:::SIGNATURE[:::LINEAGE]")]
        lemma: Vec<String>,
 /// Read commands from a file.
        #[clap(long, value_name = "FILE")]
        commands: Option<PathBuf>,
 /// Inline command. Repeatable — concatenated after
 /// `--commands` content.
        #[clap(long = "cmd", value_name = "LINE")]
        cmd: Vec<String>,
        #[clap(long, default_value = "plain")]
        format: String,
    },
 /// Apply a sequence of tactics and emit the resulting proof
 /// tree as Graphviz DOT (suitable for `dot -Tsvg`). Non-zero
 /// exit on any kernel rejection.
    Tree {
        #[clap(long)]
        theorem: String,
        #[clap(long)]
        goal: String,
        #[clap(long, value_name = "NAME:::SIGNATURE[:::LINEAGE]")]
        lemma: Vec<String>,
 /// Tactic to apply. Repeatable; ordered as on the CLI.
        #[clap(long, value_name = "TACTIC")]
        apply: Vec<String>,
    },
}

#[derive(Subcommand)]
enum LlmTacticSub {
    Propose {
        #[clap(long)]
        theorem: String,
        #[clap(long)]
        goal: String,
        #[clap(long, value_name = "NAME:::SIGNATURE")]
        lemma: Vec<String>,
        #[clap(long, value_name = "NAME:TYPE")]
        hyp: Vec<String>,
        #[clap(long, value_name = "STEP")]
        history: Vec<String>,
        #[clap(long, default_value = "mock")]
        model: String,
        #[clap(long)]
        hint: Option<String>,
        #[clap(long)]
        persist: bool,
        #[clap(long, value_name = "PATH")]
        audit: Option<PathBuf>,
        #[clap(long, default_value = "plain")]
        format: String,
    },
    AuditTrail {
        #[clap(long, value_name = "PATH")]
        audit: Option<PathBuf>,
        #[clap(long, default_value = "plain")]
        format: String,
    },
    Models {
        #[clap(long, default_value = "plain")]
        format: String,
    },
}

#[derive(Subcommand)]
enum DocRenderSub {
 /// Render the corpus as a single document.
    Render {
 /// Output format: `markdown`, `md`, `latex`, `tex`, `html`.
        #[clap(long, default_value = "markdown")]
        format: String,
 /// Write to this path instead of stdout.
        #[clap(long)]
        out: Option<PathBuf>,
 /// Restrict to public-visibility declarations only.
        #[clap(long)]
        public: bool,
    },
 /// Export the citation graph (citing → cited).
    Graph {
 /// `dot` (Graphviz) or `json` (edge list).
        #[clap(long, default_value = "dot")]
        format: String,
        #[clap(long)]
        public: bool,
    },
 /// Audit broken cross-references; non-zero exit on any dangling
 /// citation. CI-friendly.
    CheckRefs {
        #[clap(long, default_value = "plain")]
        format: String,
        #[clap(long)]
        public: bool,
    },
}

#[derive(Subcommand)]
enum CacheClosureSub {
 /// Show summary stats: entries, size, hit ratio.
    Stat {
        #[clap(long)]
        root: Option<String>,
        #[clap(long, default_value = "plain")]
        format: String,
    },
 /// List every theorem name currently cached.
    List {
        #[clap(long)]
        root: Option<String>,
        #[clap(long, default_value = "plain")]
        format: String,
    },
 /// Print a single record (fingerprint + verdict).
    Get {
        theorem: String,
        #[clap(long)]
        root: Option<String>,
        #[clap(long, default_value = "plain")]
        format: String,
    },
 /// Remove every cache entry. Idempotent.
    Clear {
        #[clap(long)]
        root: Option<String>,
        #[clap(long, default_value = "plain")]
        format: String,
    },
 /// Probe the cache: report Skip / Recheck for the given fingerprint.
    Decide {
        theorem: String,
 /// Theorem signature payload (hashed by the cache). Pass any
 /// stable serialisation of the elaborated signature.
        #[clap(long)]
        signature: String,
 /// Proof body payload.
        #[clap(long)]
        body: String,
 /// Repeated `--cite <citation>` for transitive @framework
 /// citations; sorted+deduped before hashing.
        #[clap(long = "cite")]
        cite: Vec<String>,
 /// Override the kernel version reported in the fingerprint
 /// (defaults to the running `verum_kernel::VVA_VERSION`).
        #[clap(long)]
        kernel_version: Option<String>,
        #[clap(long)]
        root: Option<String>,
        #[clap(long, default_value = "plain")]
        format: String,
    },
}

#[derive(Subcommand)]
enum TacticSub {
 /// List every combinator in the canonical catalogue with a
 /// one-line semantics summary.
    List {
        #[clap(long, default_value = "plain")]
        format: String,
 /// Restrict to a single category (identity / composition /
 /// control / focus / forward).
        #[clap(long)]
        category: Option<String>,
    },
 /// Print the full structured doc for a single combinator.
    Explain {
        name: String,
        #[clap(long, default_value = "plain")]
        format: String,
    },
 /// List the canonical algebraic-law inventory.
    Laws {
        #[clap(long, default_value = "plain")]
        format: String,
    },
}

#[derive(Subcommand)]
enum HooksCommands {
 /// Install `.git/hooks/pre-commit` running `verum lint --since
 /// HEAD --severity error` and `verum fmt --check`.
    Install {
 /// Overwrite an existing hook even if it isn't
 /// verum-managed. Without this flag, install refuses to
 /// clobber a hand-authored or third-party hook.
        #[clap(long)]
        force: bool,
    },
 /// Remove the verum-managed pre-commit hook. Refuses to remove
 /// hooks that don't carry our header marker.
    Uninstall,
 /// Report whether the hook is installed and whether we manage it.
    Status,
}

#[derive(Subcommand)]
enum DepsCommands {
    Add {
        name: Text,
        #[clap(long)]
        version: Option<Text>,
        #[clap(long)]
        dev: bool,
        #[clap(long)]
        build: bool,
    },
    Remove {
        name: Text,
        #[clap(long)]
        dev: bool,
        #[clap(long)]
        build: bool,
    },
    Update {
        package: Option<Text>,
    },
    List {
        #[clap(long)]
        tree: bool,
    },
}

#[derive(Subcommand)]
enum PackageCommands {
    Publish {
        #[clap(long)]
        dry_run: bool,
        #[clap(long)]
        allow_dirty: bool,
    },
    Search {
        query: Text,
        #[clap(long, default_value = "10")]
        limit: usize,
    },
    Install {
        name: Text,
        #[clap(long)]
        version: Option<Text>,
    },
}

#[derive(Subcommand)]
enum StdlibSub {
    /// Type-check named modules against the stdlib declarations for this target.
    Check {
        /// Fully qualified source module names, such as core.cli.error.
        #[clap(required = true, value_name = "MODULE")]
        modules: Vec<Text>,
        /// Directory containing the stdlib's mod.vr. Defaults to the workspace core/.
        #[clap(long, value_name = "DIR")]
        stdlib_path: Option<std::path::PathBuf>,
        /// Select source declarations and bodies for this target. Defaults to the host.
        #[clap(long, value_name = "TRIPLE")]
        target: Option<Text>,
        /// Maximum parallel module checks.
        #[clap(long, value_name = "N")]
        threads: Option<std::num::NonZeroUsize>,
    },

    /// Precompile `core/` to a `.vbca` archive embedded into the
    /// compiler binary at build time (Phase 4 of the precompiled-
    /// stdlib epic). Default output path is
    /// `target/precompiled-stdlib/runtime.vbca`. Stdlib path defaults
    /// to the current workspace's `core/` directory; pass
    /// `--stdlib-path` to select a source tree without a workspace.
    Precompile {
        /// Select a `core/` source tree, independently of workspace discovery.
        /// When omitted, walk up from cwd to find the workspace's `core/`.
        #[clap(long, value_name = "DIR")]
        stdlib_path: Option<std::path::PathBuf>,

        /// Output `.vbca` path. Defaults to `target/precompiled-stdlib/runtime.vbca`
        /// under cwd for an explicit source, otherwise under the detected workspace.
        #[clap(long, short = 'o', value_name = "FILE")]
        out: Option<std::path::PathBuf>,

        /// Target triple. Must match the archive producer's build target.
        #[clap(long, value_name = "TRIPLE")]
        target: Option<String>,

        /// Maximum source-admission workers; 1 selects sequential checking.
        /// Defaults to the compiler's available-parallelism setting.
        #[clap(long, value_name = "N")]
        threads: Option<std::num::NonZeroUsize>,

        /// Include progress and a machine-readable list of unavailable operations on stderr.
        #[clap(long)]
        verbose: bool,
    },

    /// Install the Verum stdlib SDK source tree to
    /// `~/.verum/sdk-<blake3-prefix>/core/`.  Pairs with the
    /// production verum binary's embedded archive so source-walking
    /// dev tools (`verum audit`, LSP, debugger) consume source from
    /// disk instead of an embedded copy.  Lookup keyed by blake3
    /// prefix — drift between binary and SDK surfaces as
    /// `SdkVersionMismatch` rather than silent stale-source.
    Install {
        /// Source directory containing `core/` (or pass `core/`
        /// directly).  Defaults to the workspace `core/` auto-
        /// detected by walking up from cwd.
        #[clap(long, value_name = "DIR")]
        from: Option<std::path::PathBuf>,

        /// Reinstall even when an SDK at the same blake3 prefix
        /// already exists.  Without this flag, an existing install
        /// short-circuits with a notice — content-addressed installs
        /// are intentionally idempotent.
        #[clap(long)]
        force: bool,

        /// Verbose progress output.
        #[clap(long)]
        verbose: bool,
    },

    /// Verify the on-disk SDK matches the verum binary's embedded
    /// archive prefix.  Re-computes the source-tree blake3 to
    /// detect tampering / partial installs.  Exits non-zero on
    /// mismatch — useful for CI gates.
    Verify {
        /// Verbose progress output.
        #[clap(long)]
        verbose: bool,
    },

    /// List every installed Verum SDK under `~/.verum/`.  Marks the
    /// install whose blake3 prefix matches the running binary.
    List {
        /// Verbose output (manifest details per install).
        #[clap(long)]
        verbose: bool,
    },
}

#[derive(Subcommand)]
enum CogSub {
    /// Precompile a local Verum cog to a `.vbca` archive (Phase 12
    /// of the precompiled-stdlib epic). Reads `Verum.toml` for cog
    /// name + version, walks the source tree, runs the same global-
    /// registration pipeline used for stdlib precompile, and writes
    /// the archive to the canonical registry-naming-convention path
    /// `<cog>/target/cog-vbca/<name>-<version>-verum-<compiler>.vbca`.
    /// Override the output via `--out`.
    Precompile {
        /// Cog directory containing `Verum.toml`. Defaults to the
        /// current working directory.
        #[clap(long, value_name = "DIR")]
        cog_dir: Option<std::path::PathBuf>,

        /// Output `.vbca` path. Defaults to the canonical
        /// `target/cog-vbca/<name>-<version>-verum-<compiler>.vbca`
        /// inside the cog directory.
        #[clap(long, short = 'o', value_name = "FILE")]
        out: Option<std::path::PathBuf>,

        /// Target triple to compile for. `None` = host triple.
        /// Cross-compile matrix builds (Phase 12b) iterate this axis.
        #[clap(long, value_name = "TRIPLE")]
        target: Option<String>,

        /// Verbose progress output.
        #[clap(long)]
        verbose: bool,
    },

    /// Verify a registry-distributed `.vbca` is byte-identical to
    /// the output of locally precompiling its source (Phase 15 of
    /// the precompiled-stdlib epic).  Detects registry tampering
    /// and reproducibility regressions.
    ///
    /// Three modes:
    ///
    ///   1. Fully local: `--source-dir DIR --reference-vbca FILE`.
    ///   2. Tarball-mode: `--source-tar PATH --reference-vbca FILE`.
    ///   3. Remote: `<name>@<version> [--registry URL]` — fetch
    ///      both the source tarball and reference VBCA from the
    ///      registry, precompile locally, byte-compare.
    Reproduce {
        /// Cog spec `<name>@<version>`.  When set, missing source
        /// or reference paths are fetched from the registry.
        #[clap(value_name = "SPEC")]
        spec: Option<String>,

        /// Local pre-extracted source tree (must contain
        /// `Verum.toml`).  Mutually exclusive with `--source-tar`.
        #[clap(long, value_name = "DIR", conflicts_with = "source_tar")]
        source_dir: Option<std::path::PathBuf>,

        /// Local source tarball (`.tar.gz`) to extract before
        /// precompiling.  Mutually exclusive with `--source-dir`.
        #[clap(long, value_name = "TARBALL", conflicts_with = "source_dir")]
        source_tar: Option<std::path::PathBuf>,

        /// Reference `.vbca` archive to byte-compare against.
        /// When omitted, falls through to the registry fetcher
        /// using the spec.
        #[clap(long, value_name = "FILE")]
        reference_vbca: Option<std::path::PathBuf>,

        /// Override the registry base URL (defaults to
        /// `https://vcogs.io`).
        #[clap(long, value_name = "URL")]
        registry: Option<String>,

        /// Keep the working directory after the check completes
        /// (useful for post-mortem inspection).
        #[clap(long)]
        keep_workdir: bool,

        /// Verbose progress output.
        #[clap(long)]
        verbose: bool,
    },
}

#[derive(Subcommand)]
enum WorkspaceCommands {
 /// List workspace members
    List,
 /// Add a new member to workspace
    Add {
 /// Path to the new member
        path: Text,
    },
 /// Remove a member from workspace
    Remove {
 /// Name of the member to remove
        name: Text,
    },
 /// Run command in all workspace members
    Exec {
 /// Command to execute
        #[clap(last = true)]
        command: Vec<String>,
    },
}

fn main() {
    verum_compiler::compilation_metrics::invocation::begin();
    // Industrial crash reporter: panic hook + fatal-signal handlers +
    // breadcrumb-enriched structured reports to `~/.verum/crashes/`.
    verum_error::crash::install(verum_error::crash::CrashReporterConfig {
        app_version: env!("CARGO_PKG_VERSION").into(),
        build: build_identity::BUILD_IDENTITY,
        ..Default::default()
    });

    main_inner();
    verum_compiler::compilation_metrics::invocation::mark("main_return");
}

/// Read a disk script once, before deciding whether LLVM is needed. The
/// worker receives the same bytes, profile and cache identity on a miss.
fn prepare_file_run(
    command: Option<&Commands>,
    invocation: script::Invocation,
    worker: &native_worker::Request,
) -> Result<Option<commands::file::FileRun>> {
    let Some(Commands::Run {
        file: Some(path),
        eval: None,
        stdin_filepath: None,
        interp,
        aot,
        release,
        observation,
        args,
        feature_overrides,
        permission_flags,
        runtime_report,
        ..
    }) = command
    else {
        worker.dispatch(command, None)?;
        return Ok(None);
    };
    if path.as_str() == "-" || invocation.is_project_directory(path.as_str().as_ref()) {
        worker.dispatch(command, None)?;
        return Ok(None);
    }
    let started_at = observation.start_instant();
    let resolved = tier::resolve(
        *interp,
        *aot,
        feature_overrides.tier.as_ref(),
        tier::Tier::Interpret,
    )?;
    let explicit = resolved.explicit.then_some(match resolved.tier {
        tier::Tier::Interpret => 0,
        tier::Tier::Aot => 1,
    });
    feature_overrides::install(feature_overrides.clone());
    let run = commands::file::FileRun::read(
        path.as_str(),
        invocation,
        false,
        explicit,
        release.then_some(verum_compiler::options::BuildProfile::Release),
        permission_flags,
        started_at,
    )?;
    worker.dispatch(command, Some(&run))?;
    if runtime_report.runtime_report.is_none()
        && commands::file::try_fast_exec_cached_aot(&run, args, permission_flags, observation)?
    {
        process::exit(0);
    }
    Ok(Some(run))
}

/// True iff this CLI command may invoke LLVM native codegen (`VbcToLlvmLowering`).
///
/// Skipping `Target::initialize_native` for non-LLVM commands (`--version`,
/// `cache`, `check`, `fmt`, `lint`, `repl`, `lsp`, `studio`, Tier-0 scripts,
/// and cached AOT execve hits) eliminates ~10-15ms of eager startup cost
/// while still running LLVM init strictly on the main thread BEFORE spawning
/// `verum-main`, rayon workers, or verification threads whenever LLVM is used.
fn command_may_use_llvm(
    command: Option<&Commands>,
    prepared: Option<&commands::file::FileRun>,
) -> bool {
    if let Some(run) = prepared {
        return run.tier == tier::Tier::Aot;
    }
    match command {
        None => false,
        Some(Commands::Test { child, .. }) if child.native() => true,
        Some(Commands::Build { .. })
        | Some(Commands::Test { interp: false, .. })
        | Some(Commands::Watch { .. })
        | Some(Commands::Bench { .. })
        | Some(Commands::Benchmark { .. })
        | Some(Commands::Export { .. })
        | Some(Commands::Profile { .. }) => true,
        Some(Commands::Run {
            file,
            eval,
            interp,
            aot,
            feature_overrides,
            ..
        }) => {
            if *interp {
                return false;
            }
            if *aot {
                return true;
            }
            if let Some(selector) = feature_overrides.tier.as_deref() {
                return selector == "aot";
            }
            // Single-file / eval / stdin runs default to Tier-0 interpreter;
            // only directory/project runs may resolve an AOT manifest tier.
            if eval.is_some() {
                return false;
            }
            match file.as_deref() {
                Some("-") => false,
                Some(path) => std::path::Path::new(path).is_dir(),
                None => true,
            }
        }
        _ => false,
    }
}

/// Prepare inline `-e <code_or_expr>` source for script execution.
///
/// - Single pure expressions (`verum -e '21 * 2'`, `verum -e '"hi".len()'`)
///   are wrapped in `println(<expr>);` so their value is displayed immediately.
/// - Statements, multi-statement blocks, declarations, and explicit `print*`
///   calls (`verum -e 'let x = 21; print(x * 2)'`, `verum -e 'print(42)'`)
///   execute verbatim without wrapping so both idioms work seamlessly.
fn prepare_eval_source(code: &str) -> String {
    let trimmed = code.trim();
    if trimmed.is_empty() || trimmed.ends_with(';') {
        return format!("{trimmed}\n");
    }
    let parser = verum_fast_parser::VerumParser::new();
    if let Ok(expr) = parser.parse_expr_str(trimmed, verum_ast::FileId::dummy()) {
        use verum_ast::expr::ExprKind;
        let suppress_auto_print = match &expr.kind {
            ExprKind::Call { func, .. } => {
                matches!(
                    &func.kind,
                    ExprKind::Path(p)
                        if p.segments.len() == 1
                            && matches!(
                                p.segments.first(),
                                Some(verum_ast::ty::PathSegment::Name(id))
                                    if matches!(
                                        id.name.as_str(),
                                        "print" | "println" | "eprint" | "eprintln" | "exit" | "die" | "panic" | "assert" | "assert_eq"
                                    )
                            )
                )
            }
            ExprKind::Return(_)
            | ExprKind::Break { .. }
            | ExprKind::Continue { .. }
            | ExprKind::Loop { .. }
            | ExprKind::While { .. }
            | ExprKind::For { .. }
            | ExprKind::ForAwait { .. } => true,
            ExprKind::Binary { op, .. } => matches!(
                op,
                verum_ast::expr::BinOp::Assign
                    | verum_ast::expr::BinOp::AddAssign
                    | verum_ast::expr::BinOp::SubAssign
                    | verum_ast::expr::BinOp::MulAssign
                    | verum_ast::expr::BinOp::DivAssign
                    | verum_ast::expr::BinOp::RemAssign
            ),
            _ => false,
        };
        if !suppress_auto_print {
            return format!("println({trimmed});\n");
        }
    }
    format!("{trimmed}\n")
}

fn main_inner() {
    use verum_compiler::compilation_metrics::invocation::mark;
    mark("arguments_begin");
    // Use the same command tree for script detection and parsing. Drop
    // argument storage before loading the compiler or the interpreter.
    let (cli, invocation, worker, verify_worker) = {
        let command = Cli::command();
        let (argv, invocation, worker, verify_worker) = {
            let names: List<&str> = command.get_subcommands().map(|s| s.get_name()).collect();
            let mut argv: List<_> = std::env::args_os().collect();
            let worker = native_worker::Request::take(&mut argv).unwrap_or_else(|error| {
                eprintln!("error: {error}");
                process::exit(error.exit_code());
            });
            let verify_worker =
                verify_worker::VerifyRequest::take(&mut argv).unwrap_or_else(|error| {
                    eprintln!("error: {error}");
                    process::exit(error.exit_code());
                });
            let invocation = script::Invocation::classify(&argv, &names);
            if let Some(msg) = invocation.advisory(&argv) {
                eprintln!("error: {msg}");
                process::exit(2);
            }
            (invocation.rewrite(argv.into()), invocation, worker, verify_worker)
        };
        let mut matches = command.get_matches_from(argv);
        let cli = <Cli as clap::FromArgMatches>::from_arg_matches_mut(&mut matches)
            .unwrap_or_else(|err| err.format(&mut Cli::command()).exit());
        (cli, invocation, worker, verify_worker)
    };
    mark("arguments_end");

    if cli.vva_version {
        println!("{}", verum_kernel::VVA_VERSION);
        process::exit(0);
    }

    if let Err(e) = ui::init(cli.verbose, cli.quiet, cli.color.as_str()) {
        eprintln!("{} {}", "Error:".red().bold(), e);
        process::exit(1);
    }

    let verbose_level = if cli.quiet {
        0
    } else if cli.verbose {
        2
    } else {
        1
    };
    // SAFETY: Setting environment variable at program startup before any threads are spawned
    unsafe {
        std::env::set_var("VERUM_VERBOSE", verbose_level.to_string());
        if matches!(&cli.command, Some(Commands::Test { .. })) {
            // Test dispatch owns parallelism. Bound global Rayon before
            // archive admission, including single-test and direct file runs.
            std::env::set_var("RAYON_NUM_THREADS", "1");
        }
    }

    // A separate Studio admits the same SDK before opening its server.
    // Informational commands must work even when repairing a missing pack.
    // Commands that may hit a verified VBC/AOT cache or exec `verum-aot` run
    // O(1) metadata preflight here (T6608) and defer full 40+ MiB BLAKE3
    // sidecar admission until a cold compile actually needs stdlib bytes.
    mark("runtime_begin");
    enum RuntimeAdmission {
        Skip,
        Preflight,
        Full,
    }
    let runtime_admission = match &cli.command {
        None
        | Some(
            Commands::Info { .. }
            | Commands::LocalVerbose(LocalVerboseCommands::Version { .. }),
        ) => RuntimeAdmission::Skip,
        Some(Commands::Studio { .. }) => {
            if cfg!(feature = "embedded-studio") {
                RuntimeAdmission::Full
            } else {
                RuntimeAdmission::Skip
            }
        }
        Some(Commands::Run { .. } | Commands::Build { .. }) => RuntimeAdmission::Preflight,
        _ => RuntimeAdmission::Full,
    };
    if let Err(error) = verify_worker.dispatch(cli.command.as_ref()) {
        ui::error(&error.to_string());
        process::exit(error.exit_code());
    }
    let admission_res = match runtime_admission {
        RuntimeAdmission::Skip => Ok(()),
        RuntimeAdmission::Preflight => verum_compiler::embedded_stdlib_vbc::preflight_runtime(),
        RuntimeAdmission::Full => verum_compiler::embedded_stdlib_vbc::prepare_runtime(),
    };
    if let Err(error) = admission_res {
        ui::error(&format!("Cannot load the Verum standard library: {error}"));
        process::exit(74);
    }

    mark("runtime_ready");
    let prepared = match prepare_file_run(cli.command.as_ref(), invocation, &worker) {
        Ok(prepared) => prepared,
        Err(error) => {
            ui::error(&error.to_string());
            if cli.verbose {
                eprintln!("\n{}: {:?}", "Debug info".yellow(), error);
            }
            process::exit(error.exit_code());
        }
    };

    // Initialize LLVM native targets strictly on the main thread before any
    // worker/rayon/verification thread exists, ONLY for commands that use LLVM.
    #[cfg(feature = "embedded-aot")]
    if command_may_use_llvm(cli.command.as_ref(), prepared.as_ref()) {
        let _ = verum_llvm::targets::Target::initialize_native(
            &verum_llvm::targets::InitializationConfig::default(),
        );
    }

    let verbose = cli.verbose;

 // Keep command failure reporting isolated on an ordinary worker. Parsing
 // and elaboration own their structural limits; stack inflation must not
 // conceal a recursion defect in either path.
    mark("worker_spawn");
    let spawned = match std::thread::Builder::new()
        .name("verum-main".into())
        .spawn(move || {
            mark("worker_start");
            let result = run_command(cli, prepared, worker);
            mark("worker_return");
            result
        })
    {
        Ok(handle) => handle,
        Err(e) => {
            // #113 — graceful spawn failure. Pre-fix this panicked
            // with `expect("Failed to spawn main thread")`, which the
            // crash reporter would intercept and emit as an internal
            // crash report. That misleads the user: failure to spawn
            // a worker thread is an OS resource issue (typically
            // EAGAIN under thread / address-space exhaustion), not a
            // compiler bug. Surface it as a typed CLI error and
            // exit with the conventional `74 EX_IOERR` code so CI
            // wrappers can distinguish "OS refused us a thread"
            // from "compilation failed".
            ui::error(&format!(
                "failed to spawn compiler worker thread: {}\n\
                 hint: this is usually OS thread / address-space exhaustion, \
                 not a verum bug. retry with fewer concurrent processes, or \
                 check `ulimit -u` / process count.",
                e
            ));
            process::exit(74);
        }
    };
    let result = match spawned.join() {
        Ok(r) => r,
        Err(panic_payload) => {
            // The worker thread panicked. The crash reporter
            // installed at the top of `main()` already wrote a
            // structured report to ~/.verum/crashes/; the panic hook
            // also printed a backtrace. Render a clear summary here
            // and exit with `70 EX_SOFTWARE` so wrappers can
            // distinguish internal-crash from compilation-failure
            // (which exits with 1) and from OS errors (74 above).
            //
            // We deliberately don't `resume_unwind` — that would
            // hand the panic back to the runtime and re-trigger the
            // crash hook output, doubling the user's noise.
            let msg = if let Some(s) = panic_payload.downcast_ref::<&str>() {
                (*s).to_string()
            } else if let Some(s) = panic_payload.downcast_ref::<String>() {
                s.clone()
            } else {
                "<non-string panic payload>".to_string()
            };
            ui::error(&format!(
                "internal compiler error (worker thread panicked): {}\n\
                 a structured crash report has been written to \
                 `~/.verum/crashes/`. please file a bug at \
                 https://github.com/verum-lang/verum/issues with that \
                 report attached.",
                msg
            ));
            process::exit(70);
        }
    };

    match result {
        Ok(()) => {}
        Err(e) => {
            ui::error(&format!("{}", e));
            if verbose {
                eprintln!("\n{}: {:?}", "Debug info".yellow(), e);
            }
            process::exit(e.exit_code());
        }
    }
}

/// Resolved target from a user-supplied path argument.
enum PathTarget {
 /// A Verum project directory (cwd has been changed to it).
    Project,
 /// A single source file (.vr).
    SingleFile(Text),
}

/// Resolve an optional path argument into either a project directory or a single file.
///
/// For directories: validates that Verum.toml exists and changes the working directory.
/// For files: returns the path for single-file commands.
/// When no path is given, assumes the current directory is already a project.
fn resolve_path(path: Option<&Text>) -> Result<PathTarget> {
    let project_path = match path {
        Some(p) => p,
        None => return Ok(PathTarget::Project),
    };

    let fs_path = std::path::Path::new(project_path.as_str());

    if fs_path.is_dir() {
        let manifest = config::Manifest::manifest_path(fs_path);
        if manifest.exists() {
            std::env::set_current_dir(fs_path).map_err(|e| {
                CliError::Custom(format!("Failed to change to project directory: {}", e))
            })?;
            Ok(PathTarget::Project)
        } else {
            Err(CliError::FileNotFound(format!(
                "{}: Not a Verum project (no verum.toml found)",
                project_path
            )))
        }
    } else if fs_path.exists() {
        Ok(PathTarget::SingleFile(project_path.clone()))
    } else {
        Err(CliError::FileNotFound(project_path.to_string()))
    }
}

fn run_command(
    cli: Cli,
    prepared: Option<commands::file::FileRun>,
    worker: native_worker::Request,
) -> Result<()> {
 // No subcommand → print top-level help and exit cleanly. Matches the
 // historical behaviour and avoids surfacing a confusing error for the
 // bare `verum` invocation.
    let command = match cli.command {
        Some(c) => c,
        None => {
            let _ = Cli::command().print_help();
            println!();
            return Ok(());
        }
    };
    match command {
        Commands::New {
            name,
            profile,
            template,
            lib,
            vcs,
            path,
        } => {
            let final_template: &str = if lib { "library" } else { template.as_str() };
            let git = vcs == "git";
            commands::new::execute(
                name.as_str(),
                profile.as_ref().map(|t| t.as_str()),
                final_template,
                git,
                path.as_ref().map(|p| p.as_str()),
            )
        }
        Commands::Init {
            profile,
            template,
            lib,
            force,
            name,
        } => {
            let final_template: &str = if lib { "library" } else { template.as_str() };
            commands::init::execute(
                profile.as_str(),
                final_template,
                force,
                name.as_ref().map(|n| n.as_str()),
            )
        }
        Commands::Build {
            path,
            profile,
            refs,
            verify,
            smt_stats,
            release,
            target,
            target_cpu,
            target_features,
            jobs,
            keep_temps,
            all_features,
            no_default_features,
            features,
            timings,
            lto,
            static_link,
            strip,
            strip_debug,
            emit_asm,
            emit_obj,
            output,
            emit_llvm,
            emit_bc,
            emit_types,
            emit_vbc,
            windows_subsystem,
            deny_warnings,
            strict_intrinsics,
            strict_codegen,
            lenient,
            deny_lint,
            warn_lint,
            allow_lint,
            forbid_lint,
            feature_overrides,
        } => {
            let _smt_stats = smt_stats; // Will be plumbed into session options
            // #110 strict-codegen propagation. The flag is process-scoped so
            // every entry point — `commands::file::build`, `commands::build::execute`,
            // sub-process compilations — picks it up via `LintConfig::default()`
            // without needing to thread the field through every signature.
            // Mirrors `VERUM_FULL_STDLIB` (#109) and `VERUM_NO_PARALLEL_ANALYZE`.
            // T0693: `--lenient` is the ONE escape from strict-by-default;
            // the policy in `verum_common::strictness` reads this env var,
            // so the flag and the variable cannot drift apart.
            if lenient {
                // SAFETY: same single-threaded CLI startup as below.
                unsafe {
                    std::env::set_var("VERUM_LENIENT", "1");
                }
            }
            if strict_codegen {
                // SAFETY: writing to the process environment is safe in single-
                // threaded CLI startup; the flag is set before the pipeline
                // constructs any threads. Rust 2024 unsafe-edition compatibility:
                // wrap in unsafe block.
                unsafe {
                    std::env::set_var("VERUM_STRICT_CODEGEN", "1");
                }
            }
            verum_error::crash::set_command("build");
            // Validate once, before resolving a project path (which can change
            // cwd) or processing a script's dependencies and lockfile.
            let mut lint_config = verum_compiler::lint::LintConfig::default()
                .with_deny_warnings(deny_warnings)
                .with_strict_intrinsics(strict_intrinsics);
            lint_config
                .apply_cli_flags(&deny_lint, &warn_lint, &allow_lint, &forbid_lint)
                .map_err(|message| CliError::InvalidArgument(message.to_string()))?;
            feature_overrides::install(feature_overrides);
            // A project path changes cwd. Resolve -o against the invocation
            // directory just once, exactly as for a single-file build.
            let output = output.map(std::path::absolute).transpose()?;
            let target = config::LlvmConfig {
                target_triple: target,
                target_cpu,
                target_features,
            };
            use verum_compiler::options::EmitMode;
            let emit_mode = if emit_obj {
                EmitMode::Object
            } else if emit_asm {
                EmitMode::Assembly
            } else if emit_llvm {
                EmitMode::LlvmIr
            } else if emit_bc {
                EmitMode::Bitcode
            } else {
                EmitMode::Binary
            };
            match resolve_path(path.as_ref())? {
                PathTarget::SingleFile(file_path) => {
                    verum_error::crash::set_input_file(file_path.as_str());
                    ui::status("Building", file_path.as_str());
                    return commands::file::build(
                        file_path.as_str(),
                        output,
                        (release || profile.is_some())
                            .then(|| config::build_profile(profile.as_deref(), release)),
                        "auto",
                        30,
                        false,
                        emit_vbc,
                        target,
                        emit_mode,
                        lint_config,
                    );
                }
                PathTarget::Project => {}
            }
            commands::build::execute(
                profile,
                refs,
                verify,
                release,
                target,
                jobs,
                keep_temps,
                all_features,
                no_default_features,
                features,
                timings,
 // Advanced linking options
                lto,
                static_link,
                strip,
                strip_debug,
                emit_mode,
                output,
                emit_types,
                emit_vbc,
                windows_subsystem,
                lint_config,
                smt_stats,
            )
        }
        Commands::Run {
            file,
            eval,
            stdin_filepath,
            stdin_mode,
            interp,
            aot,
            release,
            observation,
            args,
            feature_overrides,
            permission_flags,
            runtime_report,
        } => {
            // Install the embedded scripting-engine compiler hook up front — on
            // the main thread, before any source is compiled or interpreted —
            // so a host program's first `script_engine_eval` (core.script) can
            // never race the per-interpret-phase lazy install. Covers every run
            // variant (file / project / -e / stdin). Idempotent.
            verum_compiler::api::ensure_scripting_compiler_installed();

            if let Some(run) = prepared {
                verum_error::crash::set_command("run");
                verum_error::crash::set_tier(run.tier.as_str());
                if let Some(file) = &file {
                    verum_error::crash::set_input_file(file.as_str());
                }
                let report = runtime_report.request(run.source(), false)?;
                return commands::file::run_prepared(
                    run,
                    args.into_iter().map(Text::from).collect(),
                    &observation,
                    permission_flags,
                    report,
                );
            }

            // Preserve whether a tier was actually requested: project runs
            // otherwise resolve their manifest, while file/eval/stdin retain
            // their interpreter default.
            let resolved = tier::resolve(
                interp,
                aot,
                feature_overrides.tier.as_ref(),
                tier::Tier::Interpret,
            )?;
            let tier_num = resolved.explicit.then_some(match resolved.tier {
                tier::Tier::Interpret => 0,
                tier::Tier::Aot => 1,
            });
            feature_overrides::install(feature_overrides);

            let args_list: List<Text> = args.into_iter().map(|s| s.into()).collect();
            let tier_label = resolved.tier.as_str();
            let profile = release.then_some(verum_compiler::options::BuildProfile::Release);

            verum_error::crash::set_command("run");
            verum_error::crash::set_tier(tier_label);

            if stdin_filepath.is_some()
                && (file.as_ref().map(|f| f.as_str()) != Some("-") || tier_num == Some(1))
            {
                return Err(CliError::InvalidArgument(
                    "--stdin-filepath requires interpreted standard input (-)".into(),
                ));
            }

            // Inline `-e` and stdin `-`: execute purely in-memory on Tier 0
            // (exact 1-based line numbers, clean `<eval>` / `<stdin>` diagnostic
            // labels, zero temp files, zero script-cache pollution). Explicit
            // `--aot` still materializes an ephemeral temp `.vr` file for LLVM.
            if let Some(expr) = eval {
                let source = prepare_eval_source(&expr);
                if tier_num != Some(1) {
                    let report = runtime_report.request(source.as_bytes(), false)?;
                    if ui::is_verbose() {
                        ui::status("Running", &format!("-e ({})", tier_label));
                    }
                    return commands::file::run_inline_script(
                        "eval",
                        source,
                        args_list,
                        profile,
                        &observation,
                        permission_flags.clone(),
                        report,
                    );
                }
                let report = runtime_report.request(source.as_bytes(), true)?;
                let tmp = commands::file::synthesize_script_temp(&source, "eval")
                    .map_err(|e| CliError::Custom(format!("synthesize -e: {e}")))?;
                if ui::is_verbose() {
                    ui::status("Running", &format!("-e ({})", tier_label));
                }
                let result = commands::file::run_with_observation(
                    tmp.path().to_str().expect("temp path is utf-8"),
                    args_list,
                    false,
                    tier_num,
                    profile,
                    &observation,
                    permission_flags.clone(),
                    report,
                );
                drop(tmp);
                return result;
            }
            if file.as_ref().map(|f| f.as_str()) == Some("-") {
                let mut buf = String::new();
                use std::io::Read;
                std::io::stdin()
                    .read_to_string(&mut buf)
                    .map_err(|e| CliError::Custom(format!("read stdin: {e}")))?;
                if let Some(path) = stdin_filepath {
                    let report = runtime_report.request(buf.as_bytes(), false)?;
                    return commands::file::run_stdin_at(
                        path, buf, args_list, profile, &observation, permission_flags, report,
                        stdin_mode.unwrap_or(verum_common::source_mode::SourceMode::Script),
                    );
                }
                if tier_num != Some(1) {
                    let report = runtime_report.request(buf.as_bytes(), false)?;
                    if ui::is_verbose() {
                        ui::status("Running", &format!("- ({})", tier_label));
                    }
                    return commands::file::run_inline_script(
                        "stdin",
                        buf,
                        args_list,
                        profile,
                        &observation,
                        permission_flags.clone(),
                        report,
                    );
                }
                let report = runtime_report.request(buf.as_bytes(), true)?;
                let tmp = commands::file::synthesize_script_temp(&buf, "stdin")
                    .map_err(|e| CliError::Custom(format!("synthesize stdin: {e}")))?;
                if ui::is_verbose() {
                    ui::status("Running", &format!("- ({})", tier_label));
                }
                let result = commands::file::run_with_observation(
                    tmp.path().to_str().expect("temp path is utf-8"),
                    args_list,
                    false,
                    tier_num,
                    profile,
                    &observation,
                    permission_flags.clone(),
                    report,
                );
                drop(tmp);
                return result;
            }

            let original_dir = std::env::current_dir()?;
            match resolve_path(file.as_ref())? {
                PathTarget::SingleFile(_) => Err(CliError::InvalidArgument(
                    "Run target changed from a directory to a file during startup".into(),
                )),
                PathTarget::Project => {
                    if runtime_report.runtime_report.is_some() {
                        return Err(CliError::InvalidArgument(
                            "Runtime diagnostics currently require a source file, stdin or expression".into(),
                        ));
                    }
                    commands::run::execute(
                        tier_num, None, release, None, None, args_list, &observation,
                        |native| worker.project(native, &original_dir),
                    )
                }
            }
        }
        Commands::Test {
            child,
            filter,
            release,
            nocapture,
            test_threads,
            coverage,
            interp,
            aot,
            format,
            list,
            include_ignored,
            ignored,
            exact,
            skip,
            feature_overrides,
        } => {
            let tier_override = feature_overrides.tier.clone();
            feature_overrides::install(feature_overrides);
            let resolved = tier::resolve(interp, aot, tier_override.as_ref(), tier::Tier::Aot)?;
            let opts = commands::test::TestOptions {
                filter,
                release,
                nocapture,
                test_threads,
                coverage,
                verify: None,
                tier: resolved.tier,
                format: commands::test::TestFormat::parse(format.as_str())?,
                list,
                include_ignored,
                ignored_only: ignored,
                exact,
                skip,
            };
            commands::test::execute_dispatched(opts, child)
        }
        Commands::Bench {
            filter,
            save_baseline,
            baseline,
            interp,
            aot,
            warm_up_time,
            measurement_time,
            min_samples,
            max_samples,
            sample_size,
            noise_threshold,
            format,
            feature_overrides,
        } => {
            let tier_override = feature_overrides.tier.clone();
            feature_overrides::install(feature_overrides);
            let resolved = tier::resolve(interp, aot, tier_override.as_ref(), tier::Tier::Aot)?;
            let opts = commands::bench::BenchOptions {
                filter,
                save_baseline,
                baseline,
                tier: resolved.tier,
                format: commands::bench::ReportFormat::parse(format.as_str())?,
                warm_up_time: std::time::Duration::from_secs_f64(warm_up_time),
                measurement_time: std::time::Duration::from_secs_f64(measurement_time),
                min_samples,
                max_samples,
                sample_size,
                noise_threshold_pct: noise_threshold,
                no_color: false,
            };
            commands::bench::execute(opts)
        }
        Commands::Check {
            path,
            workspace,
            parse_only,
            script,
            feature_overrides,
        } => {
            feature_overrides::install(feature_overrides);
            match resolve_path(path.as_ref())? {
                PathTarget::SingleFile(file_path) => {
                    commands::file::check(file_path.as_str(), false, parse_only, script)
                }
                PathTarget::Project if script => Err(CliError::InvalidArgument("--script requires an entry file, not a project".into())),
                PathTarget::Project => commands::check::execute(workspace, false, false),
            }
        }
        Commands::CheckProof {
            file,
            meta_mode,
            meta_lift,
        } => {
 // Meta-mode dispatch (#158 V2): `--meta-mode` (no value) →
 // lift=1; `--meta-lift N` → lift=N; default → lift=0.
            let lift = meta_lift.unwrap_or(if meta_mode { 1 } else { 0 });
            commands::check_proof::execute_with_universe_lift(file.as_str(), lift)
        }
        Commands::ElaborateProof {
            file,
            output_dir,
            allow_empty,
        } => commands::elaborate_proof::execute(
            file.as_str(),
            output_dir.as_ref().map(|s| s.as_str()),
            allow_empty,
        ),
        Commands::LocalVerbose(LocalVerboseCommands::Fmt {
            check,
            verbose,
            stdin,
            stdin_filename,
            threads,
            on_parse_error,
            feature_overrides,
        }) => {
            feature_overrides::install(feature_overrides);
            let parse_policy = match on_parse_error {
                Some(t) => Some(commands::fmt::OnParseError::parse(t.as_str()).ok_or_else(
                    || {
                        CliError::InvalidArgument(format!(
                            "unknown --on-parse-error `{}` (expected: fallback | skip | error)",
                            t
                        ))
                    },
                )?),
                None => None,
            };
            if stdin {
                if check {
                    return Err(CliError::InvalidArgument(
                        "`--check` cannot be combined with `--stdin`; \
                         pipe the buffer through and diff externally"
                            .into(),
                    ));
                }
                return commands::fmt::execute_stdin(stdin_filename.map(|t| t.to_string()));
            }
            commands::source_worker_pool(threads)?.install(|| {
                commands::fmt::execute_with_policy(check, verbose, parse_policy)
            })
        }
        Commands::Lint {
            inspect,
            fix,
            deny_warnings,
            list_rules,
            list_groups,
            explain,
            open,
            validate_config,
            format,
            profile,
            since,
            new_only_since,
            severity,
            threads,
            no_cache,
            clean_cache,
            baseline,
            no_baseline,
            write_baseline,
            max_warnings,
            watch,
            watch_clear,
            feature_overrides,
        } => {
            feature_overrides::install(feature_overrides);
            if inspect {
                let profile = profile.map(|s| s.to_string()).or_else(|| std::env::var("VERUM_LINT_PROFILE").ok());
                return commands::source_worker_pool(threads)?.install(|| commands::lint::inspect_workspace(profile.as_deref()));
            }
            if clean_cache {
                return commands::lint::clean_cache();
            }
            if list_rules {
                return commands::lint::list_rules();
            }
            if list_groups {
                return commands::lint::list_groups();
            }
            if let Some(rule) = explain {
                if open {
                    return commands::lint::explain_rule_open(rule.as_str());
                }
                return commands::lint::explain_rule(rule.as_str());
            }
            if validate_config {
                return commands::lint::validate_config();
            }
            if no_cache {
 // SAFETY: env mutation occurs before any worker
 // thread is spawned by the lint pipeline, so no
 // other thread can be reading the environment in
 // parallel.
                unsafe {
                    std::env::set_var("VERUM_LINT_NO_CACHE", "1");
                }
            }
            let fmt = commands::lint::LintOutputFormat::parse(format.as_str())?;
 // Profile selection: explicit --profile flag wins over the
 // VERUM_LINT_PROFILE env var.
            let profile_name: Option<String> = profile
                .map(|t| t.as_str().to_string())
                .or_else(|| std::env::var("VERUM_LINT_PROFILE").ok());
            let severity_filter: Option<commands::lint::LintLevel> = match severity {
                Some(level) => Some(commands::lint::LintLevel::parse(level.as_str()).ok_or_else(
                    || {
                        CliError::InvalidArgument(format!(
                            "unknown --severity `{}` (expected: error|warn|info|hint)",
                            level
                        ))
                    },
                )?),
                None => None,
            };
            let since_ref: Option<String> = since.map(|t| t.as_str().to_string());

            commands::source_worker_pool(threads)?.install(|| {
                if let Some(ref_name) = new_only_since {
                    return commands::lint::run_new_only_since(
                        fix,
                        deny_warnings,
                        fmt,
                        profile_name.clone(),
                        severity_filter,
                        ref_name.to_string(),
                    );
                }
                if watch {
                    commands::lint::run_watch(
                        fix,
                        deny_warnings,
                        fmt,
                        profile_name,
                        since_ref,
                        severity_filter,
                        watch_clear,
                    )
                } else {
                    let baseline_opt = commands::lint::BaselineMode::from_flags(
                        baseline.map(|t| t.to_string()),
                        no_baseline,
                        write_baseline,
                    );
                    commands::lint::run_extended_full_with_baseline(
                        fix,
                        deny_warnings,
                        fmt,
                        profile_name,
                        since_ref,
                        severity_filter,
                        max_warnings,
                        baseline_opt,
                    )
                }
            })
        }
        Commands::Doc {
            open,
            document_private_items,
            no_deps,
            format,
            feature_overrides,
        } => {
            feature_overrides::install(feature_overrides);
            commands::doc::execute(open, document_private_items, no_deps, format.as_str())
        }
        Commands::Clean { all } => commands::clean::execute(all),
        Commands::Inspect { binary, json } => commands::inspect::execute(&binary, json)
            .map_err(|e| CliError::Custom(e.to_string())),
        Commands::Serve { agent } => {
            if !agent {
                return Err(CliError::InvalidArgument(
                    "serve currently requires --agent (the agent protocol is the only mode)".into(),
                ));
            }
            commands::serve_agent::execute().map_err(|e| CliError::Custom(e.to_string()))
        }
        Commands::DiffTiers { file, json } => commands::diff_tiers::execute(&file, json)
            .map_err(|e| CliError::Custom(e.to_string())),
        Commands::Diagnose(cmd) => commands::diagnose::execute(cmd),
        Commands::Cache(cmd) => commands::cache::execute(cmd),
        Commands::Doctor(args) => commands::doctor::execute(args),
        Commands::Watch {
            command,
            clear,
            aot,
            args,
        } => {
            let args_list: List<Text> = args.into_iter().map(Text::from).collect();
            commands::watch::execute_with_options(command.as_str(), clear, aot, args_list)
        }
        Commands::Hooks(cmd) => match cmd {
            HooksCommands::Install { force } => commands::hooks::install(force),
            HooksCommands::Uninstall => commands::hooks::uninstall(),
            HooksCommands::Status => commands::hooks::status(),
        },
        Commands::Deps(deps_cmd) => match deps_cmd {
            DepsCommands::Add {
                name,
                version,
                dev,
                build,
            } => commands::deps::add(name.as_str(), version, dev, build),
            DepsCommands::Remove { name, dev, build } => {
                commands::deps::remove(name.as_str(), dev, build)
            }
            DepsCommands::Update { package } => commands::deps::update(package),
            DepsCommands::List { tree } => commands::deps::list(tree),
        },
        Commands::Repl {
            preload,
            skip_verify,
            feature_overrides,
        } => {
            feature_overrides::install(feature_overrides);
            commands::file::repl(preload.as_ref().map(|s| s.as_str()), skip_verify)
        }
        Commands::Studio { workspace, host, port, public_origins, token, codex, agy, proof } => {
            DeveloperTool::Studio {
                runtime: current_runtime()?,
                workspace,
                port,
                codex,
                agy,
                proof,
                host: Text::from(host),
                public_origins: public_origins
                    .into_iter()
                    .filter(|s| !s.trim().is_empty())
                    .map(Text::from)
                    .collect(),
                token: token.map(Text::from),
            }
            .run()
        },
        Commands::LocalVerbose(LocalVerboseCommands::Version { verbose }) => {
            commands::version::execute(verbose)
        }
        Commands::VbcVersion { archive, raw, dump_fn, string, find_strings } => match (dump_fn, string, find_strings) {
            (_, _, Some(text)) => commands::vbc_version::find_strings(&archive, &text),
            (_, Some(id), None) => commands::vbc_version::resolve_string(&archive, id),
            (Some(needle), None, None) => commands::vbc_version::dump_function(&archive, &needle),
            (None, None, None) => commands::vbc_version::execute(&archive, raw),
        },
        Commands::Package(pkg_cmd) => match pkg_cmd {
            PackageCommands::Publish {
                dry_run,
                allow_dirty,
            } => cog::publish(dry_run, allow_dirty),
            PackageCommands::Search { query, limit } => cog::search(query.as_str(), limit),
            PackageCommands::Install { name, version } => cog::install(name.as_str(), version),
        },
        Commands::Profile { file, memory, cpu, cache, compilation, all, hot_threshold,
            functions, precision, output, json, suggest } => {
            let default_sections = !(memory || cpu || cache || compilation || all);
            commands::profile::execute(commands::profile::Request {
                file: file.as_ref().map(|f| std::path::Path::new(f.as_str())),
                memory: memory || all || default_sections || suggest,
                timing: cpu || compilation || all || default_sections,
                cache: cache || all || default_sections,
                hot_threshold, functions: &functions, precision, suggest, json,
                output: output.as_deref(),
            })
        }
        #[cfg(feature = "embedded-verify")]
        Commands::Verify {
            file,
            mode,
            profile,
            profile_obligation,
            budget,
            export,
            distributed_cache,
            show_cost,
            compare_modes,
            solver,
            verify_profile,
            smt_proof_preference,
            timeout,
            cache,
            interactive,
            interactive_tactic,
            diff,
            function,
            lsp_mode,
            dump_smt,
            check_smt_formula,
            solver_protocol,
            ladder,
            ladder_format,
            closure_cache,
            closure_cache_root,
        } => {
 // --ladder short-circuits the standard verify pipeline:
 // route every @verify(strategy) annotation through the
 // typed dispatcher and emit per-theorem verdicts. Honest
 // integration of #71's LadderDispatcher trait surface.
            if ladder {
                return commands::verify_ladder::run_verify_ladder(ladder_format.as_str());
            }
 // --lsp-mode implies no human output; set an env var
 // the downstream report-renderer reads to switch from
 // human-readable prose to LSP-JSON. Environment is the
 // loose-coupling channel the renderer already uses for
 // output-format toggles (--no-color, --format=json, …).
            if lsp_mode {
 // SAFETY: The env var is used by the downstream
 // verify_cmd's report-renderer as a loose-coupling
 // format toggle. Single-threaded context at CLI
 // entry — no TOCTOU hazard.
                unsafe {
                    std::env::set_var("VERUM_LSP_MODE", "1");
                }
            }

 // Verification debugging flags — propagated to the internal
 // verification engine via env vars consulted at construction time.
 // loose-coupling pattern as VERUM_LSP_MODE; avoids
 // plumbing per-flag knobs through every options
 // struct from CLI → session → solver factory.
            if let Some(ref dir) = dump_smt {
                std::fs::create_dir_all(dir).map_err(|e| {
                    CliError::Custom(
                        format!("creating --dump-smt dir {}: {}", dir.display(), e).into(),
                    )
                })?;
 // SAFETY: single-threaded CLI entry; see --lsp-mode
 // rationale above.
                unsafe {
                    std::env::set_var("VERUM_DUMP_SMT_DIR", dir.display().to_string());
                }
            }
            if solver_protocol {
                unsafe {
                    std::env::set_var("VERUM_SOLVER_PROTOCOL", "1");
                }
            }
            if let Some(ref smt_file) = check_smt_formula {
 // --check-smt-formula short-circuits: read the
 // file, dispatch to the configured solver, print
 // sat/unsat/unknown. Skips the whole verify
 // pipeline because the input is raw SMT-LIB — the
 // Verum AST / type-checker / VC generator don't
 // need to run.
                return commands::smt_check::run(smt_file, solver.as_str(), timeout);
            }
 // `--export` implies `--profile` — you can't dump a profile you
 // didn't collect. `--profile-obligation` also implies `--profile`
 // (per-obligation breakdown is rendered as a detail view under
 // the main profile report). Normalise so downstream sees a
 // single `profile` flag plus a granularity hint.
            let profile = profile || export.is_some() || profile_obligation;

 // Validate --smt-proof-preference (verum-native | canonical | alethe).
 // Downstream passes the value to the Certified strategy's export path;
 // when unrecognised, fail fast rather than silently picking an arbitrary
 // default.
            match smt_proof_preference.as_str() {
                "verum-native" | "canonical" | "alethe" => {}
                other => {
                    return Err(CliError::InvalidArgument(
                        format!(
                            "--smt-proof-preference must be 'verum-native', 'canonical', or 'alethe', got '{}'",
                            other
                        )
                        .into(),
                    ));
                }
            }
 // The preference flag is consumed by the Certified-strategy
 // export path, not the solver selection path. For now,
 // record it in telemetry; the export wiring (task #65)
 // will read it from the session config when it lands.
            tracing::debug!("smt_proof_preference = {}", smt_proof_preference.as_str());
            let _ = smt_proof_preference;

            let budget_duration = match budget.as_deref() {
                None => None,
                Some(raw) => match commands::verify::parse_duration(raw) {
                    Ok(d) => Some(d),
                    Err(e) => {
                        eprintln!("{} invalid --budget: {}", "error:".red().bold(), e);
                        process::exit(2);
                    }
                },
            };

            let profile_cfg = commands::verify::ProfileConfig {
                enabled: profile,
                budget: budget_duration,
                export_path: export,
                distributed_cache: distributed_cache.map(|t| t.to_string()),
                distributed_cache_trust: None,
                profile_name: verify_profile.map(|t| t.to_string()),
                profile_obligation,
                closure_cache_enabled: closure_cache,
                closure_cache_root,
            };
            if let Some(file_path) = file {
                if profile_cfg.budget.is_some() {
                    eprintln!(
                        "{} --budget is supported only when verifying a whole project (omit FILE).",
                        "warning:".yellow().bold()
                    );
                }
                commands::file::verify(
                    file_path.as_str(),
                    mode.as_str(),
                    show_cost,
                    timeout,
                    solver.as_str(),
                    function.as_ref().map(|s| s.as_str()),
                    &profile_cfg,
                )
            } else {
 // Verify project
                commands::verify::execute(
                    profile_cfg,
                    show_cost,
                    compare_modes,
                    mode.as_str(),
                    solver.as_str(),
                    timeout,
                    cache,
                    interactive || interactive_tactic,
                    diff.as_ref().map(|s| s.as_str().to_string()),
                )
            }
        }
        #[cfg(not(feature = "embedded-verify"))]
        Commands::Verify { .. } => Err(CliError::Custom(
            "formal verification requires the matching verum-verify component".into(),
        )),
        Commands::Analyze {
            escape,
            context,
            refinement,
            all,
        } => commands::analyze::execute(escape, context, refinement, all),
        Commands::Explain { code, no_color } => commands::explain::execute(code.as_str(), no_color),
        Commands::Info {
            features,
            llvm,
            all,
        } => commands::file::info(features, llvm, all),
        #[cfg(feature = "embedded-ide")]
        Commands::Dap {
            transport,
            port,
            feature_overrides,
        } => {
            feature_overrides::install(feature_overrides);

 // Gate on [debug].dap_enabled. Resolve from the project
 // manifest if present; otherwise defaults apply (enabled).
 // A missing manifest is not an error — `verum dap` can run
 // outside a Verum project (e.g. for stand-alone IDE use).
            let (dap_enabled, default_port) = match config::Manifest::find_manifest_dir().ok() {
                Some(dir) => {
                    let path = config::Manifest::manifest_path(&dir);
                    let mut m = config::Manifest::from_file(&path).unwrap_or_else(|_| {
                        config::create_default_manifest(
                            "scratch",
                            false,
                            config::LanguageProfile::Application,
                        )
                    });
                    feature_overrides::apply_global(&mut m)?;
 // Surface inert DebugConfig fields not yet wired
 // through to the DAP server. `dap_enabled` and
 // `port` reach the dispatch logic below; the
 // remaining three (`step_granularity`,
 // `inspect_depth`, `show_erased_proofs`) flow
 // from the manifest into LanguageFeatures but
 // verum_dap doesn't consult them at session
 // setup. Trace the values at the dispatch entry
 // so embedders writing
 // `[debug].step_granularity = "instruction"`
 // see the value was observed at the CLI
 // boundary, gated on any non-default value.
                    if m.debug.step_granularity.as_str() != "statement"
                        || m.debug.inspect_depth != 8
                        || m.debug.show_erased_proofs
                    {
                        tracing::debug!(
                            "dap dispatch: step_granularity={:?}, inspect_depth={}, \
                                 show_erased_proofs={} — these fields land on the manifest \
                                 but verum_dap does not yet consult them at session setup; \
                                 forward-looking infra",
                            m.debug.step_granularity.as_str(),
                            m.debug.inspect_depth,
                            m.debug.show_erased_proofs,
                        );
                    }
                    (m.debug.dap_enabled, m.debug.port)
                }
                None => (true, 0),
            };

            if !dap_enabled {
                return Err(CliError::Custom(
                    "DAP server is disabled by `[debug] dap_enabled = false` \
                     in verum.toml. Set `dap_enabled = true` or override \
                     with `-Z debug.dap_enabled=true`."
                        .into(),
                ));
            }

            let transport_mode = match transport.as_str() {
                "stdio" => commands::dap::Transport::Stdio,
                "socket" => {
 // Precedence: --port > [debug].port > error if both 0.
                    let resolved = port.unwrap_or(default_port);
                    if resolved == 0 {
                        return Err(CliError::InvalidArgument(
                            "--port is required for socket transport \
                             (or set `[debug] port = NNNN` in verum.toml)"
                                .into(),
                        ));
                    }
                    commands::dap::Transport::Socket(resolved)
                }
                _ => {
                    return Err(CliError::InvalidArgument(
                        "transport must be: stdio or socket".into(),
                    ));
                }
            };
            DeveloperTool::Dap(transport_mode).run()
        }
        #[cfg(feature = "embedded-ide")]
        Commands::Lsp {
            transport,
            port,
            feature_overrides,
        } => {
            feature_overrides::install(feature_overrides);
            let transport_mode = match transport.as_str() {
                "stdio" => commands::lsp::Transport::Stdio,
                "socket" => match port {
                    Some(p) => commands::lsp::Transport::Socket(p),
                    None => {
                        return Err(CliError::InvalidArgument(
                            "--port required for socket transport".into(),
                        ));
                    }
                },
                "pipe" => commands::lsp::Transport::Pipe,
                _ => {
                    return Err(CliError::InvalidArgument(
                        "transport must be: stdio, socket, or pipe".into(),
                    ));
                }
            };
            DeveloperTool::Lsp {
                transport: transport_mode,
                runtime: None,
            }
            .run()
        }
        #[cfg(not(feature = "embedded-ide"))]
        Commands::Dap { .. } | Commands::Lsp { .. } => Err(CliError::Custom(
            "IDE protocol servers require the matching verum-verify component".into(),
        )),
        #[cfg(feature = "embedded-verify")]
        Commands::ProofDraft {
            theorem,
            goal,
            lemma,
            max,
            format,
        } => commands::proof_draft::run_proof_draft(&theorem, &goal, &lemma, max, &format),
        Commands::ProofRepair {
            kind,
            field,
            max,
            format,
        } => commands::proof_repair::run_proof_repair(&kind, &field, max, &format),
        #[cfg(feature = "embedded-verify")]
        Commands::ForeignImport {
            from,
            file,
            out,
            format,
        } => commands::foreign_import::run_import(&from, &file, out.as_ref(), &format),
        #[cfg(feature = "embedded-verify")]
        Commands::Cubical { sub } => match sub {
            CubicalSub::Primitives { category, output } => {
                commands::cubical::run_primitives(category.as_deref(), &output)
            }
            CubicalSub::Explain { name, output } => commands::cubical::run_explain(&name, &output),
            CubicalSub::Rules { output } => commands::cubical::run_rules(&output),
            CubicalSub::Face { formula, output } => commands::cubical::run_face(&formula, &output),
        },
        #[cfg(feature = "embedded-verify")]
        Commands::CogRegistry { sub } => match sub {
            CogRegistrySub::Publish {
                manifest,
                root,
                registry_id,
                output,
            } => {
                commands::cog_registry::run_publish(&manifest, root.as_ref(), &registry_id, &output)
            }
            CogRegistrySub::Lookup {
                name,
                version,
                root,
                registry_id,
                output,
            } => commands::cog_registry::run_lookup(
                &name,
                &version,
                root.as_ref(),
                &registry_id,
                &output,
            ),
            CogRegistrySub::Search {
                name,
                paper_doi,
                framework,
                theorem,
                require_attestation,
                root,
                registry_id,
                output,
            } => commands::cog_registry::run_search(
                name.as_deref(),
                paper_doi.as_deref(),
                framework.as_deref(),
                theorem.as_deref(),
                require_attestation.as_deref(),
                root.as_ref(),
                &registry_id,
                &output,
            ),
            CogRegistrySub::Verify {
                name,
                version,
                root,
                registry_id,
                output,
            } => commands::cog_registry::run_verify(
                &name,
                &version,
                root.as_ref(),
                &registry_id,
                &output,
            ),
            CogRegistrySub::Consensus {
                name,
                version,
                mirror,
                output,
            } => commands::cog_registry::run_consensus(&name, &version, &mirror, &output),
            CogRegistrySub::SeedDemo { output } => commands::cog_registry::run_seed_demo(&output),
        },
        #[cfg(feature = "embedded-verify")]
        Commands::CertReplay { sub } => match sub {
            CertReplaySub::Replay {
                backend,
                cert,
                format,
                theory,
                conclusion,
                body,
                output,
            } => commands::cert_replay::run_replay(
                &backend,
                cert.as_ref(),
                &format,
                &theory,
                &conclusion,
                &body,
                &output,
            ),
            CertReplaySub::CrossCheck {
                backend,
                cert,
                format,
                theory,
                conclusion,
                body,
                require_consensus,
                output,
            } => commands::cert_replay::run_cross_check(
                &backend,
                cert.as_ref(),
                &format,
                &theory,
                &conclusion,
                &body,
                require_consensus,
                &output,
            ),
            CertReplaySub::Formats { output } => commands::cert_replay::run_formats(&output),
            CertReplaySub::Backends { output } => commands::cert_replay::run_backends(&output),
        },
        #[cfg(feature = "embedded-verify")]
        Commands::Benchmark { sub } => match sub {
            BenchmarkSub::Run {
                system,
                suite_name,
                theorem,
                format,
            } => commands::benchmark::run_run(&system, &suite_name, &theorem, &format),
            BenchmarkSub::Compare {
                system,
                suite_name,
                theorem,
                format,
            } => commands::benchmark::run_compare(&system, &suite_name, &theorem, &format),
            BenchmarkSub::Metrics { format } => commands::benchmark::run_metrics(&format),
        },
        #[cfg(feature = "embedded-verify")]
        Commands::ProofRepl { sub } => match sub {
            ProofReplSub::Batch {
                theorem,
                goal,
                lemma,
                commands,
                cmd,
                format,
            } => commands::proof_repl::run_batch_cli(
                &theorem,
                &goal,
                &lemma,
                commands.as_ref(),
                &cmd,
                &format,
            ),
            ProofReplSub::Tree {
                theorem,
                goal,
                lemma,
                apply,
            } => commands::proof_repl::run_tree_cli(&theorem, &goal, &lemma, &apply),
        },
        #[cfg(feature = "embedded-verify")]
        Commands::LlmTactic { sub } => match sub {
            LlmTacticSub::Propose {
                theorem,
                goal,
                lemma,
                hyp,
                history,
                model,
                hint,
                persist,
                audit,
                format,
            } => commands::llm_tactic::run_propose(
                &theorem,
                &goal,
                &lemma,
                &hyp,
                &history,
                &model,
                hint.as_deref(),
                audit.as_ref(),
                persist,
                &format,
            ),
            LlmTacticSub::AuditTrail { audit, format } => {
                commands::llm_tactic::run_audit_trail(audit.as_ref(), &format)
            }
            LlmTacticSub::Models { format } => commands::llm_tactic::run_models(&format),
        },
        #[cfg(feature = "embedded-verify")]
        Commands::DocRender { sub } => match sub {
            DocRenderSub::Render {
                format,
                out,
                public,
            } => commands::doc_render::run_render(&format, out.as_ref(), public),
            DocRenderSub::Graph { format, public } => {
                commands::doc_render::run_graph(&format, public)
            }
            DocRenderSub::CheckRefs { format, public } => {
                commands::doc_render::run_check_refs(&format, public)
            }
        },
        #[cfg(feature = "embedded-verify")]
        Commands::CacheClosure { sub } => match sub {
            CacheClosureSub::Stat { root, format } => {
                commands::cache_closure::run_stat(root.as_deref(), &format)
            }
            CacheClosureSub::List { root, format } => {
                commands::cache_closure::run_list(root.as_deref(), &format)
            }
            CacheClosureSub::Get {
                theorem,
                root,
                format,
            } => commands::cache_closure::run_get(&theorem, root.as_deref(), &format),
            CacheClosureSub::Clear { root, format } => {
                commands::cache_closure::run_clear(root.as_deref(), &format)
            }
            CacheClosureSub::Decide {
                theorem,
                signature,
                body,
                cite,
                kernel_version,
                root,
                format,
            } => commands::cache_closure::run_decide(
                &theorem,
                kernel_version.as_deref(),
                &signature,
                &body,
                &cite,
                root.as_deref(),
                &format,
            ),
        },
        #[cfg(feature = "embedded-verify")]
        Commands::Tactic { sub } => match sub {
            TacticSub::List { format, category } => {
                commands::tactic::run_list(&format, category.as_deref())
            }
            TacticSub::Explain { name, format } => commands::tactic::run_explain(&name, &format),
            TacticSub::Laws { format } => commands::tactic::run_laws(&format),
        },
        #[cfg(feature = "embedded-verify")]
        Commands::Audit {
            details,
            direct_only,
            framework_axioms,
            kernel_rules,
            kernel_recheck,
            kernel_soundness,
            trust_extension_report,
            external_prover_replay,
            external_prover_backend,
            external_prover_strict,
            differential_lean_checker,
            kernel_v0_roster,
            dependent_theorems,
            codegen_attestation,
            differential_kernel,
            differential_kernel_fuzz,
            reflection_tower,
            arch_discharges,
            counterfactual,
            adjunctions,
            yoneda,
            arch_coverage,
            arch_corpus,
            bridge_discharge,
            stdlib_layers,
            proof_archive,
            ladder_monotonicity,
            cross_format_roundtrip,
            docker,
            bundle,
            signatures,
            proof_term_library,
            soundness_iou,
            apply_graph,
            epsilon,
            coord,
            no_coord,
            hygiene,
            hygiene_strict,
            owl2_classify,
            framework_conflicts,
            foundation_profiles,
            accessibility,
            round_trip,
            coherent,
            proof_honesty,
            bridge_admits,
            framework_soundness,
            coord_consistency,
            htt_roadmap,
            ar_roadmap,
            cross_format,
            kernel_intrinsics,
            kernel_discharged_axioms,
            attribute_registry,
            verify_ladder,
            manifest_coverage,
            mls_coverage,
            format,
        } => {
            let output_format = match format.as_str() {
                "plain" => commands::audit::AuditFormat::Plain,
                "json" => commands::audit::AuditFormat::Json,
                other => {
                    return Err(CliError::InvalidArgument(
                        format!("--format must be 'plain' or 'json', got '{}'", other).into(),
                    ));
                }
            };
            if kernel_rules {
                commands::audit::audit_kernel_rules(output_format)
            } else if kernel_recheck {
                commands::audit::audit_kernel_recheck_with_format(output_format)
            } else if kernel_soundness {
                commands::audit::audit_kernel_soundness_with_format(output_format)
            } else if trust_extension_report {
                commands::audit::audit_trust_extension_report_with_format(output_format)
            } else if external_prover_replay {
                commands::audit::audit_external_prover_replay_with_format(
                    output_format,
                    &external_prover_backend,
                    external_prover_strict,
                )
            } else if differential_lean_checker {
                commands::audit::audit_differential_lean_checker_with_format(output_format)
            } else if kernel_v0_roster {
                commands::audit::audit_kernel_v0_roster_with_format(output_format)
            } else if let Some(axiom_name) = dependent_theorems.as_deref() {
                commands::audit::audit_dependent_theorems_with_format(
                    axiom_name,
                    output_format,
                )
            } else if codegen_attestation {
                commands::audit::audit_codegen_attestation_with_format(output_format)
            } else if differential_kernel {
                commands::audit::audit_differential_kernel_with_format(output_format)
            } else if differential_kernel_fuzz {
                commands::audit::audit_differential_kernel_fuzz_with_format(output_format)
            } else if reflection_tower {
                commands::audit::audit_reflection_tower_with_format(output_format)
            } else if arch_discharges {
                commands::audit::audit_arch_discharges_with_format(output_format)
            } else if attribute_registry {
                commands::audit::audit_attribute_registry(output_format)
            } else if counterfactual {
                commands::audit::audit_counterfactual_with_format(output_format)
            } else if adjunctions {
                commands::audit::audit_adjunctions_with_format(output_format)
            } else if yoneda {
                commands::audit::audit_yoneda_with_format(output_format)
            } else if arch_coverage {
                commands::audit::audit_arch_coverage_with_format(output_format)
            } else if arch_corpus {
                commands::audit::audit_arch_corpus_with_format(output_format)
            } else if bridge_discharge {
                commands::audit::audit_bridge_discharge_with_format(output_format)
            } else if ladder_monotonicity {
                commands::audit::audit_ladder_monotonicity_with_format(output_format)
            } else if cross_format_roundtrip {
                commands::audit::audit_cross_format_roundtrip_with_backend(
                    output_format,
                    if docker {
                        verum_smt::cross_format_runner::CheckerBackend::Docker
                    } else {
                        verum_smt::cross_format_runner::CheckerBackend::from_env()
                    },
                )
            } else if bundle {
                commands::audit::audit_bundle_with_format(output_format)
            } else if signatures {
                commands::audit::audit_signatures_with_format(output_format)
            } else if proof_term_library {
                commands::audit::audit_proof_term_library_with_format(output_format)
            } else if soundness_iou {
                commands::audit::audit_soundness_iou_with_format(output_format)
            } else if apply_graph {
                commands::audit::audit_apply_graph_with_format(output_format)
            } else if proof_archive {
                commands::audit::audit_proof_archive_with_format(output_format)
            } else if stdlib_layers {
                commands::audit::audit_stdlib_layers_with_format(output_format)
            } else if framework_axioms {
                commands::audit::audit_framework_axioms_with_format(output_format)
            } else if epsilon {
                commands::audit::audit_epsilon_with_format(output_format)
            } else if coord {
                commands::audit::audit_coord_with_format(output_format)
            } else if hygiene {
                commands::audit::audit_hygiene_with_format(output_format)
            } else if hygiene_strict {
                commands::audit::audit_hygiene_strict_with_format(output_format)
            } else if owl2_classify {
                commands::audit::audit_owl2_classify_with_format(output_format)
            } else if framework_conflicts {
                commands::audit::audit_framework_conflicts_with_format(output_format)
            } else if foundation_profiles {
                commands::audit::audit_foundation_profiles_with_format(output_format)
            } else if accessibility {
                commands::audit::audit_accessibility_with_format(output_format)
            } else if round_trip {
                commands::audit::audit_round_trip_with_format(output_format)
            } else if coherent {
                commands::audit::audit_coherent_with_format(output_format)
            } else if proof_honesty {
                commands::audit::audit_proof_honesty_with_format(output_format)
            } else if bridge_admits {
                commands::audit::audit_bridge_admits_with_format(output_format)
            } else if framework_soundness {
                commands::audit::audit_framework_soundness_with_format(output_format)
            } else if coord_consistency {
                commands::audit::audit_coord_consistency_with_format(output_format)
            } else if htt_roadmap {
                commands::audit::audit_htt_roadmap(output_format)
            } else if ar_roadmap {
                commands::audit::audit_ar_roadmap(output_format)
            } else if cross_format {
                commands::audit::audit_cross_format(output_format)
            } else if kernel_intrinsics {
                commands::audit::audit_kernel_intrinsics(output_format)
            } else if kernel_discharged_axioms {
                commands::audit::audit_kernel_discharged_axioms(output_format)
            } else if verify_ladder {
                commands::audit::audit_verify_ladder(output_format)
            } else if manifest_coverage {
                commands::audit::audit_manifest_coverage(output_format)
            } else if mls_coverage {
                commands::audit::audit_mls_coverage(output_format)
            } else {
                let options = commands::audit::AuditOptions {
                    verify_checksums: true,
                    verify_signatures: details,
                    verify_proofs: false,
                    cbgr_profiles: false,
                    fix: false,
                    direct_only,
                };
                let dep_result = commands::audit::audit(options);
 // per-theorem coord audit is
 // default-on. Skip with --no-coord.
                if !no_coord {
                    let coord_result = commands::audit::audit_coord_with_format(output_format);
 // Surface either failure; prefer the dep-audit
 // error for backwards compatibility.
                    dep_result.and(coord_result)
                } else {
                    dep_result
                }
            }
        }
        #[cfg(feature = "embedded-verify")]
        Commands::Export {
            to,
            input,
            output,
            with_provenance,
        }
        | Commands::ExportProofs {
            to,
            input,
            output,
            with_provenance,
        } => {
            let format = commands::export::ExportFormat::parse(&to)?;
            let options = commands::export::ExportOptions {
                format,
                input: match input {
                    Some(p) => verum_common::Maybe::Some(p),
                    None => verum_common::Maybe::None,
                },
                output: match output {
                    Some(p) => verum_common::Maybe::Some(p),
                    None => verum_common::Maybe::None,
                },
                with_provenance,
            };
            commands::export::run(options)
        }
        Commands::Import {
            from,
            input,
            output,
        } => {
            let format = commands::import::ImportFormat::parse(&from)?;
            commands::import::run(commands::import::ImportOptions {
                format,
                input,
                output,
            })
        }
        #[cfg(feature = "embedded-verify")]
        Commands::Extract { input, output } => {
            commands::extract::run(commands::extract::ExtractOptions { input, output })
        }
        #[cfg(not(feature = "embedded-verify"))]
        Commands::ProofDraft { .. }
        | Commands::ForeignImport { .. }
        | Commands::Cubical { .. }
        | Commands::CogRegistry { .. }
        | Commands::CertReplay { .. }
        | Commands::Benchmark { .. }
        | Commands::ProofRepl { .. }
        | Commands::LlmTactic { .. }
        | Commands::DocRender { .. }
        | Commands::CacheClosure { .. }
        | Commands::Tactic { .. }
        | Commands::Audit { .. }
        | Commands::Export { .. }
        | Commands::ExportProofs { .. }
        | Commands::Extract { .. } => Err(CliError::Custom(
            "this command requires the matching verum-verify component".into(),
        )),
        Commands::Tree { duplicates, depth } => {
            let options = commands::tree::TreeOptions {
                duplicates,
                depth,
                all_features: false,
            };
            commands::tree::tree(options)
        }
        Commands::Workspace(ws_cmd) => match ws_cmd {
            WorkspaceCommands::List => commands::workspace::list(),
            WorkspaceCommands::Add { path } => commands::workspace::add(path),
            WorkspaceCommands::Remove { name } => commands::workspace::remove(name),
            WorkspaceCommands::Exec { command } => commands::workspace::exec(command),
        },

        Commands::Stdlib { sub } => match sub {
            StdlibSub::Check { modules, stdlib_path, target, threads } => {
                commands::stdlib_precompile::check(&modules, stdlib_path, target, threads)
            }
            StdlibSub::Precompile {
                stdlib_path,
                out,
                target,
                threads,
                verbose,
            } => commands::stdlib_precompile::run(stdlib_path, out, target, threads, verbose),
            StdlibSub::Install { from, force, verbose } => {
                commands::stdlib_install::run_install(from, force, verbose)
                    .map_err(|e| crate::error::CliError::Custom(format!("{:?}", e)))
            }
            StdlibSub::Verify { verbose } => commands::stdlib_install::run_verify(verbose)
                .map_err(|e| crate::error::CliError::Custom(format!("{:?}", e))),
            StdlibSub::List { verbose } => commands::stdlib_install::run_list(verbose)
                .map_err(|e| crate::error::CliError::Custom(format!("{:?}", e))),
        },

        Commands::Cog { sub } => match sub {
            CogSub::Precompile {
                cog_dir,
                out,
                target,
                verbose,
            } => commands::cog_precompile::run(cog_dir, out, target, verbose),
            CogSub::Reproduce {
                spec,
                source_dir,
                source_tar,
                reference_vbca,
                registry,
                keep_workdir,
                verbose,
            } => commands::cog_reproduce::run(
                spec,
                source_dir,
                source_tar,
                reference_vbca,
                registry,
                keep_workdir,
                verbose,
            ),
        },

        Commands::SmtInfo { json } => {
            #[cfg(feature = "verification")]
            {
                commands::smt_info::execute(json).map_err(|e| CliError::Custom(e.to_string()))
            }
            #[cfg(not(feature = "verification"))]
            {
                let _ = json;
                eprintln!(
                    "{} this build of verum does not include formal-verification support.",
                    "note:".cyan().bold()
                );
                eprintln!(
                    "      rebuild with: {}",
                    "cargo build --features verum_cli/verification".dimmed()
                );
                Ok(())
            }
        }

        Commands::SmtStats { json, reset } => {
            commands::smt_stats::execute(json, reset).map_err(|e| CliError::Custom(e.to_string()))
        }

        Commands::Config { command } => match command {
            ConfigCommands::Show {
                json,
                feature_overrides,
            } => {
                feature_overrides::install(feature_overrides);
                commands::config::execute(json).map_err(|e| CliError::Custom(e.to_string()))
            }
            ConfigCommands::Validate { feature_overrides } => {
                feature_overrides::install(feature_overrides);
                commands::config::validate().map_err(|e| CliError::Custom(e.to_string()))
            }
        },
        Commands::Completions { shell } => {
            clap_complete::generate(shell, &mut Cli::command(), "verum", &mut std::io::stdout());
            Ok(())
        } // NOTE: stdlib command removed - stdlib is now compiled automatically via cache system
        Commands::Arch { cmd } => match cmd {
            ArchCommands::Query { at, json } => {
                commands::arch::query(&at, json)
                    .map_err(|e| CliError::Custom(e.to_string()))
            }
            #[cfg(feature = "embedded-verify")]
            ArchCommands::Explain { cog, format } => {
                let output_format = match format.as_str() {
                    "plain" => commands::audit::AuditFormat::Plain,
                    "json" => commands::audit::AuditFormat::Json,
                    other => {
                        return Err(CliError::InvalidArgument(
                            format!("--format must be 'plain' or 'json', got '{}'", other).into(),
                        ));
                    }
                };
                commands::audit::arch_explain(cog.as_deref(), output_format)
            }
            #[cfg(feature = "embedded-verify")]
            ArchCommands::Catalog {
                format,
                mtac_only,
                season,
            } => {
                let output_format = match format.as_str() {
                    "plain" => commands::audit::AuditFormat::Plain,
                    "json" => commands::audit::AuditFormat::Json,
                    other => {
                        return Err(CliError::InvalidArgument(
                            format!("--format must be 'plain' or 'json', got '{}'", other).into(),
                        ));
                    }
                };
                commands::audit::arch_catalog(output_format, mtac_only, season)
            }
            #[cfg(feature = "embedded-verify")]
            ArchCommands::Check {
                file,
                format,
                strict,
            } => {
                let output_format = match format.as_str() {
                    "plain" => commands::audit::AuditFormat::Plain,
                    "json" => commands::audit::AuditFormat::Json,
                    other => {
                        return Err(CliError::InvalidArgument(
                            format!("--format must be 'plain' or 'json', got '{}'", other).into(),
                        ));
                    }
                };
                commands::audit::arch_check(&file, output_format, strict)
            }
            #[cfg(not(feature = "embedded-verify"))]
            ArchCommands::Explain { .. }
            | ArchCommands::Catalog { .. }
            | ArchCommands::Check { .. } => Err(CliError::Custom(
                "architecture verification commands require the matching verum-verify component"
                    .into(),
            )),
        },
    }
}
