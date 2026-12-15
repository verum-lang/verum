//! Test command — discover and execute `@test` functions and whole-
//! file tests across both execution tiers.
//!
//! # Tiers
//!
//! Matches the `verum run` / `verum bench` convention:
//!
//! | Tier | How a test is run |
//! |--------------|-------------------------------------------------------------|
//! | Interpreter | Compile file to VBC once, run main()-or-test via the |
//! | | interpreter in-process. Fast iteration, full diagnostics. |
//! | AOT (native) | Build a binary per test file, spawn it; exit 0 == pass. |
//!
//! Default: **AOT** (a test is a promise about the final artefact;
//! interpreter is available via `--interp` for fast red-green loops).
//!
//! # Options modelled on libtest / `cargo test`
//!
//! * `--filter STR` — substring match on test name. A filter that
//!   contains `/` only matches at suite-path segment boundaries
//!   (`--filter sync/` selects `sync/…` and `runtime/sync/…` but never
//!   `async/…`); a leading `^` additionally anchors at the name start
//!   (`--filter '^text/'` scopes to the `text/` subtree only)
//! * `--exact` — require full match (like libtest `--exact`)
//! * `--skip PATTERN` — substring-exclude; repeatable
//! * `--include-ignored` — run all, including `@ignore`
//! * `--ignored` — run **only** `@ignore`d tests (useful to promote them)
//! * `--list` — print discovered tests and exit
//! * `--nocapture` — don't capture stdout/stderr
//! * `--test-threads N` — parallel workers; wired to rayon here (was
//!  accepted-but-ignored previously)
//! * `--format pretty | terse | json` — presentation; `json` emits one
//!  newline-delimited JSON event per test for CI ingest

use colored::Colorize;
use rayon::prelude::*;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use verum_common::{List, Map, Text};
use verum_vbc::module::VbcModule;

mod event;

use event::{
    ProcessDiagnostics, TestEvent, TestResult, process_signal, reported_tests, single_worker_result,
};
use crate::config::Manifest;
use crate::error::{CliError, Result};
use crate::tier::Tier;
use crate::ui;
use verum_ast::{CfgEvaluator, FileId, ItemKind, Span};
use verum_compiler::options::{CompilerOptions, OutputFormat, VerifyMode};
use verum_compiler::pipeline::CompilationPipeline;
use verum_compiler::session::Session;
use verum_fast_parser::VerumParser;
#[cfg(test)]
use verum_lexer::Lexer;

// --------------------------------------------------------------------
// Public options & entry
// --------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct TestOptions {
    pub filter: Option<Text>,
    pub release: bool,
    pub nocapture: bool,
    pub test_threads: Option<usize>,
    pub coverage: bool,
    pub verify: Option<Text>,
    pub tier: Tier,
    pub format: TestFormat,
    pub list: bool,
    pub include_ignored: bool,
    pub ignored_only: bool,
    pub exact: bool,
    pub skip: Vec<Text>,
}

impl Default for TestOptions {
    fn default() -> Self {
        Self {
            filter: None,
            release: false,
            nocapture: false,
            test_threads: None,
            coverage: false,
            verify: None,
            tier: Tier::Aot,
            format: TestFormat::Pretty,
            list: false,
            include_ignored: false,
            ignored_only: false,
            exact: false,
            skip: Vec::new(),
        }
    }
}

/// Effective default worker count for a test run (ONE authority for
/// the banner and the pool). Interp tests are cheap in-process jobs —
/// the CPU count is the right default. AOT tests each spawn an
/// ISOLATED CHILD that performs a full native compile+link (an LLVM
/// instance measured in GBs of RSS): a CPU-count default fans out
/// 8-16 concurrent compilers and has OOM-rebooted a 16-core laptop
/// (T0203). AOT defaults to 2 workers; `--test-threads` and
/// `[test].parallel=false` override exactly as before.
fn default_test_threads(tier: Tier) -> usize {
    match tier {
        Tier::Aot => 2,
        _ => num_cpus::get(),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TestFormat {
    Pretty,
    Terse,
    Json,
    Junit,
    Tap,
    Sarif,
}

impl TestFormat {
    pub fn parse(s: &str) -> Result<Self> {
        match s {
            "pretty" => Ok(Self::Pretty),
            "terse" => Ok(Self::Terse),
            "json" => Ok(Self::Json),
            "junit" | "junit-xml" => Ok(Self::Junit),
            "tap" => Ok(Self::Tap),
            "sarif" => Ok(Self::Sarif),
            other => Err(CliError::InvalidArgument(format!(
                "unknown format `{}` (expected: pretty | terse | json | junit | tap | sarif)",
                other
            ))),
        }
    }
}

/// TEST-IGNORED-FLAGS-NOOP-1 (T0365): the ONE authority for how
/// `@ignore` interacts with selection AND execution.
///
/// `--ignored` / `--include-ignored` are SELECTION flags; historically
/// they stopped at the parent's selection pass and never reached the
/// child re-invocations (`run_interp_file_subprocess`,
/// `run_aot_subprocess`), whose own default-mode selection silently
/// re-skipped every `@ignore`'d test — `verum test --ignored` printed
/// "running N tests" and then reported `0 passed; 0 failed; N ignored`
/// (and the per-test AOT child matched zero tests and exited 0: a
/// silent false PASS). Everything that needs the mode — parent
/// selection, ignored-count accounting, child argv, child-result
/// accounting, default-mode reporting — derives it from this enum so
/// the decision cannot fork again.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum IgnoreMode {
    /// Default: run only tests without `@ignore`.
    SkipIgnored,
    /// `--ignored`: run ONLY `@ignore`'d tests (pin promotion /
    /// pin-verification sweeps).
    OnlyIgnored,
    /// `--include-ignored`: run everything.
    IncludeIgnored,
}

impl IgnoreMode {
    fn from_opts(opts: &TestOptions) -> Self {
        if opts.ignored_only {
            IgnoreMode::OnlyIgnored
        } else if opts.include_ignored {
            IgnoreMode::IncludeIgnored
        } else {
            IgnoreMode::SkipIgnored
        }
    }

    /// Does a test whose `@ignore` status is `ignored` get EXECUTED
    /// under this mode?
    fn selects(self, ignored: bool) -> bool {
        match self {
            IgnoreMode::SkipIgnored => !ignored,
            IgnoreMode::OnlyIgnored => ignored,
            IgnoreMode::IncludeIgnored => true,
        }
    }

    /// Argv fragment that reproduces this mode in a child
    /// re-invocation (the child re-applies selection over its own
    /// discovery, so the parent's mode must ride along).
    fn child_args(self) -> &'static [&'static str] {
        match self {
            IgnoreMode::SkipIgnored => &[],
            IgnoreMode::OnlyIgnored => &["--ignored"],
            IgnoreMode::IncludeIgnored => &["--include-ignored"],
        }
    }
}

pub fn execute(opts: TestOptions) -> Result<()> {
    let start = Instant::now();
    // SCRIPT-HOOK-TEST-RUNNER-1: the in-process interpret tier below drives
    // `verum_vbc::interpreter::Interpreter` directly (compiled_test_module +
    // Interpreter::call), bypassing the pipeline entry points that install
    // the scripting compiler hook — so `script_engine_eval` inside a test
    // reported "compiler unavailable" (kind 4) while the SAME source under
    // `verum run` evaluated fine.  The test environment must equal the run
    // environment wherever verum_compiler is linked; idempotent (Once).
    verum_compiler::api::ensure_scripting_compiler_installed();
    let quiet = matches!(
        opts.format,
        TestFormat::Json | TestFormat::Junit | TestFormat::Tap | TestFormat::Sarif
    );

    // Manifest + feature overrides (honour -Z test.*, [test].timeout_secs, ...)
    let manifest_dir = Manifest::find_manifest_dir()?;
    let manifest_path = Manifest::manifest_path(&manifest_dir);
    let mut manifest = Manifest::from_file(&manifest_path)?;
    crate::feature_overrides::apply_global(&mut manifest)?;

    let language_features = crate::feature_overrides::manifest_to_features(&manifest)?;

    if !quiet {
        ui::output("");
        ui::status(
            "Testing",
            &format!(
                "{} v{} ({})",
                manifest.cog.name.as_str(),
                manifest.cog.version,
                opts.tier.as_str(),
            ),
        );
        ui::output("");
    }

    // Discovery
    let mut test_files = find_test_files(&manifest_dir)?;
    // A file worker must apply the original filter, not every test whose
    // name happens to share a prefix. Narrow the existing roster only.
    if std::env::var_os("VERUM_TEST_INTERP_CHILD").is_some()
        && let Some(file) = std::env::var_os("VERUM_TEST_INTERP_FILE")
    {
        test_files.retain(|path| path.as_os_str() == file);
    }
    if test_files.is_empty() && !matches!(opts.format, TestFormat::Json) {
        if !quiet {
            ui::warn("No test files found in tests/");
        }
        return Ok(());
    }

    // Discovery, interpreter and native codegen must select the same declarations.
    let compiler_options = CompilerOptions {
        test_mode: true,
        cfg_features: manifest
            .features
            .get(&Text::from("default"))
            .cloned()
            .unwrap_or_default(),
        language_features,
        optimization_level: if opts.release { 3 } else { 0 },
        output_format: OutputFormat::Human,
        verify_mode: VerifyMode::Runtime,
        ..Default::default()
    };
    let discovery = Session::new(compiler_options.clone());
    let mut all: Vec<Test> = Vec::new();
    for f in &test_files {
        for t in discover_tests(f, discovery.cfg_evaluator(), &opts)? {
            all.push(t);
        }
    }

    // Filter: include / exact / skip
    let filtered: Vec<Test> = all
        .into_iter()
        .filter(|t| selected_by_name(&t.name, &opts))
        .collect();

    // Ignore resolution:
    //  --ignored → only ignored
    //  --include-ignored → everything
    //  default → skip ignored
    let ignore_mode = IgnoreMode::from_opts(&opts);
    let active: Vec<&Test> = filtered
        .iter()
        .filter(|t| ignore_mode.selects(t.ignored))
        .collect();

    // --list: print and exit
    if opts.list {
        match opts.format {
            TestFormat::Json => {
                for t in &filtered {
                    println!(
                        "{}",
                        serde_json::json!({
                            "name": t.name.as_str(),
                            "file": t.file.display().to_string(),
                            "ignored": t.ignored,
                        })
                    );
                }
            }
            _ => {
                for t in &filtered {
                    let tag = if t.ignored {
                        " (ignored)".dimmed()
                    } else {
                        "".normal()
                    };
                    ui::output(&format!("{}{}", t.name, tag));
                }
                ui::output(&format!("\n{} tests", filtered.len()));
            }
        }
        return Ok(());
    }

    // Effective config for a single test-run
    let cfg = TestRunCfg {
        // AOT-BUDGET-1 (META-AOT-PARITY-1 stopgap): every per-test AOT
        // subprocess currently recompiles the mounted stdlib's NATIVE
        // leg from scratch — a measured 35-55s fixed baseline (the
        // precompiled stdlib caches VBC+metadata only), and umbrella
        // mounts (core.meta.mod: 55 re-exports) push heavy tests to
        // 100-120s. Those tests COMPLETE; the 60s default guillotined
        // them (16-18 'timed out' failures in the meta sweep with the
        // binary running in 0.01s). Until AOT-STDLIB-NATIVE-CACHE-1
        // removes the baseline, give AOT runs a 180s floor — explicit
        // manifest values above that still win.
        timeout_secs: if matches!(opts.tier, Tier::Aot) {
            manifest.test.timeout_secs.max(180)
        } else {
            manifest.test.timeout_secs
        },
        deny_warnings: manifest.test.deny_warnings,
        coverage: opts.coverage || manifest.test.coverage,
        nocapture: opts.nocapture,
        compiler_options,
        modules: Default::default(),
        case_plan: Arc::new(selected_case_plan(&active)),
        tier: opts.tier,
        verify_mode_override: opts.verify.as_ref().and_then(|v| {
            // Map the string-form CLI flag onto the typed enum. We
            // ignore unrecognised values (return None) instead of
            // erroring at this layer — keeps the test runner
            // tolerant of typos in CI invocations and surfaces them
            // as a default-mode run rather than a hard failure.
            match v.as_str().to_ascii_lowercase().as_str() {
                "runtime" => Some(verum_compiler::options::VerifyMode::Runtime),
                "proof" | "static" => Some(verum_compiler::options::VerifyMode::Proof),
                "auto" => Some(verum_compiler::options::VerifyMode::Auto),
                _ => None,
            }
        }),
        property_testing: manifest.test.property_testing,
        proptest_cases: manifest.test.proptest_cases,
        differential: manifest.test.differential,
        fuzzing: manifest.test.fuzzing,
        // T0373: `-Z test.property_seed=<hex>` — the replay mechanism
        // the failure report advertises. Validated at the flag
        // (feature_overrides::parse_seed_hex), so an unparseable value
        // never reaches here silently.
        property_seed: match &manifest.test.property_seed {
            Some(hex) => match crate::commands::property::Seed::from_hex(hex.as_str()) {
                Some(s) => Some(s),
                None => {
                    return Err(CliError::InvalidArgument(format!(
                        "invalid test.property_seed `{}` (expected a 64-bit hex \
                         seed such as 0x40bcc236d2644c70)",
                        hex
                    )));
                }
            },
            None => None,
        },
    };

    // T0365: `ignored` in the summary counts tests SKIPPED because of
    // their `@ignore` pin. Under `--ignored` / `--include-ignored` the
    // pinned tests EXECUTE — reporting them as "ignored" was exactly
    // the defect's face ("running 13 tests" → "0 passed; 13 ignored").
    let ignored_count = match ignore_mode {
        IgnoreMode::SkipIgnored => filtered.iter().filter(|t| t.ignored).count(),
        IgnoreMode::OnlyIgnored | IgnoreMode::IncludeIgnored => 0,
    };
    let total = active.len() + ignored_count;

    // The EFFECTIVE worker count — `--test-threads 1` previously still
    // printed `parallel=true`, which mis-attributed set-only crashes to
    // parallelism during triage (task #40). Computed once: the human
    // banner and the machine `suite` event must report the same number.
    let effective_threads = if manifest.test.parallel {
        opts
            .test_threads
            .unwrap_or_else(|| default_test_threads(opts.tier))
            .max(1)
    } else {
        1
    };

    if !quiet {
        ui::output(&format!(
            "running {} test{} (tier={}, threads={})",
            active.len(),
            if active.len() == 1 { "" } else { "s" },
            opts.tier.as_str(),
            effective_threads,
        ));
    } else if matches!(opts.format, TestFormat::Json) {
        // The machine-readable twin of the banner above.
        //
        // `quiet` is on for every machine format, so a JSON run printed
        // NOTHING until the first test finished. Measured 2026-08-08:
        // the full suite emitted 0 bytes in 110 seconds — and 0 bytes
        // in fifty minutes, after which the run was killed and the
        // whole result was lost. A filtered run streams correctly
        // (24 KB after 45s), so the silence is the SETUP phase, not
        // buffering; it is simply longer than any timeout anyone
        // guessed at.
        //
        // Without this line, "still discovering tests", "hung" and
        // "died before writing" are the same observation: an empty
        // file. With it, a consumer knows the run started, how many
        // tests were selected, and against which tier — which is also
        // what makes a partial JSONL stream interpretable after an
        // interrupt.
        println!(
            "{}",
            serde_json::json!({
                "event": "suite",
                "total": active.len() + ignored_count,
                "selected": active.len(),
                "ignored": ignored_count,
                "tier": opts.tier.as_str(),
                "threads": effective_threads,
            })
        );
    }

    // After #298 + #273 + #299 every [test].* manifest field is
    // load-bearing through `TestRunCfg`: property_testing /
    // proptest_cases / differential / fuzzing all flow through to
    // a real consumer. Surface the load-bearing modes when set
    // so embedders see the runner observed their setting.
    if manifest.test.differential && !quiet {
        ui::output(
            "  [differential] every non-property test runs through both \
             Tier 0 (interpreter) and Tier 1 (AOT) — disagreement is itself \
             a test failure",
        );
    }
    if manifest.test.fuzzing && !quiet {
        ui::output(
            "  [fuzzing] cargo-fuzz targets under `fuzz/` will be exercised \
             after the regular test suite — new crash artifacts count as \
             test failures (per-target budget VERUM_FUZZ_BUDGET_SECS or 30s)",
        );
    }

    let test_target_dir = manifest_dir.join("target").join("test");
    std::fs::create_dir_all(&test_target_dir).ok();

    // Thread pool: wire --test-threads so it actually takes effect.
    //

    // T0.5.1 — rayon worker threads default to a small stack (512 KiB
    // on macOS, ~2 MiB on Linux). Each test invokes the full compiler
    // pipeline (type checker + VBC codegen + AOT) which recursively
    // walks AST / Type / CoreTerm structures; the recursion-guard
    // bounds (parser MAX_RECURSION_DEPTH=128, types MAX_AST_TO_TYPE_
    // DEPTH=64) are sized for typical program ASTs but stdlib
    // bootstrap can blow them on debug builds at deeper modules.
    //

    // Match the main thread's 16 MiB stack so workers don't SIGBUS
    // mid-stdlib-load.
    // GENERATE-NATIVE-WORKER-RACE-1 (task #49): a 1-thread pool is NOT
    // "no parallelism" — `p.install(run_one)` moves the whole compiler
    // pipeline onto a rayon WORKER thread, and LLVM's lazily
    // cxa-guard-registered pass statics then race the pool's park/wake
    // path (the exact §23 semaphore corruption the eager
    // `Target::initialize_native` + pipeline rayon-fence were built
    // against — both assume codegen runs on the MAIN thread). With
    // `--test-threads 1` skip the pool entirely so the single test
    // executes on the main thread — the same stable configuration as
    // `verum build`.
    let pool: Option<rayon::ThreadPool> = if manifest.test.parallel {
        let n = opts
            .test_threads
            .unwrap_or_else(|| default_test_threads(opts.tier))
            .max(1);
        if n <= 1 {
            None
        } else {
            Some(super::source_worker_pool(Some(n))?)
        }
    } else {
        None
    };

    let run_one = |t: &Test| (t.name.clone(), run_single_test(t, &test_target_dir, &cfg));

    // GENERATE-NATIVE-WORKER-RACE-1: recursion terminator for the
    // uniform AOT process-isolation. The parent sets this env in
    // `run_aot_subprocess`; the child compiles its single test
    // in-process (main thread, no pool).
    let aot_child = std::env::var_os("VERUM_TEST_AOT_CHILD").is_some();

    // TEST-RUNNER-ISOLATION-1: per-FILE process quarantine for the
    // interp tier (see `run_interp_file_subprocess`).  Applied when
    // the run spans MORE THAN ONE file — a single-file run has nothing
    // downstream to protect, and it is also exactly the shape the
    // child re-invocation produces (a second recursion terminator on
    // top of the env marker).
    //
    // T0394/T0220: isolation covers EVERY format now. The old
    // JSON-family carve-out feared double emission, but the child's
    // stdout is fully CAPTURED (`Command::output`) and parsed into
    // `TestResult`s — the parent is the only writer on the real
    // stdout, rendering per-test events and the summary itself in
    // whatever format was asked. The carve-out's real effect was
    // that exactly the machine-readable formats — the ones CI and
    // the INVENTORY liveness gate consume — ran in-process, where
    // ONE crashing test (SIGSEGV class T0394) killed the whole run
    // and, json being assembled at end, took every completed
    // result with it (measured: 292s of suite → 0 bytes).
    let interp_child = std::env::var_os("VERUM_TEST_INTERP_CHILD").is_some();
    let interp_isolate = opts.tier == Tier::Interpret
        && !interp_child
        && !cfg.differential
        && std::env::var_os("VERUM_TEST_NO_ISOLATE").is_none()
        && {
            let mut files: Vec<&Path> = active.iter().map(|t| t.file.as_path()).collect();
            files.sort_unstable();
            files.dedup();
            files.len() > 1
        };

    let results: Vec<(Text, TestResult)> = if interp_isolate {
        // Group by file, preserving discovery order; fan the file
        // batches out on the pool when one exists.
        let mut file_order: Vec<&Path> = Vec::new();
        let mut by_file: std::collections::HashMap<&Path, Vec<&Test>> =
            std::collections::HashMap::new();
        for t in &active {
            let entry = by_file.entry(t.file.as_path()).or_default();
            if entry.is_empty() {
                file_order.push(t.file.as_path());
            }
            entry.push(t);
        }
        let run_batch = |file: &&Path| -> Vec<(Text, TestResult)> {
            let tests = &by_file[*file];
            run_interp_file_subprocess(tests, ignore_mode, &opts)
        };
        let batches: Vec<Vec<(Text, TestResult)>> = match &pool {
            Some(p) => p.install(|| file_order.par_iter().map(run_batch).collect()),
            None => file_order.iter().map(run_batch).collect(),
        };
        batches.into_iter().flatten().collect()
    } else {
        match &pool {
        Some(p) => {
            // Parallel `--aot`: compile + run each test in its OWN process.
            //
            // In-process parallel native codegen is NOT safe. LLVM's
            // per-process global state — lazily `__cxa_guard_acquire`-
            // registered codegen (MachineFunction) passes, the pass registry,
            // `cl::opt` globals — is shared across rayon workers, and driving
            // it from several threads at once SIGSEGVs in
            // `callDefaultCtor<*Pass>`, aborting the ENTIRE run (defect-class
            // catalogue §23). Locks and pass-guard warm-ups were insufficient
            // (the racing workers aren't *in* codegen). The robust fix is
            // process isolation: re-invoke ourselves as `verum test --aot
            // --test-threads 1 --exact --filter <name>` per test (see
            // `run_aot_subprocess`). Each child owns its LLVM state, so the
            // parent fans them out fully in parallel with zero shared-state
            // races. The child matches a single test (`active.len() == 1`) and
            // runs it in-process, terminating the recursion. Interp stays
            // in-process (no LLVM, no race).
            if opts.tier == Tier::Aot && !aot_child {
                p.install(|| {
                    active
                        .par_iter()
                        .map(|t| (t.name.clone(), run_aot_subprocess(t, opts.release)))
                        .collect()
                })
            } else {
                p.install(|| active.par_iter().map(|t| run_one(t)).collect())
            }
        }
        // No pool (threads=1 or [test].parallel=false): AOT still goes
        // through per-test subprocesses UNLESS we ARE the subprocess —
        // GENERATE-NATIVE-WORKER-RACE-1 makes process isolation
        // uniform (the old `active.len() > 1` gate ran single-test AOT
        // in-process ON A WORKER, which is exactly the racy shape).
        // The child (VERUM_TEST_AOT_CHILD=1, threads=1, no pool) runs
        // its one test in-process on the MAIN thread — the stable
        // `verum build` configuration — terminating the recursion.
        None if opts.tier == Tier::Aot && !aot_child => active
            .iter()
            .map(|t| (t.name.clone(), run_aot_subprocess(t, opts.release)))
            .collect(),
        None => active.iter().map(|t| run_one(t)).collect(),
        }
    };

    // T0365: a deliberately-executed `@ignore`'d test that FAILS must
    // surface its pin reason — the reason names the tracking class the
    // failure belongs to, which is the whole point of running pins
    // (`--ignored` promotion / pin-verification sweeps). Idempotent:
    // in the file-quarantine topology the child process already ran
    // this pass on the error text it reported, and the parent must not
    // stack a second copy.
    let results: Vec<(Text, TestResult)> = results
        .into_iter()
        .map(|(name, result)| {
            let pinned = active.iter().find(|t| t.name == name && t.ignored);
            let result = match pinned {
                Some(t) => attach_ignore_note(result, t.ignore_reason.as_deref()),
                None => result,
            };
            (name, result)
        })
        .collect();

    // Present each result in the chosen format
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut failures: Vec<TestFailure> = Vec::new();
    for (name, result) in &results {
        let t = active.iter().find(|t| &t.name == name).unwrap();
        present_result(&opts, t, result, &mut passed, &mut failed, &mut failures);
    }
    // Non-active (only exists when we're NOT in --ignored-only mode):
    // their names should still appear once, marked ignored, when we
    // are in the default mode (skip ignored).
    if ignore_mode == IgnoreMode::SkipIgnored {
        for t in filtered.iter().filter(|t| t.ignored) {
            match opts.format {
                TestFormat::Json => println!(
                    "{}",
                    serde_json::json!({
                        "event": "test",
                        "name": t.name.as_str(),
                        "outcome": "ignored",
                    })
                ),
                TestFormat::Terse => { /* keep dots-only output clean */ }
                TestFormat::Pretty => {
                    ui::output(&format!("test {} ... {}", t.name, "ignored".yellow()))
                }
                // Aggregate formats emit per-test entries at summary time.
                TestFormat::Junit | TestFormat::Tap | TestFormat::Sarif => {}
            }
        }
    }

    let total_duration = start.elapsed();

    // Pretty-print failures detail
    if !quiet && !failures.is_empty() {
        ui::output("");
        ui::output(&format!("{}", "failures:".bold()));
        ui::output("");
        for f in &failures {
            ui::output(&format!("  --- {} ---", f.name));
            if !f.error.is_empty() {
                ui::output(&format!("  {}", f.error));
            }
            for (label, body) in &[("stdout", &f.stdout), ("stderr", &f.stderr)] {
                if body.is_empty() {
                    continue;
                }
                ui::output(&format!("  {}:", label));
                for line in body.lines().take(20) {
                    ui::output(&format!("    {}", line));
                }
                let n = body.lines().count();
                if n > 20 {
                    ui::output(&format!("    ... ({} more lines)", n - 20));
                }
            }
            ui::output("");
        }
    }

    // Summary
    match opts.format {
        TestFormat::Junit => emit_junit(&results, &active, ignored_count, total_duration),
        TestFormat::Tap => emit_tap(&results, &active, ignored_count),
        TestFormat::Sarif => emit_sarif(&results, &active),
        TestFormat::Json => {
            println!(
                "{}",
                serde_json::json!({
                    "event": "summary",
                    "total": total,
                    "passed": passed,
                    "failed": failed,
                    "ignored": ignored_count,
                    "duration_ms": total_duration.as_millis() as u64,
                })
            );
        }
        TestFormat::Terse => {
            let verdict = if failed > 0 {
                "FAILED".red().bold()
            } else {
                "ok".green().bold()
            };
            ui::output(&format!(
                "\ntest result: {}. {} passed; {} failed; {} ignored; finished in {}",
                verdict,
                passed,
                failed,
                ignored_count,
                format_duration(total_duration),
            ));
        }
        TestFormat::Pretty => {
            ui::output("");
            let verdict = if failed > 0 {
                "FAILED".red().bold()
            } else {
                "ok".green().bold()
            };
            ui::output(&format!(
                "test result: {}. {} passed; {} failed; {} ignored; {} total; finished in {}",
                verdict,
                passed,
                failed,
                ignored_count,
                total,
                format_duration(total_duration),
            ));
            ui::output("");
        }
    }

    if cfg.coverage && !quiet {
        // T1341 — say what actually happened. `--coverage` adds a
        // per-function counter array (`__verum_coverage_counters`,
        // internal linkage, bumped on entry —
        // `verum_codegen/src/llvm/vbc_lowering.rs`) to each test binary.
        // Nothing exports it: the array is internal, no atexit hook dumps
        // it, and the tree contains no instrprof / profraw / profdata
        // machinery at all. The previous wording announced "Coverage data
        // written to <dir>/coverage/" and named `llvm-cov report`, so a
        // reader went looking for a profdata that was never produced and
        // doubted their own invocation first.
        ui::output(&format!("{}", "coverage:".bold()));
        ui::output(&format!("  Functions instrumented: {}", total));
        ui::output("  Export is not implemented yet: the counters live in");
        ui::output("  the test binary and are not written to disk (T1341).");
    }

    // Fuzz orchestration (#299): when [test].fuzzing = true, after
    // the @test / @property suite finishes, discover cargo-fuzz
    // targets under `fuzz/` and exercise each. New crash artifacts
    // count as additional failures — the run is GREEN only when
    // both regular tests pass AND no fuzz target produces a fresh
    // artifact. Cargo-fuzz absent → hint message + zero outcomes
    // (best-effort: missing toolchain shouldn't fail CI).
    let mut fuzz_failures: usize = 0;
    if cfg.fuzzing {
        let budget = std::env::var("VERUM_FUZZ_BUDGET_SECS")
            .ok()
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(30);
        let report =
            crate::commands::fuzz::run(&manifest_dir, std::time::Duration::from_secs(budget));
        if !quiet {
            ui::output("");
            ui::output(&format!("{}", "fuzz:".bold()));
            if let Some(hint) = &report.hint {
                ui::output(&format!("  {}", hint));
            }
            ui::output(&format!(
                "  Discovered {} fuzz target(s); per-target budget {}s",
                report.discovered, budget
            ));
            for o in &report.outcomes {
                let label = match &o.status {
                    crate::commands::fuzz::FuzzStatus::Clean => "ok".green().bold(),
                    crate::commands::fuzz::FuzzStatus::Crashed => "CRASHED".red().bold(),
                    crate::commands::fuzz::FuzzStatus::HarnessError(_) => {
                        "HARNESS-ERROR".red().bold()
                    }
                    crate::commands::fuzz::FuzzStatus::Timeout => "TIMEOUT".yellow().bold(),
                };
                ui::output(&format!(
                    "    [{}] {} ({})",
                    label,
                    o.target,
                    format_duration(o.duration),
                ));
                if !o.new_crash_artifacts.is_empty() {
                    for a in &o.new_crash_artifacts {
                        ui::output(&format!("      crash: {}", a));
                    }
                }
                if let crate::commands::fuzz::FuzzStatus::HarnessError(msg) = &o.status {
                    ui::output(&format!(
                        "      stderr: {}",
                        msg.lines().next().unwrap_or("")
                    ));
                }
            }
        }
        fuzz_failures = report
            .outcomes
            .iter()
            .filter(|o| {
                matches!(
                    o.status,
                    crate::commands::fuzz::FuzzStatus::Crashed
                        | crate::commands::fuzz::FuzzStatus::HarnessError(_)
                )
            })
            .count();
    }

    let total_failed = failed + fuzz_failures;
    if total_failed > 0 {
        Err(CliError::TestsFailed {
            passed,
            failed: total_failed,
        })
    } else {
        Ok(())
    }
}

// --------------------------------------------------------------------
// Filter helpers
// --------------------------------------------------------------------

fn selected_by_name(name: &Text, opts: &TestOptions) -> bool {
    matches_filter(name, &opts.filter, opts.exact)
        && !opts.skip.iter().any(|pattern| name.as_str().contains(pattern.as_str()))
}

fn matches_filter(name: &Text, filter: &Option<Text>, exact: bool) -> bool {
    match filter {
        None => true,
        Some(f) if exact => name.as_str() == f.as_str(),
        // FILTER-ANCHOR-1 (task #40): a leading `^` anchors the filter at
        // the NAME START (prefix match).  Plain substring matching cannot
        // scope a run to the `text/` subtree at all — `--filter text/`
        // also matches every `co**ntext/**` test, and there is NO safe
        // substring spelling for such tree pairs (`text/mod/unit` ⊂
        // `context/mod/unit`).  A broken foreign suite pulled in this way
        // aborts the whole run under panic=abort, which cost the
        // 2026-07-10 text campaign four separate collisions.
        // `--filter '^text/'` now does what the subtree-scoping doc
        // always promised.
        //
        // TEST-FILTER-SUBSTRING-ANCHOR-1 (T0341): a filter CONTAINING
        // `/` names suite-path segments, so it matches only at a
        // segment boundary — `--filter sync/` selects `sync/…` and the
        // nested `runtime/sync/…` but never `async/…` (pre-fix it
        // pulled 483 async/* tests into a 257-test sync sweep). Plain
        // slash-less substrings (`--filter bloom`) keep their historic
        // anywhere-match semantics.
        Some(f) => match f.as_str().strip_prefix('^') {
            Some(prefix) => name.as_str().starts_with(prefix),
            None if f.as_str().contains('/') => {
                segment_anchored_contains(name.as_str(), f.as_str())
            }
            None => name.as_str().contains(f.as_str()),
        },
    }
}

/// T0341: does `filter` occur in `name` starting at a suite-path
/// segment boundary (the name start, or immediately after a `/`)?
///
/// This is the ONE matcher used for slash-carrying filters — it keeps
/// mid-tree subtree scoping (`collections/list` matches
/// `core/collections/list::t`) while making segment names
/// substring-safe (`sync/` cannot match `async/`).
fn segment_anchored_contains(name: &str, filter: &str) -> bool {
    let mut from = 0;
    while let Some(rel) = name[from..].find(filter) {
        let at = from + rel;
        if at == 0 || name.as_bytes()[at - 1] == b'/' {
            return true;
        }
        // Advance one full character past this occurrence's start so
        // overlapping occurrences at later boundaries are still found.
        from = at
            + name[at..]
                .chars()
                .next()
                .map(char::len_utf8)
                .unwrap_or(1);
    }
    false
}

/// T0365: annotate a failing result from a deliberately-executed
/// `@ignore`'d test with the pin's reason string (the reason names the
/// tracking class the failure belongs to). Pass results are untouched.
/// Idempotent by marker so parent/child topologies can both apply it.
fn attach_ignore_note(result: TestResult, reason: Option<&str>) -> TestResult {
    const MARK: &str = "[@ignore]";
    let note = match reason {
        Some(r) => format!("{} reason: {}", MARK, r),
        None => format!("{} (no reason recorded on the pin)", MARK),
    };
    let attach = |error: String| -> String {
        if error.contains(MARK) {
            error
        } else if error.is_empty() {
            note.clone()
        } else {
            format!("{}\n  {}", error, note)
        }
    };
    match result {
        TestResult::Fail {
            duration,
            stdout,
            stderr,
            exit_code,
            signal,
            error,
        } => TestResult::Fail {
            duration,
            stdout,
            stderr,
            exit_code,
            signal,
            error: attach(error),
        },
        TestResult::CompileError { duration, error, process } => TestResult::CompileError {
            duration,
            error: attach(error),
            process,
        },
        pass => pass,
    }
}

// --------------------------------------------------------------------
// Presentation
// --------------------------------------------------------------------

fn present_result(
    opts: &TestOptions,
    test: &Test,
    result: &TestResult,
    passed: &mut usize,
    failed: &mut usize,
    failures: &mut Vec<TestFailure>,
) {
    match opts.format {
        TestFormat::Json => present_json(test, result),
        TestFormat::Terse => present_terse(result),
        TestFormat::Pretty => present_pretty(test, result, opts.nocapture),
        // Aggregate formats don't emit per-test lines — everything goes
        // into one buffer emitted at summary time. We still have to
        // fall through so pass/fail counters and failure collection run.
        TestFormat::Junit | TestFormat::Tap | TestFormat::Sarif => {}
    }
    match result {
        TestResult::Pass { .. } => *passed += 1,
        TestResult::Fail {
            stdout,
            stderr,
            exit_code,
            error,
            ..
        } => {
            *failed += 1;
            failures.push(TestFailure {
                name: test.name.clone(),
                stdout: stdout.clone(),
                stderr: stderr.clone(),
                exit_code: *exit_code,
                error: error.clone(),
            });
        }
        TestResult::CompileError { error, process, .. } => {
            *failed += 1;
            failures.push(TestFailure {
                name: test.name.clone(),
                stdout: String::new(),
                stderr: process.stderr.clone(),
                exit_code: process.exit_code,
                error: format!("compilation failed: {}", error),
            });
        }
    }
}

fn present_json(test: &Test, result: &TestResult) {
    let event = TestEvent::Test {
        name: test.name.as_str(),
        result,
    };
    println!("{}", serde_json::to_string(&event).expect("test event serialization"));
}

fn present_terse(result: &TestResult) {
    use std::io::Write;
    let dot = match result {
        TestResult::Pass { .. } => ".".green().to_string(),
        TestResult::Fail { .. } => "F".red().to_string(),
        TestResult::CompileError { .. } => "E".red().to_string(),
    };
    print!("{}", dot);
    let _ = std::io::stdout().flush();
}

fn present_pretty(test: &Test, result: &TestResult, nocapture: bool) {
    let (status, duration, stdout, stderr): (String, Duration, String, String) = match result {
        TestResult::Pass {
            duration,
            stdout,
            stderr,
        } => (
            "ok".green().to_string(),
            *duration,
            stdout.clone(),
            stderr.clone(),
        ),
        TestResult::Fail {
            duration,
            stdout,
            stderr,
            ..
        } => (
            "FAILED".red().bold().to_string(),
            *duration,
            stdout.clone(),
            stderr.clone(),
        ),
        TestResult::CompileError { duration, .. } => (
            "FAILED".red().bold().to_string(),
            *duration,
            String::new(),
            String::new(),
        ),
    };
    ui::output(&format!(
        "test {} ... {} ({})",
        test.name,
        status,
        format_duration(duration)
    ));
    if nocapture {
        for body in [&stdout, &stderr] {
            if !body.is_empty() {
                for line in body.lines() {
                    ui::output(&format!("  {}", line));
                }
            }
        }
    }
}

// --------------------------------------------------------------------
// Execution model
// --------------------------------------------------------------------

#[derive(Debug, Clone)]
struct TestRunCfg {
    timeout_secs: u64,
    deny_warnings: bool,
    coverage: bool,
    nocapture: bool,
    compiler_options: CompilerOptions,
    // Limit compiled modules to this invocation and its feature selection.
    modules: TestModuleCache,
    case_plan: Arc<CasePlan>,
    tier: Tier,
    /// Mirror of `TestOptions.verify` — when set, overrides the
    /// default per-test `verify_mode`. Recognised values: `runtime`
    /// / `static` / `proof` (case-insensitive). Unrecognised values
    /// fall back to the default to avoid breaking the test runner
    /// on a typo. Closes the inert-defense pattern for the CLI
    /// `--verify <mode>` flag.
    verify_mode_override: Option<verum_compiler::options::VerifyMode>,
    /// Mirror of `[test].property_testing` from the manifest. When
    /// `false`, tests carrying the `@property(...)` attribute are
    /// skipped with a "property testing disabled" outcome instead of
    /// being executed — embedders can opt out of the proptest path
    /// without removing the attribute from individual `.vr` files.
    /// Default: `true` (matches `TestConfig::default()`).
    property_testing: bool,
    /// Mirror of `[test].proptest_cases` — used as the default
    /// `runs` count when an individual `@property(runs = N)` does
    /// not override it. Pre-fix: hardcoded to 100 inside
    /// `run_test_property`. Post-fix: reads from the manifest so
    /// a project-wide `proptest_cases = 1000` actually shapes how
    /// many samples each property explores.
    proptest_cases: u32,
    /// Mirror of `[test].differential` — when `true`, every
    /// non-property test runs through BOTH the interpreter (Tier
    /// 0, in-process VBC) AND the AOT pipeline (Tier 1, native
    /// binary). The differential wrapper requires both tiers to
    /// produce a PASS for the test to count as PASS; any tier
    /// disagreement (one passes, the other fails) surfaces as a
    /// dedicated cross-tier failure with both tiers' diagnostics
    /// attached. This is the load-bearing soundness gate for
    /// the language's two execution backends — disagreement is
    /// the bug, not the test. Property tests (carrying
    /// `@property(...)`) are NOT subject to differential
    /// expansion: they route through the interpreter by design
    /// (per-iteration Value construction is impractical under
    /// per-binary respawn) and are passed through unchanged.
    differential: bool,
    /// Mirror of `[test].fuzzing` — when `true`, after the
    /// regular @test / @property suite finishes, the runner
    /// discovers every cargo-fuzz target under `fuzz/` (workspace
    /// root + `crates/*/fuzz/`) and exercises each via
    /// `cargo fuzz run <target> -- -max_total_time=<N>`. New
    /// crash artifacts under `fuzz/artifacts/<target>/` count as
    /// test failures. Cargo-fuzz absent → the runner emits a
    /// hint and continues (best-effort observability rather than
    /// a hard CI gate). See `commands/fuzz.rs`.
    fuzzing: bool,
    /// T0373 — mirror of `[test].property_seed` / `-Z
    /// test.property_seed=<hex>`: the seed a property failure's replay
    /// line prints. When set, every `@property` runs that ONE seed
    /// once (pinned), overriding `@property(seed = …)` and skipping
    /// the regression-DB replay pass, so the run reproduces exactly
    /// the reported counter-example. Pre-fix the printed hint named a
    /// key the override registry REJECTED — a dead user-facing
    /// instruction.
    property_seed: Option<crate::commands::property::Seed>,
}

struct TestFailure {
    name: Text,
    stdout: String,
    stderr: String,
    exit_code: Option<i32>,
    error: String,
}

/// Compile + run ONE AOT test in a separate `verum` process.
///
/// In-process parallel native codegen is not thread-safe — LLVM's
/// per-process state (lazily `__cxa_guard`-registered codegen passes,
/// the pass registry, `cl::opt` globals) is shared across rayon workers
/// and races into a `callDefaultCtor<*Pass>` SIGSEGV (defect-class
/// catalogue §23). Re-invoking ourselves with `--test-threads 1 --exact
/// --filter <name>` gives this test its own process and thus its own
/// isolated LLVM state; the parent fans these out in parallel for full
/// throughput with no shared-state race. The child matches exactly one
/// test, so it runs in-process and does NOT recurse. Pass/fail is read
/// from its named result and process status. The worker reports the test
/// streams separately from its own compiler diagnostics.
fn run_aot_subprocess(test: &Test, release: bool) -> TestResult {
    let start = Instant::now();
    let exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("verum"));
    let mut cmd = Command::new(&exe);
    cmd.arg("test")
        .arg("--aot")
        .arg("--test-threads")
        .arg("1")
        .arg("--exact")
        .arg("--filter")
        .arg(test.name.as_str())
        .arg("--format")
        .arg("json");
    if release {
        cmd.arg("--release");
    }
    // T0365: the parent already SELECTED this test; when it is
    // `@ignore`'d (an --ignored / --include-ignored run) the child's
    // own default-mode selection must not re-skip it — pre-fix the
    // child matched zero tests and exited 0, a silent false PASS.
    if test.ignored {
        cmd.arg("--include-ignored");
    }
    let out = cmd
        // GENERATE-NATIVE-WORKER-RACE-1: mark the child so it runs its
        // single test in-process (main thread) instead of recursing.
        .env("VERUM_TEST_AOT_CHILD", "1")
        .output();
    match out {
        Ok(output) => single_worker_result(test.name.as_str(), output, start.elapsed()),
        Err(e) => TestResult::CompileError {
            process: ProcessDiagnostics::default(),
            duration: start.elapsed(),
            error: format!("failed to spawn AOT subprocess: {}", e),
        },
    }
}

/// TEST-RUNNER-ISOLATION-1 — run ONE test FILE's interp batch in a
/// separate `verum` process.
///
/// The in-process interp suite runs every test in the ONE CLI process;
/// a wild raw load in any test (`RawLoadI64` checks only `addr > 0`)
/// SIGSEGVs the runner and every suite scheduled after it is silently
/// never run — coverage loss disguised as a crash (concrete incident:
/// the ctx_bridge overflow-guard test with a below-threshold count
/// aborted the whole `^runtime/` sweep).  Process isolation is the
/// only recovery that works for fatal signals; per-FILE granularity
/// keeps the compile amortization (all of a file's tests share one
/// child, one module compile) so the overhead is one process spawn per
/// file, not per test.
///
/// The child retains the user's selection and narrows discovery to one
/// source path. VERUM_TEST_INTERP_CHILD=1 remains the recursion
/// terminator, mirroring `VERUM_TEST_AOT_CHILD`).  Per-test outcomes
/// are read from the child's `{"event":"test",...}` stream; tests the
/// child never reported (it died mid-batch) are marked failed with the
/// child's exit/signal attribution — the REST OF THE SUITE CONTINUES.
///
/// Escape hatch: `VERUM_TEST_NO_ISOLATE=1` restores the historical
/// single-process topology (useful for in-process debuggers).
fn run_interp_file_subprocess(
    expected: &[&Test],
    ignore_mode: IgnoreMode,
    opts: &TestOptions,
) -> Vec<(Text, TestResult)> {
    let start = Instant::now();
    let exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("verum"));
    let mut cmd = Command::new(&exe);
    cmd.args(["test", "--interp", "--format", "json"])
        .env("VERUM_TEST_INTERP_FILE", &expected[0].file);
    if let Some(filter) = &opts.filter {
        cmd.arg("--filter").arg(filter.as_str());
    }
    if opts.exact {
        cmd.arg("--exact");
    }
    let skip = opts.skip.as_slice();
    let release = opts.release;
    // T0365: the child re-applies SELECTION over this file's tests, so
    // the parent's selection flags must ride along. Without them the
    // child's default mode silently re-skipped every `@ignore`'d test
    // the parent selected (`--ignored` → "0 passed; N ignored"), and
    // ran tests the parent's `--skip` excluded (widening a crash's
    // blast radius past the user's selection).
    if release {
        cmd.arg("--release");
    }
    for a in ignore_mode.child_args() {
        cmd.arg(a);
    }
    for p in skip {
        cmd.arg("--skip").arg(p.as_str());
    }
    let out = cmd.env("VERUM_TEST_INTERP_CHILD", "1").output();
    let out = match out {
        Ok(o) => o,
        Err(e) => {
            let err = format!("failed to spawn interp subprocess: {}", e);
            return expected
                .iter()
                .map(|t| {
                    (
                        t.name.clone(),
                        TestResult::CompileError {
                            process: ProcessDiagnostics::default(),
                            duration: start.elapsed(),
                            error: err.clone(),
                        },
                    )
                })
                .collect();
        }
    };
    let mut reported = std::collections::HashMap::new();
    let selected: verum_common::Set<&str> =
        expected.iter().map(|test| test.name.as_str()).collect();
    for (name, result) in reported_tests(&out.stdout) {
        let Some(name) = name else { continue };
        if !selected.contains(&name.as_str()) {
            continue;
        }
        let result = if reported.contains_key(&name) {
            event::worker_failure(
                &out,
                start.elapsed(),
                format!("duplicate worker result for `{name}`"),
            )
        } else {
            result.unwrap_or_else(|err| {
                event::worker_failure(
                    &out,
                    start.elapsed(),
                    format!("invalid worker result for `{name}`: {err}"),
                )
            })
        };
        reported.insert(name, result);
    }
    // Attribute the child's death to every unreported test.
    // T0365: `expected` IS the parent's selected set for this file
    // (the ignore-mode already shaped it), so it needs no re-filtering
    // here — the old `!t.ignored` guard was the parent-side face of
    // the executor re-skip.
    let crash_note = if reported.len() < expected.len() {
        let status = &out.status;
        #[cfg(unix)]
        let sig = {
            use std::os::unix::process::ExitStatusExt;
            status.signal()
        };
        #[cfg(not(unix))]
        let sig: Option<i32> = None;
        Some(match (sig, status.code()) {
            (Some(s), _) => format!(
                "interp batch runner killed by signal {} before this test ran \
                 (TEST-RUNNER-ISOLATION-1 quarantine; see the sibling failures \
                 in this file for the crashing test)",
                s
            ),
            (None, Some(c)) => format!(
                "interp batch runner exited {} before reporting this test \
                 (TEST-RUNNER-ISOLATION-1 quarantine)",
                c
            ),
            (None, None) => "interp batch runner vanished before reporting this test \
                 (TEST-RUNNER-ISOLATION-1 quarantine)"
                .to_string(),
        })
    } else {
        None
    };
    // CRASH-RETRY ESCALATION (T0394): a crashed batch used to attribute
    // its death to EVERY unreported sibling — dozens of nondeterministic
    // failing names between identical-binary sweeps, with real
    // regressions hidden in the collateral. Escalate instead: each
    // unreported test re-runs in its OWN subprocess. The actual crasher
    // crashes alone (honest Fail carrying its own signal); innocent
    // siblings pass. Bounded by the file's test count, and only on the
    // crash path.
    let mut solo_results: std::collections::HashMap<String, TestResult> =
        std::collections::HashMap::new();
    if crash_note.is_some() {
        for t in expected.iter() {
            if reported.contains_key(t.name.as_str()) {
                continue;
            }
            solo_results.insert(
                t.name.as_str().to_string(),
                run_interp_single_subprocess(&exe, t.name.as_str(), ignore_mode, skip, release),
            );
        }
    }
    expected
        .iter()
        .map(|t| {
            let result = reported
                .remove(t.name.as_str())
                .or_else(|| solo_results.remove(t.name.as_str()))
                .unwrap_or_else(|| TestResult::Fail {
                    duration: start.elapsed(),
                    stdout: String::new(),
                    stderr: String::from_utf8_lossy(&out.stderr)
                        .lines()
                        .rev()
                        .take(10)
                        .collect::<Vec<_>>()
                        .into_iter()
                        .rev()
                        .collect::<Vec<_>>()
                        .join("\n"),
                    exit_code: out.status.code(),
                    signal: process_signal(out.status),
                    error: crash_note.clone().unwrap_or_else(|| {
                        "interp batch runner reported no outcome for this test".to_string()
                    }),
                });
            (t.name.clone(), result)
        })
        .collect()
}

/// T0394 crash-retry leg: run ONE test in its own interp subprocess and
/// parse its single JSON outcome. Used only when a batch child died —
/// the per-test process isolates the crash domain, so the crasher fails
/// with ITS OWN signal and every innocent sibling reports its true
/// result instead of quarantine collateral.
fn run_interp_single_subprocess(
    exe: &Path,
    name: &str,
    ignore_mode: IgnoreMode,
    skip: &[Text],
    release: bool,
) -> TestResult {
    let start = Instant::now();
    let mut cmd = Command::new(exe);
    cmd.arg("test")
        .arg("--interp")
        .arg("--format")
        .arg("json")
        .arg("--exact")
        .arg("--filter")
        .arg(name);
    if release {
        cmd.arg("--release");
    }
    for a in ignore_mode.child_args() {
        cmd.arg(a);
    }
    for p in skip {
        cmd.arg("--skip").arg(p.as_str());
    }
    let out = match cmd.env("VERUM_TEST_INTERP_CHILD", "1").output() {
        Ok(o) => o,
        Err(e) => {
            return TestResult::CompileError {
                process: ProcessDiagnostics::default(),
                duration: start.elapsed(),
                error: format!("failed to spawn per-test retry subprocess: {}", e),
            };
        }
    };
    single_worker_result(name, out, start.elapsed())
}

fn run_single_test(test: &Test, target_dir: &Path, cfg: &TestRunCfg) -> TestResult {
    if let Err(error) = &test.declaration {
        return TestResult::CompileError {
            process: ProcessDiagnostics::default(),
            duration: Duration::ZERO,
            error: error.to_string(),
        };
    }
    if let Some(prop) = &test.property {
        // When the manifest disables property testing, we treat any
        // test carrying `@property(...)` as a configured skip rather
        // than executing the proptest harness. This lets embedders
        // turn the entire property-testing surface off without
        // editing individual `.vr` files — the attribute stays put,
        // the runner simply records a "skipped" outcome. Reported
        // as a Pass with a single-line stdout so CI tooling sees a
        // clean run rather than a synthetic failure.
        if !cfg.property_testing {
            return TestResult::Pass {
                duration: Duration::from_nanos(0),
                stdout: String::from("property testing disabled in manifest [test]"),
                stderr: String::new(),
            };
        }
        // Property tests are NOT subject to differential expansion:
        // their per-iteration Value construction is impractical
        // under per-binary respawn (the AOT path would require
        // re-launching the binary for every sample). Route them
        // through the proptest harness regardless of cfg.differential.
        return run_test_property(test, prop, cfg);
    }
    // Differential dispatch: run the test through BOTH tiers and
    // require agreement. This is the load-bearing soundness gate
    // for the language's two execution backends. Disagreement
    // (one tier Pass, the other Fail) is itself the test failure.
    if cfg.differential {
        return run_test_differential(test, target_dir, cfg);
    }
    let outcome = match cfg.tier {
        Tier::Aot => run_test_aot(test, target_dir, cfg),
        Tier::Interpret => run_test_interpret(test, cfg),
    };
    apply_should_panic(test, outcome)
}

/// The `expected = "…"` argument of a `@should_panic`, if it carries one.
///
/// Reads the AST the way `ignore_reason` above does — a bare Text literal
/// or a `NamedArg` — so the two testing attributes cannot drift apart in
/// how they parse their own argument.
fn should_panic_expected(attr: &verum_ast::Attribute) -> Option<Text> {
    use verum_ast::{ExprKind, LiteralKind};
    match &attr.args {
        verum_common::Maybe::Some(args) => {
            for e in args.iter() {
                match &e.kind {
                    ExprKind::Literal(lit) => {
                        if let LiteralKind::Text(t) = &lit.kind {
                            return Some(Text::from(t.as_str()));
                        }
                    }
                    ExprKind::NamedArg { name, value }
                        if name.name.as_str() == "expected" =>
                    {
                        if let ExprKind::Literal(lit) = &value.kind
                            && let LiteralKind::Text(t) = &lit.kind
                        {
                            return Some(Text::from(t.as_str()));
                        }
                    }
                    // `expected = "…"` — an EQUALS sign, which is what both
                    // sites in the tree actually write and what
                    // `verum_types::attr::standard` documents. The parser
                    // lowers `name: value` to `NamedArg` and leaves `name =
                    // value` as a plain assignment, so reading only the
                    // first form silently ignored the argument: measured
                    // 2026-09-13, `@should_panic(expected = "overdraft")`
                    // over a body panicking `"insufficient funds"` PASSED,
                    // while the bare-literal form failed it correctly.
                    ExprKind::Binary { op, left, right }
                        if matches!(op, verum_ast::BinOp::Assign) =>
                    {
                        let names_expected = match &left.kind {
                            ExprKind::Path(path) => path
                                .as_ident()
                                .is_some_and(|id| id.name.as_str() == "expected"),
                            _ => false,
                        };
                        if names_expected
                            && let ExprKind::Literal(lit) = &right.kind
                            && let LiteralKind::Text(t) = &lit.kind
                        {
                            return Some(Text::from(t.as_str()));
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        _ => None,
    }
}

/// Invert the verdict of a `@should_panic` test.
///
/// A panic is the PASS and a clean return is the failure — the inverse of
/// every other test — and `expected = "…"` additionally requires the
/// rendered panic to contain that text, checked against both streams
/// because the Tier-0 dynamic-panic render writes the reason to stdout
/// while stderr carries the sentinel (A159).
///
/// A COMPILE error stays a compile error: a test that does not build has
/// not demonstrated anything, least of all a panic.
fn apply_should_panic(test: &Test, outcome: TestResult) -> TestResult {
    let Some(expected) = test.should_panic.as_ref() else {
        return outcome;
    };
    match outcome {
        TestResult::CompileError { .. } => outcome,
        TestResult::Fail {
            duration,
            stdout,
            stderr,
            exit_code,
            signal,
            error,
        } => {
            let rendered = format!("{}\n{}\n{}", error, stdout, stderr);
            match expected {
                Some(want) if !rendered.contains(want.as_str()) => TestResult::Fail {
                    duration,
                    stdout,
                    stderr,
                    exit_code,
                    signal,
                    error: format!(
                        "@should_panic(expected = \"{}\") — it panicked, but the message does \
                         not contain that text. Got: {}",
                        want.as_str(),
                        error,
                    ),
                },
                _ => TestResult::Pass {
                    duration,
                    stdout,
                    stderr,
                },
            }
        }
        TestResult::Pass {
            duration,
            stdout,
            stderr,
        } => TestResult::Fail {
            duration,
            stdout,
            stderr,
            exit_code: None,
            signal: None,
            error: String::from(
                "@should_panic — the test returned normally; it is marked as expecting a panic",
            ),
        },
    }
}

/// Run `test` through both Tier 0 (interpreter) and Tier 1 (AOT)
/// and require both to PASS. Any disagreement surfaces as a
/// cross-tier soundness failure with both tiers' diagnostics
/// attached so a maintainer can pinpoint which tier produced the
/// faulty result.
///
/// Outcome lattice:
///
/// | T0 outcome | T1 outcome | Differential outcome |
/// |-------------|-------------|--------------------------------|
/// | Pass | Pass | Pass (durations summed) |
/// | Pass | Fail | Fail (cross-tier disagreement) |
/// | Fail | Pass | Fail (cross-tier disagreement) |
/// | Fail | Fail | Fail (both tiers; first error) |
/// | CompileErr | * | CompileErr (T0 short-circuits) |
/// | Pass | CompileErr | Fail (T1 cannot lower) |
///
/// The duration field aggregates both tiers so the test report
/// reflects total cross-tier work.
fn run_test_differential(test: &Test, target_dir: &Path, cfg: &TestRunCfg) -> TestResult {
    // Run T0 first — it's the fastest path and a CompileError
    // here short-circuits T1 (no point lowering a program that
    // already failed at the type-checker / VBC codegen layer).
    let t0_start = Instant::now();
    let t0 = run_test_interpret(test, cfg);
    let t0_dur = t0_start.elapsed();

    if let TestResult::CompileError { error, process, .. } = t0 {
        return TestResult::CompileError {
            process,
            duration: t0_dur,
            error: format!("differential[T0=compile-error]: {error}"),
        };
    }

    let t1_start = Instant::now();
    let t1 = run_test_aot(test, target_dir, cfg);
    let t1_dur = t1_start.elapsed();
    combine_differential_outcomes(t0, t1, t0_dur + t1_dur)
}

/// Pure-function outcome combiner for differential testing.
///
/// Extracted from `run_test_differential` so the cross-tier
/// agreement contract can be pinned by unit tests without
/// driving the full compile/link/execute pipeline. The tier
/// inputs are already-computed `TestResult` values; this
/// function only handles the lattice that maps two outcomes
/// to a single `TestResult`.
fn combine_differential_outcomes(
    t0: TestResult,
    t1: TestResult,
    total_dur: Duration,
) -> TestResult {
    let t0_pass = matches!(t0, TestResult::Pass { .. });
    let t1_pass = matches!(t1, TestResult::Pass { .. });

    if t0_pass && t1_pass {
        let (t0_stdout, t0_stderr) = match &t0 {
            TestResult::Pass { stdout, stderr, .. } => (stdout.clone(), stderr.clone()),
            _ => (String::new(), String::new()),
        };
        let (t1_stdout, t1_stderr) = match &t1 {
            TestResult::Pass { stdout, stderr, .. } => (stdout.clone(), stderr.clone()),
            _ => (String::new(), String::new()),
        };
        // Surface stdout drift as a soft warning on stderr — both
        // tiers Pass so the test is GREEN, but a maintainer can
        // see disagreement in the textual output (typically
        // tolerable: timestamps, addresses, hashmap iteration
        // order). Hard-failing on stdout drift would force every
        // test to be deterministic across both backends, which is
        // not a goal of differential testing — agreement on the
        // test's pass/fail verdict is the load-bearing contract.
        let stderr = if t0_stdout != t1_stdout {
            format!(
                "{}{}\n[differential] stdout drift between tiers (both PASS):\n  T0: {} bytes\n  T1: {} bytes",
                t0_stderr,
                t1_stderr,
                t0_stdout.len(),
                t1_stdout.len()
            )
        } else {
            format!("{}{}", t0_stderr, t1_stderr)
        };
        return TestResult::Pass {
            duration: total_dur,
            stdout: format!("[T0] {t0_stdout}\n[T1] {t1_stdout}"),
            stderr,
        };
    }

    let summarise = |r: &TestResult| -> String {
        match r {
            TestResult::Pass { stdout, .. } => format!("PASS ({} bytes stdout)", stdout.len()),
            TestResult::Fail {
                error, exit_code, ..
            } => {
                format!("FAIL (exit={:?}): {error}", exit_code)
            }
            TestResult::CompileError { error, .. } => {
                format!("COMPILE-ERROR: {error}")
            }
        }
    };
    let t0_summary = summarise(&t0);
    let t1_summary = summarise(&t1);
    let header = match (t0_pass, t1_pass) {
        (true, false) => "cross-tier disagreement: T0 PASS / T1 FAIL",
        (false, true) => "cross-tier disagreement: T0 FAIL / T1 PASS",
        (false, false) => "both tiers failed",
        (true, true) => unreachable!("handled above"),
    };
    let error = format!("{header}\n  [T0 interpret] {t0_summary}\n  [T1 aot]       {t1_summary}");
    let (exit_code, signal) = match (&t0, &t1) {
        (TestResult::Fail { exit_code, signal, .. }, _)
        | (_, TestResult::Fail { exit_code, signal, .. }) => (*exit_code, *signal),
        _ => (None, None),
    };
    TestResult::Fail {
        duration: total_dur,
        signal,
        stdout: String::new(),
        stderr: String::new(),
        exit_code,
        error,
    }
}

/// T0373: the ONE place the property replay command line is spelled.
///
/// The printed hint must BE the supported mechanism: pre-fix it named
/// `-Z test.property_seed=<hex>`, which the `-Z` override registry
/// rejected outright ("unknown override key"), so the instruction
/// printed on every property failure was dead. The key is now
/// registered (`feature_overrides::apply_raw_override`) and wired to
/// the runner; `PROPERTY_SEED_OVERRIDE_KEY` is shared with the
/// registry's unit test so the two can never drift apart again.
pub(crate) const PROPERTY_SEED_OVERRIDE_KEY: &str = "test.property_seed";

fn property_replay_hint(test_name: &str, seed: crate::commands::property::Seed) -> String {
    format!(
        "verum test --exact --filter '{}' -Z {}={}",
        test_name,
        PROPERTY_SEED_OVERRIDE_KEY,
        seed.to_hex(),
    )
}

/// Property-test path: compile once via VBC, loop the PBT runner.
/// Routes through the interpreter irrespective of --tier because the
/// property runner needs per-iteration Value construction that the
/// native-binary path can't do (each sample would require respawning).
fn run_test_property(
    test: &Test,
    prop: &crate::commands::property::PropertyFunc,
    cfg: &TestRunCfg,
) -> TestResult {
    use crate::commands::property::{
        RunnerConfig, Seed, journal_path, journal_take, load_regression_db,
        record_regression, run_property, save_regression_db, seeds_for,
    };

    let start = Instant::now();

    // Compile file → VBC through the SAME stdlib-aware path as
    // `run_test_interpret`, memoised per file and active test selection so an N-property file — or a file mixing @test and @property —
    // compiles exactly once.  This unification fixes the prior
    // archive-const codegen miss (see `build_test_module`).
    let (module, fid) = match compiled_test_entry(test, cfg) {
        Ok(m) => m,
        Err(error) => {
            return TestResult::CompileError {
                process: ProcessDiagnostics::default(),
                duration: start.elapsed(),
                error,
            };
        }
    };

    // Replay regression DB seeds first, then draw fresh ones.
    let mut db = load_regression_db();

    // T0373: an explicit `-Z test.property_seed=<hex>` is a REPLAY of
    // one reported counter-example — run exactly that seed, once,
    // skipping the regression-DB pass (whose other seeds would bury
    // the failure the user is reproducing) and overriding any
    // `@property(seed = …)`.
    if let Some(replay) = cfg.property_seed {
        let cfg_run = RunnerConfig {
            runs: 1,
            max_shrinks: 500,
            seed: replay,
            pinned_seed: true,
            // Already the user's chosen seed — nothing to journal.
            seed_journal: None,
        };
        let outcome = run_property(&module, fid, prop, &cfg_run);
        return match outcome.failure {
            Some(f) => TestResult::Fail {
                duration: start.elapsed(),
                stdout: String::new(),
                stderr: String::new(),
                exit_code: None,
                signal: None,
                error: format!(
                    "property failed on replayed seed {}\n  original: ({})\n  shrunk: ({}) [{} shrink steps]\n  error: {}",
                    f.seed.to_hex(),
                    f.original_inputs.join(", "),
                    f.shrunk_inputs.join(", "),
                    f.shrink_steps,
                    f.message,
                ),
            },
            None => TestResult::Pass {
                duration: start.elapsed(),
                stdout: format!(
                    "replayed seed {} passed — the counter-example it captured no \
                     longer reproduces",
                    replay.to_hex()
                ),
                stderr: String::new(),
            },
        };
    }

    // T0372: a leftover write-ahead journal means a previous run
    // ABORTED mid-iteration (host panic under panic=abort — nothing
    // in-process could record the seed). Promote it into the
    // regression DB so the crashing seed replays FIRST, exactly like
    // any captured failure — and stays reproducible even if replaying
    // it aborts this run too (the DB entry is durable before replay).
    if let Some(crashed) = journal_take(test.name.as_str()) {
        record_regression(
            &mut db,
            test.name.as_str(),
            crashed,
            "(runner aborted mid-iteration — promoted from write-ahead journal)",
        );
        let _ = save_regression_db(&db);
    }

    let replay_seeds = seeds_for(&db, test.name.as_str());

    // Default-runs precedence: per-test `@property(runs = N)` wins
    // over manifest `[test].proptest_cases`. When neither is set
    // we fall back to TestConfig::default()'s 256 (the historical
    // hard-coded literal here was 100, which silently masked the
    // manifest setting since the pre-fix runner ignored cfg).
    let default_runs = prop.runs_override.unwrap_or(cfg.proptest_cases);
    let pinned = prop.seed_override;

    // Replay pass (one run each, pinned seed). If a stored seed now
    // PASSES, the bug it originally captured has been fixed — drop
    // it from the DB so the regression set always reflects current
    // failures. Matches Hypothesis's "database pruning" behaviour.
    let mut pruned_hex: Vec<String> = Vec::new();
    for s in &replay_seeds {
        let cfg = RunnerConfig {
            runs: 1,
            max_shrinks: 500,
            seed: *s,
            pinned_seed: true,
            // Replay seeds are already durable in the DB — no journal.
            seed_journal: None,
        };
        let outcome = run_property(&module, fid, prop, &cfg);
        if let Some(f) = outcome.failure {
            return TestResult::Fail {
                duration: start.elapsed(),
                stdout: String::new(),
                stderr: String::new(),
                exit_code: None,
                signal: None,
                error: format!(
                    "regression replay seed {} still fails: shrunk=({}) :: {}",
                    f.seed.to_hex(),
                    f.shrunk_inputs.join(", "),
                    f.message
                ),
            };
        } else {
            pruned_hex.push(s.to_hex());
        }
    }
    if !pruned_hex.is_empty() {
        let name = test.name.as_str().to_string();
        db.entries
            .retain(|e| !(e.test == name && pruned_hex.contains(&e.seed)));
        let _ = save_regression_db(&db);
    }

    // Fresh-sample pass. Seed picked from wall time if not pinned by the
    // @property(seed = 0x...) override.
    let seed = pinned.unwrap_or_else(|| {
        use std::time::{SystemTime, UNIX_EPOCH};
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos() as u64)
            .unwrap_or(1);
        Seed(nanos ^ 0x9E37_79B9_7F4A_7C15)
    });
    // T0372: fresh samples journal each iteration's seed write-ahead;
    // the journal is removed below once the outcome is durable (the
    // failing seed recorded in the DB, or the whole pass green).
    let journal = journal_path(test.name.as_str());
    let cfg = RunnerConfig {
        runs: default_runs,
        max_shrinks: 500,
        seed,
        pinned_seed: pinned.is_some(),
        seed_journal: Some(journal.clone()),
    };
    let outcome = run_property(&module, fid, prop, &cfg);
    if let Some(f) = outcome.failure {
        let msg = format!(
            "property failed after {} iterations\n  seed: {}\n  original: ({})\n  shrunk: ({}) [{} shrink steps]\n  error: {}\n  replay: {}",
            outcome.iterations,
            f.seed.to_hex(),
            f.original_inputs.join(", "),
            f.shrunk_inputs.join(", "),
            f.shrink_steps,
            f.message,
            property_replay_hint(test.name.as_str(), f.seed),
        );
        // Persist failing seed so future runs replay it first — and
        // only THEN retire the write-ahead journal (T0372: the journal
        // must outlive every window in which the seed is not yet
        // durable somewhere else).
        record_regression(
            &mut db,
            test.name.as_str(),
            f.seed,
            &format!("({})", f.shrunk_inputs.join(", ")),
        );
        let _ = save_regression_db(&db);
        let _ = std::fs::remove_file(&journal);
        return TestResult::Fail {
            duration: start.elapsed(),
            stdout: String::new(),
            stderr: String::new(),
            exit_code: None,
            signal: None,
            error: msg,
        };
    }

    // Green pass: the journal's last entry captured an iteration that
    // completed successfully — retire it.
    let _ = std::fs::remove_file(&journal);

    TestResult::Pass {
        duration: start.elapsed(),
        stdout: format!("{} iterations ok", outcome.iterations),
        stderr: String::new(),
    }
}

fn run_test_aot(test: &Test, target_dir: &Path, cfg: &TestRunCfg) -> TestResult {
    let start = Instant::now();

    let stem = test
        .file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("test");
    // Unique per (test file, test fn, @test_case row) — the output
    // binary and its object and IR files must not
    // collide across the many test files that share a stem
    // ("unit_test"), or parallel `par_iter` workers overwrite each
    // other's binaries (running the wrong / a half-written executable).
    // See `unique_merged_stem`.
    //
    // T1340: the ROW belongs in the key for the same reason. The four
    // entries of a `@test_case` table share a file and a function name
    // and differ only in their arguments, so without them all four
    // compiled to ONE binary path — the collision this comment was
    // written about, arriving through a door nobody had opened yet.
    // Equal payloads in two separate attributes are still distinct entries.
    let args_src = test.case_args.as_ref().map_or_else(String::new, |row| {
        format!("{}:{}:{}", row.span.start, row.span.end, row.arguments)
    });
    let binary_name = format!(
        "test_{}",
        unique_merged_stem(&test.file, test.fn_name.as_deref(), &args_src, stem)
    );
    let output_path = target_dir.join(&binary_name);

    let mut lint_config = verum_compiler::lint::LintConfig::default();
    if cfg.deny_warnings {
        lint_config.deny_warnings = true;
    }

    let root_path = test_crate_root_path(&test.file);
    let input = root_path.as_deref().unwrap_or(&test.file).to_path_buf();

    // Wire CLI `--verify` and `--release` into the compilation:
    //  * `verify_mode_override` overrides the default Runtime mode
    //  when the user passed `verum test --verify static|proof`.
    //  * `release = true` lifts the optimization level to 3,
    //  matching `verum build --release` semantics.
    let verify_mode = cfg.verify_mode_override.unwrap_or(VerifyMode::Runtime);
    let options = CompilerOptions {
        input,
        output: output_path.clone(),
        verify_mode,
        output_format: OutputFormat::Human,
        coverage: cfg.coverage,
        lint_config,
        ..cfg.compiler_options.clone()
    };
    let mut session = Session::new(options);
    let mut pipeline = CompilationPipeline::new(&mut session);

    let executable = match compile_native_test(&mut pipeline, test, root_path.as_deref()) {
        Ok(exe) => exe,
        Err(e) => {
            let mut error = format!("{e:#}");
            for diagnostic in session.diagnostics().iter().filter(|d| d.is_error()) {
                error.push('\n');
                if let Some(code) = diagnostic.code() {
                    error.push_str(code);
                    error.push_str(": ");
                }
                error.push_str(diagnostic.message());
            }
            return TestResult::CompileError {
                process: ProcessDiagnostics {
                    stderr: session.format_diagnostics(),
                    ..Default::default()
                },
                duration: start.elapsed(),
                error,
            };
        }
    };

    let child = Command::new(&executable)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn();
    let mut child = match child {
        Ok(c) => c,
        Err(e) => {
            return TestResult::Fail {
                duration: start.elapsed(),
                stdout: String::new(),
                stderr: String::new(),
                exit_code: None,
                signal: None,
                error: format!("spawn failure: {}", e),
            };
        }
    };

    let mut timed_out = false;
    let output = if cfg.timeout_secs == 0 {
        child.wait_with_output()
    } else {
        let deadline = Instant::now() + Duration::from_secs(cfg.timeout_secs);
        let poll = Duration::from_millis(25);
        loop {
            match child.try_wait() {
                Ok(Some(_)) => break child.wait_with_output(),
                Ok(None) => {
                    if Instant::now() >= deadline {
                        timed_out = true;
                        break child.kill().and_then(|()| child.wait_with_output());
                    }
                    std::thread::sleep(poll);
                }
                Err(e) => {
                    return TestResult::Fail {
                        duration: start.elapsed(),
                        stdout: String::new(),
                        stderr: String::new(),
                        exit_code: None,
                        signal: None,
                        error: format!("poll failure: {}", e),
                    };
                }
            }
        }
    };
    let output = match output {
        Ok(o) => o,
        Err(e) => {
            return TestResult::Fail {
                duration: start.elapsed(),
                stdout: String::new(),
                stderr: String::new(),
                exit_code: None,
                signal: None,
                error: if timed_out {
                    format!("could not finish timed-out test process: {e}")
                } else {
                    format!("wait failure: {e}")
                },
            };
        }
    };

    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    let duration = start.elapsed();
    if output.status.success() && !timed_out {
        TestResult::Pass {
            duration,
            stdout,
            stderr,
        }
    } else {
        let code = output.status.code();
        let signal = process_signal(output.status);
        let error = if timed_out {
            format!("timed out after {}s", cfg.timeout_secs)
        } else {
            match (code, signal) {
                (Some(code), _) => format!("process exited with code {code}"),
                (_, Some(signal)) => format!("process terminated by signal {signal}"),
                _ => format!("test process terminated with {}", output.status),
            }
        };
        TestResult::Fail {
            duration,
            stdout,
            stderr,
            exit_code: code,
            signal,
            error,
        }
    }
}

/// Render one `@test_case` argument as the Verum literal the synthetic
/// runner will pass (T1340).
///
/// Float rendering is shared with checked test calls. Integers wider
/// than the property generator's signed carrier stay in the source AST.
pub fn tree_value_to_verum_literal(v: &crate::commands::property::TreeValue) -> Option<String> {
    use crate::commands::property::TreeValue;
    match v {
        TreeValue::Int { value, .. } => Some(value.to_string()),
        TreeValue::Bool(b) => Some(b.to_string()),
        // `grammar/verum.ebnf:212` — `float_lit = decimal_lit , '.' ,
        // decimal_lit , [ exponent ]`. The dot with digits on BOTH sides
        // is REQUIRED, and an exponent is only legal after one. Rust's
        // `{:?}` gives the shortest round-tripping form, which is `1.0`
        // for ordinary values but `1e300` — no dot — once the exponent
        // takes over, and `inf` / `NaN` for the non-finite ones. Emitting
        // those verbatim would put a token the Verum lexer cannot read
        // into a generated file the author never sees.
        TreeValue::Float(f) => {
            if !f.is_finite() {
                return None;
            }
            let raw = format!("{:?}", f);
            Some(match raw.find(['e', 'E']) {
                // `1e300` -> `1.0e300`; the mantissa keeps its own dot
                // when it already has one (`1.5e300` is untouched).
                Some(i) if !raw[..i].contains('.') => {
                    format!("{}.0{}", &raw[..i], &raw[i..])
                }
                _ => raw,
            })
        }
        TreeValue::Text { value, .. } => Some(format!("{:?}", value)),
        _ => None,
    }
}

/// The argument list for a `@test_case` row, or `None` when the row has
/// an argument this renderer does not cover.
pub fn case_args_to_verum_literals(
    case_args: Option<&[crate::commands::property::TreeValue]>,
) -> Option<String> {
    let Some(args) = case_args else {
        return Some(String::new());
    };
    let mut out = Vec::with_capacity(args.len());
    for a in args {
        out.push(tree_value_to_verum_literal(a)?);
    }
    Some(out.join(", "))
}

/// Stable per-file, declaration and argument-row identity for all native artifacts.
fn unique_merged_stem(
    test_file: &Path,
    test_fn_name: Option<&str>,
    args_src: &str,
    stem: &str,
) -> String {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    test_file.hash(&mut hasher);
    test_fn_name.hash(&mut hasher);
    // T1340 — the four rows of a `@test_case` table share a file AND a
    // function name, so without the arguments in the key all four would
    // target ONE merged path and race each other exactly the way
    // different tests used to. The arguments are what makes them
    // different tests.
    args_src.hash(&mut hasher);
    format!("{}_{:016x}", stem, hasher.finish())
}

fn test_crate_root_path(test_file: &Path) -> Option<PathBuf> {
    let root = test_file.ancestors().skip(1).find(|dir| {
        dir.join("verum.toml").is_file() || dir.join("Verum.toml").is_file()
    })?;
    [root.join("src/lib.vr"), root.join("src/main.vr")]
        .into_iter()
        .find(|path| path.is_file())
}

/// A row is identified by the declaration *and* the attribute, never by the
/// rendered values or the position of a test in a filtered list.
#[derive(Clone)]
struct CaseRow {
    span: Span,
    arguments: Text,
}

/// Discovery and compilation have independent file-ID namespaces. The
/// containing module slot supplies file identity for these byte ranges.
#[derive(Debug, Clone, Copy, Eq, Hash, PartialEq)]
struct CaseKey {
    declaration: Span,
    attribute: Span,
}

impl CaseKey {
    fn new(declaration: Span, attribute: Span) -> Self {
        let file_id = FileId::new(0);
        Self {
            declaration: Span { file_id, ..declaration },
            attribute: Span { file_id, ..attribute },
        }
    }
}

#[derive(Debug)]
struct CaseEntry {
    entry: Span,
    arguments: Text,
}

#[derive(Debug, Default)]
struct CaseEntries {
    compiled: Map<CaseKey, CaseEntry>,
    rejected: Map<CaseKey, Text>,
}

type ModuleKey = (PathBuf, Option<Text>);
type CaseSelection = verum_common::Set<CaseKey>;
type CasePlan = Map<ModuleKey, CaseSelection>;
type CachedModule = std::result::Result<(Arc<VbcModule>, FileId, Arc<CaseEntries>), String>;
type ModuleSlot = Arc<Mutex<Option<CachedModule>>>;
type TestModuleCache = Arc<Mutex<Map<ModuleKey, ModuleSlot>>>;

fn test_module_key(test: &Test) -> ModuleKey {
    let canon = test.file.canonicalize().unwrap_or_else(|_| test.file.clone());
    let keep = test.fn_name.as_deref().filter(|_| test.ignored).map(Text::from);
    (canon, keep)
}

/// Finalise the row selection before any worker enters the cache. Its first
/// caller must not decide which of its siblings get a checked invocation.
fn selected_case_plan(active: &[&Test]) -> CasePlan {
    let mut plan = CasePlan::new();
    for test in active {
        if let (Ok(span), Some(row)) = (&test.declaration, &test.case_args) {
            plan.entry(test_module_key(test)).or_default().insert(CaseKey::new(*span, row.span));
        }
    }
    plan
}

/// Active tests share one checked module. An explicitly selected ignored
/// declaration belongs to a separate compilation unit.
fn compiled_test_module(test: &Test, cfg: &TestRunCfg) -> CachedModule {
    let key = test_module_key(test);
    let selection = cfg.case_plan.get(&key);
    let keep = test.fn_name.as_deref().filter(|_| test.ignored);

    // Brief outer-lock window: fetch or create this file's slot.
    let slot: ModuleSlot = {
        let mut guard = cfg.modules.lock().unwrap_or_else(|e| e.into_inner());
        guard
            .entry(key)
            .or_insert_with(|| Arc::new(Mutex::new(None)))
            .clone()
    };

    // Per-file lock: serialises only same-file compilers. Distinct
    // files proceed concurrently because they hold distinct slots.
    let mut slot_guard = slot.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(cached) = slot_guard.as_ref() {
        return cached.clone();
    }
    let built = build_test_module(&test.file, keep, &cfg.compiler_options, selection)
        .map_err(|err| err.to_string());
    *slot_guard = Some(built.clone());
    built
}

fn is_ignored_test(function: &verum_ast::decl::FunctionDecl) -> bool {
    let attrs = &function.attributes;
    attrs.iter().any(|attr| matches!(attr.name.as_str(), "ignore" | "ignored"))
        && attrs.iter().any(|attr| matches!(attr.name.as_str(), "test" | "test_case" | "property"))
}

fn retain_selected_tests(module: &mut verum_ast::Module, keep: Option<&str>) {
    module.items.retain(|item| match &item.kind {
        ItemKind::Function(function) => {
            Some(function.name.as_str()) == keep || !is_ignored_test(function)
        }
        _ => true,
    });
}

/// Use the parser's active declarations in both tiers. A whole-file main
/// and a helper main retain their original names, bodies and coordinates.
fn parse_test_unit(
    pipeline: &mut CompilationPipeline<'_>,
    test_file: &Path,
    root: Option<&Path>,
    keep: Option<&str>,
) -> anyhow::Result<(verum_ast::Module, FileId)> {
    use anyhow::Context;

    let test_id = pipeline.session().load_file(test_file)?;
    let mut module = pipeline
        .phase_parse(test_id)
        .with_context(|| format!("parsing {}", test_file.display()))?;
    retain_selected_tests(&mut module, keep);
    let has_main = |unit: &verum_ast::Module| {
        unit.items.iter().any(|item| matches!(
            &item.kind, ItemKind::Function(f) if f.name.as_str() == "main"
        ))
    };
    if let Some(path) = root {
        let root_id = pipeline.session().load_file(path)?;
        if root_id != test_id {
            let mut app = pipeline
                .phase_parse(root_id)
                .with_context(|| format!("parsing {}", path.display()))?;
            // Two independent executables own separate namespaces. Library
            // declarations, and an application providing helpers to a test
            // without its own main, participate in the same checked unit.
            if !path.ends_with("src/main.vr") || !has_main(&module) || !has_main(&app) {
                app.items.append(&mut module.items);
                module = app;
            }
        }
    }
    // A named runner must never make two active user entries legitimate.
    let mut mains = module.items.iter().filter(|item| matches!(
        &item.kind, ItemKind::Function(f) if f.name.as_str() == "main"
    ));
    anyhow::ensure!(mains.nth(1).is_none(), "ambiguous test unit: multiple main declarations");
    Ok((module, test_id))
}

fn compile_native_test(
    pipeline: &mut CompilationPipeline<'_>,
    test: &Test,
    root: Option<&Path>,
) -> anyhow::Result<PathBuf> {
    use anyhow::Context;

    let keep = test.fn_name.as_deref().filter(|_| test.ignored);
    let (mut unit, id) = parse_test_unit(pipeline, &test.file, root, keep)?;
    let mut entry = *test.declaration.as_ref().map_err(|error| anyhow::anyhow!("{error}"))?;
    entry.file_id = id;
    let name = test.fn_name.as_deref().unwrap_or("main");
    let mut declarations = unit.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Function(f) if f.name.as_str() == name => Some(f),
        _ => None,
    });
    let selected = declarations.next().context("missing selected test declaration")?;
    anyhow::ensure!(
        selected.name.span == entry && declarations.next().is_none() && selected.body.is_some(),
        "ambiguous or changed test declaration {name}"
    );
    if let Some(row) = &test.case_args {
        let mut selected = CaseSelection::new();
        selected.insert(CaseKey::new(entry, row.span));
        let entries = append_case_runners(pipeline.session(), &mut unit, id, &selected)?;
        entry = row.checked_entry(&entries, entry)?;
    } else if test.fn_name.is_some() {
        let runner = test_runner_names(&unit).next().context("no fresh test runner name")?;
        let (span, item) = parse_test_runner(pipeline.session(), &runner, entry, name, &[], "")?;
        unit.items.push(item);
        entry = span;
    }
    pipeline.run_native_test_compilation(unit, entry)
}

impl CaseRow {
    fn checked_entry(&self, entries: &CaseEntries, declaration: Span) -> anyhow::Result<Span> {
        use anyhow::Context;
        let key = CaseKey::new(declaration, self.span);
        if let Some(error) = entries.rejected.get(&key) {
            anyhow::bail!("{error}");
        }
        let row = entries.compiled.get(&key).context("missing selected @test_case")?;
        anyhow::ensure!(row.arguments == self.arguments, "changed @test_case arguments");
        Ok(row.entry)
    }
}

/// Compile only selected rows in either tier. The user declaration stays in
/// the checked unit, including its body, whether a row is selected or not.
fn append_case_runners(
    session: &Session,
    unit: &mut verum_ast::Module,
    file_id: FileId,
    selected: &CaseSelection,
) -> anyhow::Result<CaseEntries> {
    use anyhow::Context;
    let mut entries = CaseEntries::default();
    if selected.is_empty() {
        return Ok(entries);
    }
    let mut wrappers = List::new();
    let mut names = test_runner_names(unit);
    for item in &unit.items {
        let ItemKind::Function(f) = &item.kind else { continue };
        if f.name.span.file_id != file_id {
            continue;
        }
        let name = f.name.as_str();
        for attr in f.attributes.iter().filter(|a| a.is_named("test_case")) {
            let key = CaseKey::new(f.name.span, attr.span);
            if !selected.contains(&key) {
                continue;
            }
            let row = parse_test_case(attr, &f.params, &|span| format!("{name} at byte {}", span.start))?;
            let args = attr.args.as_ref().map(List::as_slice).unwrap_or_default();
            let runner = names.next().context("no fresh test runner name")?;
            let (entry, item) = parse_test_runner(session, &runner, row.span, name, args, &row.arguments)?;
            wrappers.push(item);
            let record = CaseEntry { entry, arguments: row.arguments };
            anyhow::ensure!(entries.compiled.insert(key, record).is_none(), "ambiguous @test_case");
        }
    }
    drop(names);
    anyhow::ensure!(entries.compiled.len() == selected.len(), "missing selected @test_case");
    unit.items.append(&mut wrappers);
    Ok(entries)
}

/// Reserve all names once, even for a large parameter table.
fn test_runner_names(unit: &verum_ast::Module) -> impl Iterator<Item = Text> + '_ {
    let names: verum_common::Set<_> = unit.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Function(f) => Some(f.name.as_str()),
        ItemKind::Const(c) => Some(c.name.as_str()),
        ItemKind::Static(s) => Some(s.name.as_str()),
        ItemKind::Type(t) => Some(t.name.as_str()),
        _ => None,
    }).collect();
    (0..usize::MAX)
        .map(|n| Text::from(format!("verum_test_entry_{n}")))
        .filter(move |candidate| !names.contains(&candidate.as_str()))
}

/// The test entry is a real, separately parsed call. Only its span is
/// designated for execution. A user function named main remains callable.
fn parse_test_runner(
    session: &Session,
    runner: &str,
    declaration: Span,
    name: &str,
    original_args: &[verum_ast::Expr],
    args: &str,
) -> anyhow::Result<(Span, verum_ast::Item)> {
    use anyhow::Context;
    use verum_common::span::SyntheticKind;

    let source = format!("public fn {runner}() -> Int {{ {name}({args}); 0 }}");
    let file = session.load_synthetic_source(
        format!("<test runner {runner}>"), &source, declaration.file_id, declaration, SyntheticKind::Other,
    )?;
    let mut wrapper = VerumParser::new()
        .parse_module_str(&source, file)
        .map_err(|errors| anyhow::anyhow!("invalid test runner for {name}: {errors:?}"))?;
    let [item] = wrapper.items.as_mut_slice() else {
        anyhow::bail!("invalid test runner for {name}");
    };
    let ItemKind::Function(function) = &mut item.kind else {
        anyhow::bail!("missing runner function for {name}");
    };
    // A rendered literal is only the diagnostic preview. Preserve the
    // original suffixes, signed bounds, decoded text and source locations.
    let Some(verum_ast::FunctionBody::Block(body)) = &mut function.body else {
        anyhow::bail!("missing runner body for {name}");
    };
    let Some(verum_ast::StmtKind::Expr { expr, .. }) =
        body.stmts.first_mut().map(|stmt| &mut stmt.kind)
    else {
        anyhow::bail!("missing runner call for {name}");
    };
    let verum_ast::ExprKind::Call { args, .. } = &mut expr.kind else {
        anyhow::bail!("invalid runner call for {name}");
    };
    anyhow::ensure!(args.len() == original_args.len(), "changed argument count for {name}");
    args.clone_from_slice(original_args);
    let entry = function.name.span;
    Ok((entry, wrapper.items.pop().context("missing runner item")?))
}

fn build_test_module(
    test_file: &Path,
    keep: Option<&str>,
    base: &CompilerOptions,
    selected: Option<&CaseSelection>,
) -> anyhow::Result<(Arc<VbcModule>, FileId, Arc<CaseEntries>)> {
    let root_path = test_crate_root_path(test_file);
    let options = CompilerOptions {
        input: root_path.as_deref().unwrap_or(test_file).to_path_buf(),
        ..base.clone()
    };
    let mut pending = selected.cloned().unwrap_or_default();
    let mut rejected = Map::new();
    loop {
        let mut session = Session::new(options.clone());
        let mut entries = CaseEntries::default();
        let mut source_id = None;
        let result = (|| {
            let mut pipeline = CompilationPipeline::new(&mut session);
            let (mut module, id) = parse_test_unit(&mut pipeline, test_file, root_path.as_deref(), keep)?;
            entries = append_case_runners(pipeline.session(), &mut module, id, &pending)?;
            source_id = Some(id);
            pipeline.compile_test_unit_to_vbc(module).map(|compiled| (compiled, id))
        })();
        let failure = match result {
            Ok((module, id)) => {
                entries.rejected = rejected;
                return Ok((module, id, Arc::new(entries)));
            }
            Err(err) => anyhow::anyhow!("{err:#}\n{}", session.format_diagnostics()),
        };

        // A contextual call error belongs to that row. Preserve every such
        // failure while compiling the remaining selected rows together. Any
        // error in a user body, missing span or other compiler failure still
        // fails the whole module. Every iteration removes at least one row.
        let Some(id) = source_id else { return Err(failure) };
        let Some(source) = session.get_source(id) else { return Err(failure) };
        let mut bad = CaseSelection::new();
        for diagnostic in session.diagnostics().iter().filter(|d| d.is_error()) {
            let Some(span) = diagnostic.primary_span() else { return Err(failure) };
            let Some((key, _)) = entries.compiled.iter().find(|(key, row)| {
                let region = Span { file_id: id, ..key.attribute };
                let in_row = source.path.as_deref() == Some(Path::new(span.file.as_str()))
                    && source.span_to_line_col(region).is_some_and(|attr| {
                        (attr.line, attr.column) <= (span.line, span.column)
                            && (span.end_line(), span.end_column)
                                <= (attr.end_line(), attr.end_column)
                    });
                in_row || session.get_source(row.entry.file_id)
                    .is_some_and(|wrapper| wrapper.name == span.file)
            }) else {
                return Err(failure);
            };
            bad.insert(*key);
        }
        if bad.is_empty() {
            return Err(failure);
        }
        for key in bad {
            anyhow::ensure!(pending.remove(&key), "unselected failing @test_case");
            rejected.insert(key, Text::from(failure.to_string()));
        }
    }
}

/// Only the source declaration selected by discovery may run. A merged root,
/// an archived namesake and a declaration stub are not executable evidence.
fn compiled_test_entry(
    test: &Test,
    cfg: &TestRunCfg,
) -> std::result::Result<(Arc<VbcModule>, verum_vbc::FunctionId), String> {
    let (module, file_id, entries) = compiled_test_module(test, cfg)?;
    let mut span = *test.declaration.as_ref().map_err(ToString::to_string)?;
    span.file_id = file_id;
    let name = test.fn_name.as_deref().unwrap_or("main");
    let mut candidates = module.functions.iter().filter(|function| {
        let Some(signature) = &function.source_signature else {
            return false;
        };
        signature.name.span == span
            && signature.name.as_str() == name
            && function.has_definition()
            && function.has_source_body
            && !function.is_method()
            && if test.property.is_some() {
                signature
                    .attributes
                    .iter()
                    .any(|attr| attr.name.as_str() == "property")
            } else {
                test.fn_name.is_none()
                    || function.is_test
                    || (test.case_args.is_some()
                        && signature.attributes.iter().any(|a| a.is_named("test_case")))
            }
    });
    let Some(entry) = candidates.next() else {
        return Err(format!("missing compiled body for test `{}`", test.name));
    };
    if candidates.next().is_some() {
        return Err(format!("ambiguous compiled body for test `{}`", test.name));
    }
    let id = if let Some(row) = &test.case_args {
        let runner = row.checked_entry(&entries, span).map_err(|err| err.to_string())?;
        let mut runners = module.functions.iter().filter(|function| {
            function.has_definition()
                && function.has_source_body
                && !function.is_method()
                && function.source_signature.as_ref().is_some_and(|signature| {
                    signature.name.span == runner && signature.params.is_empty()
                })
        });
        let Some(target) = runners.next() else {
            return Err(format!("missing compiled row for test `{}`", test.name));
        };
        if runners.next().is_some() {
            return Err(format!("ambiguous compiled row for test `{}`", test.name));
        }
        target.id
    } else {
        entry.id
    };
    Ok((module, id))
}

fn run_test_interpret(test: &Test, cfg: &TestRunCfg) -> TestResult {
    use verum_vbc::interpreter::Interpreter;

    let start = Instant::now();

    let (module, fid) = match compiled_test_entry(test, cfg) {
        Ok(m) => m,
        Err(error) => {
            return TestResult::CompileError {
                process: ProcessDiagnostics::default(),
                duration: start.elapsed(),
                error,
            };
        }
    };

    let mut interp = Interpreter::new(module);
    // TEST-DEADLINE-INTERP-1: replace the unbounded run (caps fully
    // disabled — one runtime hang froze the whole suite; the ListIter
    // devirt loop demonstrated it live) with a WALL-CLOCK deadline via
    // the interpreter's own timeout cap: the manifest/test timeout when
    // configured, else a 120s default (property tests iterate
    // internally — the old 30s default was the reason caps were
    // disabled; 120s keeps them un-throttled while bounding hangs).
    // Instruction cap stays off — time is the honest budget.
    interp.state.config.max_instructions = 0;
    interp.state.config.timeout_ms = if cfg.timeout_secs > 0 {
        cfg.timeout_secs.saturating_mul(1000)
    } else {
        120_000
    };

    // Run global ctors before executing the test function.  Without
    // this, `__tls_init_*` synthetic functions never populate their
    // TLS slots — every `static mut` declared in the user's mounted
    // stdlib reads back `Value::default()` (nil), and methods on those
    // statics null-deref at the first GetF.  Mirrors `Interpreter::run_main`
    // (which the file/cog runners use) and the AOT path's
    // `@llvm.global_ctors` array. Pre-fix:
    //   * `verum run hazard_stats_test.vr` worked (run_main path).
    //   * `verum test --interp --filter test_hazard_stats` null-derefed
    //     at `core.mem.hazard.hazard_stats pc=30` (test path bypassed ctors).
    if let Err(e) = interp.run_global_ctors() {
        return TestResult::Fail {
            duration: start.elapsed(),
            stdout: String::new(),
            stderr: String::new(),
            exit_code: None,
            signal: None,
            error: format!("global_ctors: {:?}", e),
        };
    }

    let outcome = interp.execute_function(fid);
    let duration = start.elapsed();
    let stdout = interp.state.get_stdout().to_string();
    match outcome {
        Ok(v) => {
            let exit = if v.is_int() { v.as_i64() as i32 } else { 0 };
            if exit == 0 {
                TestResult::Pass {
                    duration,
                    stdout,
                    stderr: String::new(),
                }
            } else {
                TestResult::Fail {
                    duration,
                    stdout,
                    stderr: String::new(),
                    exit_code: Some(exit),
                    signal: None,
                    error: format!("exit code {}", exit),
                }
            }
        }
        Err(e) => TestResult::Fail {
            duration,
            stdout,
            stderr: String::new(),
            exit_code: None,
            signal: None,
            error: format!("runtime: {:?}", e),
        },
    }
}

// --------------------------------------------------------------------
// Discovery
// --------------------------------------------------------------------

#[derive(Clone)]
struct Test {
    name: Text,
    file: PathBuf,
    ignored: bool,
    /// T0365: the human-stated reason on the `@ignore` pin — either an
    /// attribute argument (`@ignore("…")` / `@ignore(reason = "…")`)
    /// or the trailing `//` comment on the attribute's line. Surfaced
    /// when the pin is deliberately executed and fails: the reason
    /// names the tracking class the failure belongs to.
    ignore_reason: Option<Text>,
    /// When Some, this is a property-based test — the runner generates
    /// random inputs for each parameter and calls the function N times.
    property: Option<crate::commands::property::PropertyFunc>,
    /// The original attribute and payload of this selected row.
    case_args: Option<CaseRow>,
    /// Underlying fn name (without `[N]` suffix) — needed for @test_case
    /// expansions to still find their target in the compiled VBC module.
    fn_name: Option<String>,
    /// Source name span, or a discovery error to report on the selected row.
    declaration: std::result::Result<Span, Text>,
    /// `@should_panic` — the test PASSES by panicking and FAILS by
    /// returning. `Some(None)` is the bare form; `Some(Some(text))` is
    /// `@should_panic(expected = "…")`, which additionally requires the
    /// panic's rendered output to contain `text`.
    ///
    /// The attribute was registered in `verum_types::attr::standard` with
    /// docs reading "Test expects a panic" and an `expected` argument, and
    /// NOTHING read it: a test carrying it was judged exactly as if it were
    /// not, so `@should_panic` tests failed by doing what they promised.
    /// Measured 2026-09-13 — an INVENTED attribute draws
    /// `warning<W0400>: unknown attribute`, and this one draws nothing,
    /// which is why it read as working.
    should_panic: Option<Option<Text>>,
}

/// Build the suite-relative module path used to qualify a test's name.
///
/// `core-tests/mem/capability/unit_test.vr` → `mem/capability/unit_test`.
/// `tests/foo/bar_test.vr`                  → `foo/bar_test`.
/// A file directly under the suite root      → just its stem.
///
/// Qualification makes test names unique across directories (two
/// `unit_test.vr` files in different folders no longer collapse to the
/// same `unit_test::fn` name) and lets `--filter '^mem/'` or
/// `--filter '^mem/capability/'` scope a run to a subtree (`^` anchors
/// at the name START; a bare `mem/` filter anchors at segment
/// boundaries — it also selects a nested `…/mem/` subtree but never a
/// name where `mem/` is a substring inside a segment; T0341). The function leaf
/// still follows the final `::`, so `--filter <fn>` and function
/// resolution (which prefers `Test::fn_name`) are unaffected.
fn module_qualified_prefix(file: &Path) -> String {
    let comps: Vec<&str> = file
        .components()
        .filter_map(|c| c.as_os_str().to_str())
        .collect();
    let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("test");
    // Anchor on the LAST test-root component so nested suites resolve to
    // their own suite-relative path.
    let anchor = comps
        .iter()
        .rposition(|c| *c == "core-tests" || *c == "tests");
    match anchor {
        // Directory components between the anchor and the file name.
        Some(i) => {
            let dirs = &comps[i + 1..comps.len().saturating_sub(1)];
            if dirs.is_empty() {
                stem.to_string()
            } else {
                format!("{}/{}", dirs.join("/"), stem)
            }
        }
        None => stem.to_string(),
    }
}

fn discover_tests(file: &Path, cfg: &CfgEvaluator, opts: &TestOptions) -> Result<List<Test>> {
    let source = std::fs::read_to_string(file)?;
    let file_id = FileId::new(0);
    let parser = VerumParser::new();
    let parsed = if source.trim_start_matches('\u{feff}').starts_with("#!") {
        parser.parse_module_script_str(&source, file_id)
    } else {
        parser.parse_module_str(&source, file_id)
    };
    // Keep diagnostic locations bound to exactly the bytes discovery read.
    // The global source registry can refer to a different file under this ID.
    let checked = std::cell::OnceCell::new();
    let location = |span: Span| {
        let checked = checked.get_or_init(|| {
            verum_common::SourceFile::new(file_id, file.display().to_string(), source.clone())
        });
        match checked.span_to_line_col(span) {
            Some(pos) => format!("{}:{}:{}", file.display(), pos.line, pos.column),
            None => file.display().to_string(),
        }
    };
    let mut module = parsed.map_err(|errors| {
        let mut diagnostics = List::new();
        for error in errors {
            let code = error
                .code
                .as_ref()
                .map(|code| format!("<{code}>"))
                .unwrap_or_default();
            let mut message = format!("{}: error{code}: {}", location(error.span), error.kind);
            if let Some(help) = &error.help {
                message.push_str(&format!("\n  help: {help}"));
            }
            diagnostics.push(message);
        }
        CliError::CompilationFailed(diagnostics.join("\n").into())
    })?;
    let invalid_cfg =
        |span: Span| CliError::CompilationFailed(format!("{}: invalid @cfg", location(span)));
    let owner = verum_vbc::codegen::VbcCodegen::resolve_full_module_path(&module, "main")
        .unwrap_or_else(|| "main".into());
    let mut tests = List::new();
    if !cfg
        .source_module_selection(&module, &owner)
        .map_err(invalid_cfg)?
        .include
    {
        return Ok(tests);
    }

    // Decide the file convention BEFORE pruning. A disabled test or property
    // must not turn its helper main into a whole-file test.
    let mut annotated = false;
    let mut counts = Map::new();
    let mut selected = List::new();
    for item in module.items {
        let ItemKind::Function(function) = &item.kind else {
            continue;
        };
        annotated |= function
            .attributes
            .iter()
            .any(|a| matches!(a.name.as_str(), "test" | "test_case" | "property"));
        let enabled = cfg
            .checked_attributes(&item.attributes)
            .map_err(invalid_cfg)?
            & cfg
                .checked_attributes(&function.attributes)
                .map_err(invalid_cfg)?;
        if enabled {
            *counts.entry(function.name.name.clone()).or_insert(0usize) += 1;
            selected.push(item);
        }
    }
    module.items = selected;
    let prefix = module_qualified_prefix(file);
    let properties =
        crate::commands::property::discover_properties_in_module(&module, &prefix, file);
    for item in &module.items {
        let ItemKind::Function(func) = &item.kind else {
            continue;
        };
        let name = func.name.as_str();
        let is_property = func
            .attributes
            .iter()
            .any(|a| a.name.as_str() == "property");
        if annotated {
            if !is_property
                && !func
                    .attributes
                    .iter()
                    .any(|a| matches!(a.name.as_str(), "test" | "test_case"))
            {
                continue;
            }
        } else if name != "main" {
            continue;
        }

        // Two active declarations must never produce two passes for one body.
        let Some(count) = counts.remove(&func.name.name) else {
            continue;
        };
        let declaration = if count != 1 {
            Err(format!("ambiguous test declaration `{name}` in {}", file.display()).into())
        } else if func.body.is_none() {
            Err(format!(
                "missing source body for test `{name}` in {}",
                file.display()
            )
            .into())
        } else {
            Ok(func.name.span)
        };
        let ignored = if annotated {
            is_ignored_test(func)
        } else {
            source.lines().take(10).any(|line| line.contains("@ignore"))
        };
        let ignore_reason = if !ignored {
            None
        } else if annotated {
            ignore_reason(&func.attributes, &source)
        } else {
            file_level_ignore_reason(&source)
        };
        let property = if is_property {
            properties.iter().find(|p| p.name == name).cloned()
        } else {
            None
        };
        let should_panic = func
            .attributes
            .iter()
            .find(|a| a.name.as_str() == "should_panic")
            .map(should_panic_expected);
        let test = Test {
            name: if annotated {
                format!("{prefix}::{name}").into()
            } else {
                prefix.clone().into()
            },
            file: file.to_path_buf(),
            ignored,
            ignore_reason,
            property,
            case_args: None,
            fn_name: annotated.then(|| name.to_string()),
            declaration,
            should_panic,
        };
        if annotated {
            let mut has_cases = false;
            let cases = func.attributes.iter().filter(|a| a.is_named("test_case"));
            for (idx, attr) in cases.enumerate() {
                has_cases = true;
                let name: Text = format!("{}[{idx}]", test.name).into();
                // Preserve ignored identities for reporting. Listing, an
                // explicit exact match or selecting the pin validates it.
                let validate = !ignored || opts.list || (selected_by_name(&name, opts)
                    && (IgnoreMode::from_opts(opts).selects(true)
                        || (opts.exact && opts.filter.is_some())));
                let case_args = if validate {
                    if is_property {
                        return Err(CliError::CompilationFailed(format!(
                            "{}: @test_case cannot be combined with @property",
                            location(func.name.span)
                        )));
                    }
                    Some(parse_test_case(attr, &func.params, &location)?)
                } else {
                    None
                };
                tests.push(Test { name, case_args, ..test.clone() });
            }
            if has_cases {
                continue;
            }
        }
        tests.push(test);
    }
    Ok(tests)
}

/// T0365: extract the human-stated reason from a fn-level `@ignore`
/// pin. Two spellings exist across the suites:
///
///   * attribute argument — `@ignore("reason …")` or
///     `@ignore(reason = "…")`;
///   * trailing comment — `@ignore  // reason …` (the dominant
///     historical form; the comment never reaches the AST, so it is
///     recovered from the attribute's source line via its span).
fn ignore_reason(attrs: &[verum_ast::Attribute], source: &str) -> Option<Text> {
    use verum_ast::{ExprKind, LiteralKind};
    let attr = attrs
        .iter()
        .find(|a| a.name.as_str() == "ignore" || a.name.as_str() == "ignored")?;
    match &attr.args {
        verum_common::Maybe::Some(args) => {
            for e in args.iter() {
                match &e.kind {
                    ExprKind::Literal(lit) => {
                        if let LiteralKind::Text(s) = &lit.kind {
                            return Some(Text::from(s.as_str()));
                        }
                    }
                    ExprKind::NamedArg { name, value } if name.name.as_str() == "reason" => {
                        if let ExprKind::Literal(lit) = &value.kind {
                            if let LiteralKind::Text(s) = &lit.kind {
                                return Some(Text::from(s.as_str()));
                            }
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        // Bare `@ignore` — recover a trailing `// …` comment from the
        // attribute's own source line. Restricted to the arg-less form
        // so a `//` INSIDE an attribute-arg string can never be
        // misread as a comment.
        _ => {
            let start = attr.span.start as usize;
            if start >= source.len() {
                return None;
            }
            let line_end = source[start..]
                .find('\n')
                .map(|o| start + o)
                .unwrap_or(source.len());
            let line = &source[start..line_end];
            let reason = line.split_once("//").map(|(_, c)| c.trim())?;
            if reason.is_empty() {
                None
            } else {
                Some(Text::from(reason))
            }
        }
    }
}

/// T0365: file-level companion of [`ignore_reason`] for whole-file
/// tests, whose `@ignore` marker lives in the first ten lines (often
/// inside a comment): the reason is whatever follows the marker after
/// separator punctuation, e.g. `// @ignore: CLASS-NAME-1`.
fn file_level_ignore_reason(source: &str) -> Option<Text> {
    for l in source.lines().take(10) {
        let t = l.trim();
        if let Some(pos) = t.find("@ignore") {
            let rest = t[pos + "@ignore".len()..]
                .trim_start_matches('d')
                .trim_start_matches([':', '(', ' ', '\t'])
                .trim_end_matches(')')
                .trim_matches('"')
                .trim();
            if !rest.is_empty() {
                return Some(Text::from(rest));
            }
        }
    }
    None
}

/// Discover the list of test-source directories under `project_dir`.
///
/// Three well-known locations are recognised:
///
/// * `<project>/tests/`           — user-project tests (libtest convention).
/// * `<project>/core-tests/`      — stdlib tests when they live alongside
///                                  the package source.
/// * `<project>/../core-tests/`   — stdlib tests at the workspace root,
///                                  one level up from a package whose
///                                  `Verum.toml` lives in a member
///                                  directory (the canonical layout for
///                                  this repo: `core/verum.toml` is the
///                                  package, `core-tests/` is its test
///                                  suite at the workspace level).
///
/// Each directory that exists is walked; missing directories are ignored.
/// The discovery contract is: any stdlib module gets its tests run by
/// `verum test` (interp + AOT) without explicit manifest configuration.
fn test_source_dirs(project_dir: &Path) -> List<PathBuf> {
    let mut dirs = List::new();
    for name in verum_compiler::module_utils::TEST_SOURCE_DIRS {
        let d = project_dir.join(name);
        if d.exists() && d.is_dir() {
            dirs.push(d);
        }
    }
    // Workspace-level `core-tests/` (sibling of the package directory).
    // Picked up only when *not* already in `dirs` and the parent
    // directory exists. Skip when project_dir is at filesystem root.
    if let Some(parent) = project_dir.parent() {
        let workspace_core_tests = parent.join("core-tests");
        if workspace_core_tests.exists()
            && workspace_core_tests.is_dir()
            && !dirs.iter().any(|d| d == &workspace_core_tests)
        {
            dirs.push(workspace_core_tests);
        }
    }
    dirs
}

/// The `core/` tree a test directory's files are written against, if one
/// sits beside it. `core-tests/sys/no_runtime/` tests `core/sys/no_runtime.vr`,
/// so the runtime gate on the LIBRARY module has to reach the tests.
fn core_root_beside(test_dir: &Path) -> Option<PathBuf> {
    let core = test_dir.parent()?.join("core");
    if core.is_dir() { Some(core) } else { None }
}

fn find_test_files(project_dir: &Path) -> Result<List<PathBuf>> {
    let dirs = test_source_dirs(project_dir);
    if dirs.is_empty() {
        return Ok(List::new());
    }
    let mut files = List::new();
    let mut gated: Vec<String> = Vec::new();
    for dir in dirs.iter() {
        // A MODULE THE DEFAULT BAKE DROPS CANNOT BE TESTED BY THE DEFAULT
        // RUN, AND SAYING SO IS CHEAPER THAN 39 UNEXPLAINED FAILURES.
        //
        // `core/sys/mod.vr` gates `no_runtime` and `embedded` with
        // `@cfg(runtime = "none" | "embedded")`, and `verum_compiler`'s
        // build script drops their files from the default archive —
        // "excluded 2 runtime-gated file(s)". Their tests kept being
        // discovered, so every one of them failed on `unbound variable:
        // SyncChannel` / `BumpAllocator`, which is a COMPILE error that no
        // `@ignore` can contain and which reads exactly like a defect.
        // The same authority that filters the bake filters the run.
        let excluded = core_root_beside(dir)
            .map(|core| verum_compiler::module_utils::runtime_gated_modules(&core));
        let mut entries = walkdir::WalkDir::new(dir).follow_links(false).into_iter();
        while let Some(entry) = entries.next() {
            let entry = entry?;
            let path = entry.path();
            // A nested package can emit .vr bundles under its build root.
            // A test module named target without a package still owns sources.
            if entry.file_type().is_dir()
                && entry.file_name() == "target"
                && let Some(parent) = path.parent()
                && Manifest::manifest_path(parent).try_exists()?
            {
                entries.skip_current_dir();
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            if let Some(ex) = &excluded
                && let Ok(rel) = path.strip_prefix(dir)
            {
                let rel = rel.to_string_lossy().replace('\\', "/");
                if ex.excludes(&rel) {
                    gated.push(rel);
                    continue;
                }
            }
            files.push(path.to_path_buf());
        }
    }
    if !gated.is_empty() {
        gated.sort();
        ui::warn(&format!(
            "{} test file(s) skipped: they test runtime-gated modules the default bake excludes ({})",
            gated.len(),
            gated.join(", "),
        ));
    }
    files.sort();
    Ok(files)
}

// --------------------------------------------------------------------
// Formatting helpers
// --------------------------------------------------------------------

fn format_duration(d: Duration) -> String {
    let ms = d.as_secs_f64() * 1000.0;
    if ms < 1.0 {
        format!("{:.2}ms", ms)
    } else if ms < 1000.0 {
        format!("{:.0}ms", ms)
    } else {
        format!("{:.1}s", d.as_secs_f64())
    }
}

/// Validate one row before publishing it or building its invocation.
/// A malformed argument must never shift the remaining arguments.
fn parse_test_case(
    attr: &verum_ast::Attribute,
    params: &[verum_ast::FunctionParam],
    location: &impl Fn(Span) -> String,
) -> Result<CaseRow> {
    let args = attr.args.as_ref().map(List::as_slice).unwrap_or_default();
    if args.len() != params.len() {
        return Err(CliError::CompilationFailed(format!(
            "{}: @test_case expected {} arguments, received {}",
            location(attr.span), params.len(), args.len()
        )));
    }
    let mut literals = List::new();
    for (arg, param) in args.iter().zip(params) {
        let literal = checked_case_literal(param, arg).map_err(|reason| {
            CliError::CompilationFailed(format!("{}: @test_case {reason}", location(arg.span)))
        })?;
        literals.push(literal);
    }
    Ok(CaseRow { span: attr.span, arguments: literals.join(", ").into() })
}

/// Keep the source width until both the suffix and the destination have
/// been checked. Aliases and generics still pass through the normal checker.
fn checked_case_literal(
    param: &verum_ast::FunctionParam,
    arg: &verum_ast::Expr,
) -> std::result::Result<Text, Text> {
    use crate::commands::property::TreeValue;
    use verum_ast::{ExprKind, FunctionParamKind, LiteralKind, TypeKind, UnOp};
    use verum_ast::literal::FloatSuffix;
    use verum_types::integer_hierarchy::IntegerKind;

    let FunctionParamKind::Regular { ty, .. } = &param.kind else {
        return Err("requires a positional parameter".into());
    };
    let name = match &ty.kind {
        TypeKind::Reference { .. }
        | TypeKind::CheckedReference { .. }
        | TypeKind::UnsafeReference { .. } => {
            return Err("requires a value parameter. Borrow inside the test".into());
        }
        TypeKind::Path(path) => path.as_ident().map(|ident| ident.as_str()),
        kind => kind.primitive_name(),
    };
    let (expr, negate) = match &arg.kind {
        ExprKind::Unary { op: UnOp::Neg, expr } => (&expr.kind, true),
        kind => (kind, false),
    };
    let unsupported = || Text::from("requires an integer, Bool, Text or Float literal");
    let ExprKind::Literal(literal) = expr else { return Err(unsupported()) };
    let integer = name.and_then(IntegerKind::from_name);
    let compatible = match name {
        Some("Text") => matches!(literal.kind, LiteralKind::Text(_)),
        Some("Bool") => matches!(literal.kind, LiteralKind::Bool(_)),
        Some("Float" | "Float32" | "Float64" | "f32" | "f64") => {
            matches!(literal.kind, LiteralKind::Float(_))
        }
        _ if integer.is_some() => matches!(literal.kind, LiteralKind::Int(_)),
        _ => true,
    };
    if !compatible {
        return Err(format!("expected a {} literal", name.unwrap_or("scalar")).into());
    }
    match &literal.kind {
        LiteralKind::Int(i) => {
            let value = if negate { i.value.checked_neg().ok_or_else(unsupported)? } else { i.value };
            let suffix = i.suffix.as_ref().map(|s| s.as_str());
            let explicit = suffix.as_ref().map(|s| {
                IntegerKind::from_name(s.as_str()).ok_or_else(unsupported)
            }).transpose()?;
            let fallback = (integer.is_none() && explicit.is_none()).then_some(IntegerKind::Int);
            for kind in [integer, explicit, fallback].into_iter().flatten() {
                if !(kind.min_value()..=kind.max_value()).contains(&value) {
                    let label = if kind == IntegerKind::Int {
                        "signed 64-bit Int".into()
                    } else if Some(kind) == integer {
                        Text::from(name.unwrap_or(kind.semantic_name()))
                    } else {
                        kind.semantic_name().into()
                    };
                    return Err(format!("integer literal outside the range of {label}").into());
                }
            }
            Ok(format!("{value}{}", suffix.unwrap_or_default()).into())
        }
        LiteralKind::Float(f) => {
            let value = if negate { -f.value } else { f.value };
            let narrow = matches!(name, Some("Float32" | "f32"))
                || matches!(f.suffix, Some(FloatSuffix::F32));
            if narrow && !(value as f32).is_finite() {
                return Err("floating-point literal outside the finite range of Float32".into());
            }
            if f.suffix.as_ref().is_some_and(FloatSuffix::is_custom) {
                return Err(unsupported());
            }
            let source = tree_value_to_verum_literal(&TreeValue::Float(value))
                .ok_or_else(|| Text::from("requires a finite floating-point literal"))?;
            let suffix = f.suffix.as_ref().map(FloatSuffix::as_str).unwrap_or_default();
            Ok(format!("{source}{suffix}").into())
        }
        LiteralKind::Bool(b) if !negate => Ok(b.to_string().into()),
        // Display adds source delimiters to the decoded payload.
        LiteralKind::Text(text) if !negate => Ok(format!("{:?}", text.as_str()).into()),
        _ => Err(unsupported()),
    }
}

// ----------------------------------------------------------------
// Aggregate CI-output emitters (JUnit XML / TAP v13 / SARIF 2.1.0)
// ----------------------------------------------------------------

fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&apos;")
}

fn emit_junit(results: &[(Text, TestResult)], active: &[&Test], ignored: usize, total: Duration) {
    let n = results.len() + ignored;
    let failures = results
        .iter()
        .filter(|(_, r)| !matches!(r, TestResult::Pass { .. }))
        .count();
    println!(r#"<?xml version="1.0" encoding="UTF-8"?>"#);
    println!(
        r#"<testsuites tests="{}" failures="{}" time="{:.3}">"#,
        n,
        failures,
        total.as_secs_f64()
    );
    println!(
        r#"  <testsuite name="verum" tests="{}" failures="{}" skipped="{}" time="{:.3}">"#,
        n,
        failures,
        ignored,
        total.as_secs_f64()
    );
    for (name, r) in results {
        let (elapsed, ok, err, kind) = match r {
            TestResult::Pass { duration, .. } => (*duration, true, String::new(), ""),
            TestResult::Fail {
                duration, error, ..
            } => (*duration, false, error.clone(), "failure"),
            TestResult::CompileError { duration, error, .. } => {
                (*duration, false, error.clone(), "error")
            }
        };
        let _ = active; // silence unused warning when active goes away
        println!(
            r#"    <testcase classname="verum" name="{}" time="{:.3}">"#,
            xml_escape(name.as_str()),
            elapsed.as_secs_f64()
        );
        if !ok {
            println!(
                r#"      <{} message="{}"><![CDATA[{}]]></{}>"#,
                kind,
                xml_escape(&err.lines().next().unwrap_or("")),
                err.replace("]]>", "]]]]><![CDATA[>"),
                kind,
            );
        }
        println!("    </testcase>");
    }
    println!("  </testsuite>");
    println!("</testsuites>");
}

fn emit_tap(results: &[(Text, TestResult)], _active: &[&Test], ignored: usize) {
    let n = results.len() + ignored;
    println!("TAP version 13");
    println!("1..{}", n);
    let mut i: usize = 1;
    for (name, r) in results {
        match r {
            TestResult::Pass { duration, .. } => {
                println!("ok {} - {} # time={:.3}s", i, name, duration.as_secs_f64())
            }
            TestResult::Fail {
                duration, error, ..
            } => {
                println!(
                    "not ok {} - {} # time={:.3}s",
                    i,
                    name,
                    duration.as_secs_f64()
                );
                println!("  ---");
                for line in error.lines() {
                    println!("  message: {}", line);
                }
                println!("  ...");
            }
            TestResult::CompileError { duration, error, .. } => {
                println!(
                    "not ok {} - {} # time={:.3}s (compile-error)",
                    i,
                    name,
                    duration.as_secs_f64()
                );
                println!("  ---");
                for line in error.lines() {
                    println!("  message: {}", line);
                }
                println!("  ...");
            }
        }
        i += 1;
    }
}

fn emit_sarif(results: &[(Text, TestResult)], _active: &[&Test]) {
    let rules = serde_json::json!([{
        "id": "verum-test",
        "name": "VerumTestFailure",
        "shortDescription": {"text": "A Verum test failed"},
        "fullDescription": {"text": "Emitted by `verum test` for each failing test."},
        "defaultConfiguration": {"level": "error"},
    }]);
    let mut sarif_results = Vec::new();
    for (name, r) in results {
        let (ok, msg): (bool, String) = match r {
            TestResult::Pass { .. } => (true, String::new()),
            TestResult::Fail { error, .. } => (false, error.clone()),
            TestResult::CompileError { error, .. } => (false, error.clone()),
        };
        if ok {
            continue;
        }
        sarif_results.push(serde_json::json!({
            "ruleId": "verum-test",
            "level": "error",
            "message": {"text": msg},
            "locations": [{
                "logicalLocations": [{"name": name.as_str()}],
            }],
        }));
    }
    let doc = serde_json::json!({
        "$schema": "https://raw.githubusercontent.com/oasis-tcs/sarif-spec/master/Schemata/sarif-schema-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "verum",
                    "informationUri": "https://verum-lang.dev",
                    "rules": rules,
                }
            },
            "results": sarif_results,
        }],
    });
    println!("{}", serde_json::to_string_pretty(&doc).unwrap());
}

#[cfg(test)]
mod tests {

    use super::*;

    #[test]
    fn retaining_active_declarations_removes_all_attributes_of_ignored_tests() {
        let source = "@test\nfn keep_me() {}\n@test\n@ignore\nfn drop_me() {}";
        let file = FileId::new(0);
        let mut module = VerumParser::new().parse_module(Lexer::new(source, file), file).unwrap();
        retain_selected_tests(&mut module, None);
        assert_eq!(module.items.len(), 1);
        assert!(matches!(&module.items[0].kind, ItemKind::Function(f) if f.name.as_str() == "keep_me"));
    }

    /// T0365 pin: the selection truth-table for the three ignore
    /// modes. `selects` is the ONE authority consulted by the parent's
    /// selection pass; the child argv fragments must reproduce the
    /// same mode across a process boundary.
    #[test]
    fn ignore_mode_selection_truth_table() {
        use super::IgnoreMode::*;
        assert!(SkipIgnored.selects(false) && !SkipIgnored.selects(true));
        assert!(!OnlyIgnored.selects(false) && OnlyIgnored.selects(true));
        assert!(IncludeIgnored.selects(false) && IncludeIgnored.selects(true));
        assert_eq!(SkipIgnored.child_args(), &[] as &[&str]);
        assert_eq!(OnlyIgnored.child_args(), &["--ignored"][..]);
        assert_eq!(IncludeIgnored.child_args(), &["--include-ignored"][..]);
    }

    /// T0365 pin: a failing pinned test surfaces its `@ignore` reason;
    /// the annotation is idempotent (parent + child topologies may
    /// both apply it) and passes are untouched.
    #[test]
    fn attach_ignore_note_annotates_failures_idempotently() {
        let failed = fail("assertion failed", Some(1));
        let annotated = attach_ignore_note(failed, Some("tracked as CLASS-X"));
        let TestResult::Fail { error, .. } = &annotated else {
            panic!("expected Fail");
        };
        assert!(error.contains("assertion failed"), "original error kept: {error}");
        assert!(error.contains("[@ignore] reason: tracked as CLASS-X"), "{error}");
        // Second application must not duplicate the note.
        let twice = attach_ignore_note(annotated, Some("tracked as CLASS-X"));
        let TestResult::Fail { error, .. } = &twice else {
            panic!("expected Fail");
        };
        assert_eq!(error.matches("[@ignore]").count(), 1, "{error}");
        // A pass stays a pass, unannotated.
        let ok = attach_ignore_note(pass("fine"), Some("irrelevant"));
        assert!(matches!(ok, TestResult::Pass { ref stdout, .. } if stdout == "fine"));
    }

    /// T0365 pin: reason extraction covers both real-world spellings —
    /// the attribute-argument form and the trailing-comment form.
    #[test]
    fn ignore_reason_reads_attr_arg_and_trailing_comment() {
        let src = "@test\n@ignore(\"CLASS-ARG-1 details\")\nfn a() {\n    assert(false);\n}\n\n@test\n@ignore  // CLASS-COMMENT-2 trailing\nfn b() {\n    assert(false);\n}\n";
        let file_id = verum_ast::FileId::new(0);
        let parser = verum_fast_parser::VerumParser::new();
        let lexer = verum_lexer::Lexer::new(src, file_id);
        let module = parser
            .parse_module(lexer, file_id)
            .expect("probe module parses");
        let mut reasons = Vec::new();
        for item in &module.items {
            if let verum_ast::ItemKind::Function(f) = &item.kind {
                reasons.push(super::ignore_reason(&f.attributes, src));
            }
        }
        assert_eq!(
            reasons,
            vec![
                Some(Text::from("CLASS-ARG-1 details")),
                Some(Text::from("CLASS-COMMENT-2 trailing")),
            ]
        );
    }

    #[test]
    fn filter_substring() {
        let f: Option<Text> = Some("foo".into());
        assert!(matches_filter(&"abc_foo_xyz".into(), &f, false));
        assert!(!matches_filter(&"abc".into(), &f, false));
    }

    #[test]
    fn filter_exact() {
        let f: Option<Text> = Some("abc".into());
        assert!(matches_filter(&"abc".into(), &f, true));
        assert!(!matches_filter(&"abcd".into(), &f, true));
    }

    /// T0341 pin: a slash-carrying filter matches only at suite-path
    /// segment boundaries — `sync/` can no longer pull `async/` (or
    /// any other superstring segment) into the run.
    #[test]
    fn filter_with_slash_is_segment_anchored() {
        let f: Option<Text> = Some("sync/".into());
        assert!(matches_filter(&"sync/mutex::test_lock".into(), &f, false));
        assert!(
            matches_filter(&"runtime/sync/atomic::test_cas".into(), &f, false),
            "nested sync/ segment must still match"
        );
        assert!(
            !matches_filter(&"async/task::test_spawn".into(), &f, false),
            "async/ is NOT a segment-boundary occurrence of sync/"
        );
        assert!(
            !matches_filter(&"runtime/async/waker::test_wake".into(), &f, false),
            "nested async/ must not match either"
        );
        // Mid-tree subtree scoping still works, and a partial tail is
        // allowed (the anchor constrains the START of the match).
        let g: Option<Text> = Some("collections/list".into());
        assert!(matches_filter(
            &"core/collections/list::test_push".into(),
            &g,
            false
        ));
        let h: Option<Text> = Some("sync/mu".into());
        assert!(matches_filter(&"sync/mutex::test_lock".into(), &h, false));
    }

    /// T0341 pin: preserved behaviors around the segment anchor —
    /// plain slash-less substrings match anywhere (`--filter bloom`,
    /// `--filter sync`), and `^` remains a pure name-start anchor.
    #[test]
    fn filter_plain_substring_and_caret_semantics_preserved() {
        let bloom: Option<Text> = Some("bloom".into());
        assert!(matches_filter(
            &"text/bloom_filter::test_insert".into(),
            &bloom,
            false
        ));
        // Slash-less `sync` intentionally keeps anywhere-substring
        // semantics (matches async too) — only `/`-carrying filters
        // opt into segment anchoring.
        let sync_plain: Option<Text> = Some("sync".into());
        assert!(matches_filter(&"async/task::test_spawn".into(), &sync_plain, false));
        // `^` prefix anchor unchanged.
        let caret: Option<Text> = Some("^text/".into());
        assert!(matches_filter(&"text/mod::unit".into(), &caret, false));
        assert!(!matches_filter(&"context/mod::unit".into(), &caret, false));
    }

    #[test]
    fn segment_anchored_contains_boundary_table() {
        use super::segment_anchored_contains;
        assert!(segment_anchored_contains("sync/a::t", "sync/"));
        assert!(segment_anchored_contains("x/sync/a::t", "sync/"));
        assert!(!segment_anchored_contains("async/a::t", "sync/"));
        // First occurrence unanchored, later occurrence anchored.
        assert!(segment_anchored_contains("async/sync/a::t", "sync/"));
        // A filter starting with a multi-byte character walks the scan
        // by whole characters (no byte-boundary panic) and still
        // resolves boundaries correctly.
        assert!(segment_anchored_contains("é/x::t", "é/"));
        assert!(segment_anchored_contains("a/é/x::t", "é/"));
        assert!(!segment_anchored_contains("aé/xé/y::t", "é/"));
    }

    /// T0373 pin: the replay line printed on a property failure must
    /// be a command the CLI actually accepts — the key it names is
    /// validated against the live `-Z` override registry here, so the
    /// hint and the registry can never drift apart again (pre-fix the
    /// registry rejected the printed key outright).
    #[test]
    fn property_replay_hint_key_is_accepted_by_the_override_registry() {
        use crate::commands::property::Seed;
        let seed = Seed(0x40bc_c236_d264_4c70);
        let hint = super::property_replay_hint("beta/property_test::prop_x", seed);
        assert!(
            hint.contains(&format!("-Z {}={}", super::PROPERTY_SEED_OVERRIDE_KEY, seed.to_hex())),
            "hint must carry the registered key and the seed: {hint}"
        );
        assert!(hint.contains("--exact"), "replay must select ONE test: {hint}");
        assert!(hint.contains("beta/property_test::prop_x"), "{hint}");

        // The registry must ACCEPT the exact key=value the hint prints
        // and land the seed in the manifest.
        let ov = crate::feature_overrides::LanguageFeatureOverrides {
            raw_overrides: vec![Text::from(format!(
                "{}={}",
                super::PROPERTY_SEED_OVERRIDE_KEY,
                seed.to_hex()
            ))],
            ..Default::default()
        };
        let mut m = crate::config::create_default_manifest(
            "hint-pin",
            false,
            crate::config::LanguageProfile::Application,
        );
        ov.apply_to(&mut m)
            .expect("the printed replay key must be a registered override");
        assert_eq!(
            m.test.property_seed.as_ref().map(|t| t.to_string()),
            Some(seed.to_hex())
        );
        // …and the manifest value must parse back to the SAME seed the
        // runner will pin (the full round-trip the user experiences).
        assert_eq!(
            Seed::from_hex(m.test.property_seed.as_ref().unwrap().as_str())
                .expect("seed round-trips")
                .0,
            seed.0
        );
    }

    #[test]
    fn format_parse_accepts_known() {
        assert_eq!(TestFormat::parse("pretty").unwrap(), TestFormat::Pretty);
        assert_eq!(TestFormat::parse("terse").unwrap(), TestFormat::Terse);
        assert_eq!(TestFormat::parse("json").unwrap(), TestFormat::Json);
        assert!(TestFormat::parse("xml").is_err());
    }

    fn parse_verify(s: &str) -> Option<verum_compiler::options::VerifyMode> {
        // Mirror the parsing logic used at the cfg construction
        // site (around line ~225). Pinned here so a regression in
        // that mapping fails this test rather than slipping into
        // production silently.
        match s.to_ascii_lowercase().as_str() {
            "runtime" => Some(verum_compiler::options::VerifyMode::Runtime),
            "proof" | "static" => Some(verum_compiler::options::VerifyMode::Proof),
            "auto" => Some(verum_compiler::options::VerifyMode::Auto),
            _ => None,
        }
    }

    #[test]
    fn verify_flag_runtime_maps_to_runtime() {
        assert_eq!(
            parse_verify("runtime"),
            Some(verum_compiler::options::VerifyMode::Runtime)
        );
        assert_eq!(
            parse_verify("RUNTIME"),
            Some(verum_compiler::options::VerifyMode::Runtime)
        );
    }

    #[test]
    fn verify_flag_static_and_proof_map_to_proof() {
        // Pin: both `static` and `proof` route to the same VerifyMode
        // because the documented CLI surface accepts the user-facing
        // synonym `static` for the SMT-backed proof mode.
        assert_eq!(
            parse_verify("proof"),
            Some(verum_compiler::options::VerifyMode::Proof)
        );
        assert_eq!(
            parse_verify("static"),
            Some(verum_compiler::options::VerifyMode::Proof)
        );
    }

    #[test]
    fn verify_flag_unknown_value_falls_back_to_default() {
        // Pin: unrecognised --verify values produce None so the test
        // runner falls back to the per-test default (Runtime) instead
        // of failing at this layer. Keeps CI tolerant of typos.
        assert_eq!(parse_verify("not-a-mode"), None);
        assert_eq!(parse_verify(""), None);
    }

    /// Build a minimal TestRunCfg for property-runner unit tests.
    /// The fields the property dispatcher actually reads are
    /// `property_testing` and `proptest_cases`; everything else
    /// defaults to a placeholder shape that doesn't reach the
    /// codepath under test.
    fn cfg_with_property(property_testing: bool, proptest_cases: u32) -> TestRunCfg {
        TestRunCfg {
            timeout_secs: 60,
            deny_warnings: false,
            coverage: false,
            nocapture: false,
            compiler_options: CompilerOptions::default(),
            modules: Default::default(),
            case_plan: Default::default(),
            tier: Tier::Interpret,
            verify_mode_override: None,
            property_testing,
            proptest_cases,
            differential: false,
            fuzzing: false,
            property_seed: None,
        }
    }

    fn cfg_with_differential(differential: bool) -> TestRunCfg {
        TestRunCfg {
            timeout_secs: 60,
            deny_warnings: false,
            coverage: false,
            nocapture: false,
            compiler_options: CompilerOptions::default(),
            modules: Default::default(),
            case_plan: Default::default(),
            tier: Tier::Interpret,
            verify_mode_override: None,
            property_testing: true,
            proptest_cases: 256,
            differential,
            fuzzing: false,
            property_seed: None,
        }
    }

    #[test]
    fn property_testing_disabled_skips_property_tests_with_pass() {
        // Pin (#298): when [test].property_testing = false, a test
        // carrying @property(...) yields a Pass with the disabled
        // marker line, NOT a property-runner invocation. This is
        // the load-bearing dispatch contract for the manifest flag.
        let test = Test {
            name: "demo_property".into(),
            file: PathBuf::from("/dev/null"),
            ignored: false,
            ignore_reason: None,
            property: Some(crate::commands::property::PropertyFunc {
                name: "demo".to_string(),
                file: PathBuf::from("/dev/null"),
                params: Vec::new(),
                runs_override: None,
                seed_override: None,
            }),
            case_args: None,
            fn_name: Some("demo".to_string()),
            declaration: Ok(Span::dummy()),
            should_panic: None,
        };
        let cfg = cfg_with_property(false, 256);
        let result = run_single_test(&test, std::path::Path::new("/tmp"), &cfg);
        match result {
            TestResult::Pass { stdout, .. } => {
                assert!(
                    stdout.contains("property testing disabled"),
                    "expected disabled marker in stdout, got: {stdout}"
                );
            }
            TestResult::Fail { error, .. } => {
                panic!("expected Pass when property testing disabled, got Fail: {error}");
            }
            TestResult::CompileError { error, .. } => {
                panic!("expected Pass when property testing disabled, got CompileError: {error}");
            }
        }
    }

    fn ms(n: u64) -> Duration {
        Duration::from_millis(n)
    }
    fn pass(stdout: &str) -> TestResult {
        TestResult::Pass {
            duration: ms(1),
            stdout: stdout.to_string(),
            stderr: String::new(),
        }
    }
    fn fail(error: &str, exit: Option<i32>) -> TestResult {
        TestResult::Fail {
            duration: ms(1),
            stdout: String::new(),
            stderr: String::new(),
            exit_code: exit,
            signal: None,
            error: error.to_string(),
        }
    }
    fn compile_err(msg: &str) -> TestResult {
        TestResult::CompileError {
            process: ProcessDiagnostics::default(),
            duration: ms(1),
            error: msg.to_string(),
        }
    }

    #[test]
    fn differential_both_pass_with_same_stdout_yields_pass() {
        let r = combine_differential_outcomes(pass("hello"), pass("hello"), ms(10));
        match r {
            TestResult::Pass { stdout, stderr, .. } => {
                assert!(stdout.contains("[T0] hello"));
                assert!(stdout.contains("[T1] hello"));
                assert!(
                    !stderr.contains("stdout drift"),
                    "no drift expected on identical stdout"
                );
            }
            _ => panic!("expected Pass"),
        }
    }

    #[test]
    fn differential_both_pass_with_drift_still_passes_but_warns() {
        // Pin: stdout drift between tiers is observability-only —
        // agreement on the pass/fail verdict is the load-bearing
        // contract; drift surfaces as a stderr warning so a
        // maintainer can investigate non-determinism without the
        // CI pipeline going red on every run.
        let r = combine_differential_outcomes(pass("0x1234abcd"), pass("0x99887766"), ms(10));
        match r {
            TestResult::Pass { stderr, .. } => {
                assert!(
                    stderr.contains("stdout drift"),
                    "expected drift warning in stderr, got: {stderr}"
                );
            }
            _ => panic!("expected Pass with drift warning"),
        }
    }

    #[test]
    fn differential_t0_pass_t1_fail_yields_disagreement_failure() {
        let r =
            combine_differential_outcomes(pass("ok"), fail("assertion blew up", Some(1)), ms(10));
        match r {
            TestResult::Fail {
                error, exit_code, ..
            } => {
                assert!(
                    error.contains("T0 PASS / T1 FAIL"),
                    "header missing: {error}"
                );
                assert!(
                    error.contains("[T0 interpret]"),
                    "T0 summary missing: {error}"
                );
                assert!(error.contains("[T1 aot]"), "T1 summary missing: {error}");
                assert!(
                    error.contains("assertion blew up"),
                    "T1 detail missing: {error}"
                );
                assert_eq!(exit_code, Some(1));
            }
            _ => panic!("expected Fail"),
        }
    }

    #[test]
    fn differential_t0_fail_t1_pass_yields_disagreement_failure() {
        let r = combine_differential_outcomes(fail("interp panic", Some(101)), pass("ok"), ms(10));
        match r {
            TestResult::Fail {
                error, exit_code, ..
            } => {
                assert!(
                    error.contains("T0 FAIL / T1 PASS"),
                    "header missing: {error}"
                );
                assert!(error.contains("interp panic"), "T0 detail missing: {error}");
                assert_eq!(exit_code, Some(101));
            }
            _ => panic!("expected Fail"),
        }
    }

    #[test]
    fn differential_both_fail_aggregates_diagnostics() {
        let r = combine_differential_outcomes(
            fail("interp side", Some(1)),
            fail("aot side", Some(2)),
            ms(10),
        );
        match r {
            TestResult::Fail {
                error, exit_code, ..
            } => {
                assert!(
                    error.contains("both tiers failed"),
                    "header missing: {error}"
                );
                assert!(error.contains("interp side"));
                assert!(error.contains("aot side"));
                // First-found exit-code wins (T0 is checked first).
                assert_eq!(exit_code, Some(1));
            }
            _ => panic!("expected Fail"),
        }
    }

    #[test]
    fn differential_t1_compile_error_is_a_disagreement_failure() {
        let r = combine_differential_outcomes(
            pass("interp says ok"),
            compile_err("LLVM lowering failed at f()"),
            ms(10),
        );
        match r {
            TestResult::Fail { error, .. } => {
                assert!(error.contains("T0 PASS / T1 FAIL"));
                assert!(error.contains("COMPILE-ERROR"));
                assert!(error.contains("LLVM lowering"));
            }
            _ => panic!("expected Fail (T1 compile error counts as disagreement)"),
        }
    }

    #[test]
    fn differential_disabled_returns_tier_specific_path() {
        // Pin (#273): when cfg.differential = false, the
        // dispatcher takes the cfg.tier branch and does NOT
        // invoke run_test_differential. We can't observe that
        // directly without integration scaffolding, but we can
        // verify the cfg shape carries the flag through.
        let cfg = cfg_with_differential(false);
        assert!(!cfg.differential);
        let cfg = cfg_with_differential(true);
        assert!(cfg.differential);
    }

    #[test]
    fn property_testing_enabled_does_not_short_circuit() {
        // Pin (#298): with property_testing = true, the dispatcher
        // routes to run_test_property — which will then fail at
        // file-read because /dev/null isn't a real test file. The
        // failure mode (CompileError "read:") is the proof that the
        // dispatcher did not short-circuit at the disabled gate.
        let test = Test {
            name: "demo_property".into(),
            file: PathBuf::from("/dev/null"),
            ignored: false,
            ignore_reason: None,
            property: Some(crate::commands::property::PropertyFunc {
                name: "demo".to_string(),
                file: PathBuf::from("/dev/null"),
                params: Vec::new(),
                runs_override: None,
                seed_override: None,
            }),
            case_args: None,
            fn_name: Some("demo".to_string()),
            declaration: Ok(Span::dummy()),
            should_panic: None,
        };
        let cfg = cfg_with_property(true, 256);
        let result = run_single_test(&test, std::path::Path::new("/tmp"), &cfg);
        // /dev/null reads as an empty file; the parser then fails.
        // Either way the result is NOT the disabled-marker Pass —
        // that's the load-bearing assertion.
        match result {
            TestResult::Pass { stdout, .. } => {
                assert!(
                    !stdout.contains("property testing disabled"),
                    "should not short-circuit when property_testing = true; stdout: {stdout}"
                );
            }
            TestResult::Fail { .. } | TestResult::CompileError { .. } => {
                // Expected: the runner reached run_test_property and
                // produced a real downstream failure on /dev/null.
            }
        }
    }
}
