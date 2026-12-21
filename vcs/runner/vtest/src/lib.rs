//! VCS Test Runner Library
//!
//! The `vtest` crate provides the core functionality for the Verum Compliance Suite
//! test runner. It handles test discovery, execution across multiple tiers, and
//! result reporting.
//!
//! # Architecture
//!
//! ```text
//! ┌─────────────────────────────────────────────────────────────────┐
//! │                        VTEST ARCHITECTURE                        │
//! ├─────────────────────────────────────────────────────────────────┤
//! │                                                                   │
//! │    CLI Layer (main.rs)                                          │
//! │         │                                                        │
//! │         ▼                                                        │
//! │    ┌─────────────────────────────────────────────────────────┐  │
//! │    │                   VTestRunner                            │  │
//! │    │  • Orchestrates test discovery and execution            │  │
//! │    │  • Manages parallel execution with worker pool          │  │
//! │    │  • Coordinates differential testing                     │  │
//! │    │  • Supports fail-fast mode                              │  │
//! │    └──────────────────────────┬──────────────────────────────┘  │
//! │                               │                                  │
//! │         ┌─────────────────────┼─────────────────────┐           │
//! │         ▼                     ▼                     ▼           │
//! │    ┌──────────┐        ┌──────────┐         ┌──────────┐       │
//! │    │ Directive│        │ Executor │         │ Reporter │       │
//! │    │ Parser   │        │          │         │          │       │
//! │    └──────────┘        └──────────┘         └──────────┘       │
//! │                                                                   │
//! └─────────────────────────────────────────────────────────────────┘
//! ```
//!
//! # Modules
//!
//! - [`directive`]: Parses test directives from `.vr` files
//! - [`discovery`]: Flexible test discovery with filtering
//! - [`executor`]: Executes tests across different tiers
//! - [`report`]: Generates test reports in various formats
//!
//! # Example Usage
//!
//! ```rust,ignore
//! use vtest::{VTestRunner, RunnerConfig};
//!
//! #[tokio::main]
//! async fn main() {
//!     let config = RunnerConfig::default();
//!     let runner = VTestRunner::new(config);
//!
//!     let results = runner.run_tests("specs/**/*.vr").await.unwrap();
//!     println!("Passed: {}, Failed: {}", results.passed, results.failed);
//! }
//! ```

#![allow(clippy::all)]
#![allow(clippy::pedantic)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
#![allow(unreachable_code)]
#![allow(unreachable_patterns)]

pub mod benchmark;
pub mod cache;
pub mod config;
pub mod contract_gen;
pub mod differential;
pub mod directive;
pub mod discovery;
pub mod executor;
pub mod filter;
pub mod fuzz;
pub mod isolation;
pub mod mock;
pub mod progress;
pub mod report;
pub mod snapshot;
pub mod watch;
pub mod worker;

use crate::directive::{DirectiveError, Level, TestDirectives, Tier, discover_tests};
use crate::executor::{
    Executor, ExecutorConfig, ProcessOutput, TestOutcome, TestResult, compare_differential_results,
};
use crate::report::{ReportFormat, Reporter};
use indicatif::{ProgressBar, ProgressStyle};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use thiserror::Error;
use tokio::sync::{Mutex, Semaphore};
use verum_common::{List, Map, Set, Text};
use verum_compiler::{CompilationPipeline, CompilerOptions, OutputFormat, Session};

/// Error type for the test runner.
#[derive(Debug, Error)]
pub enum RunnerError {
    #[error("Directive error: {0}")]
    DirectiveError(#[from] DirectiveError),

    #[error("Executor error: {0}")]
    ExecutorError(#[from] executor::ExecutorError),

    #[error("Report error: {0}")]
    ReportError(#[from] report::ReportError),

    #[error("Configuration error: {0}")]
    ConfigError(Text),

    #[error("IO error: {0}")]
    IoError(#[from] std::io::Error),

    /// A spec whose directives do not parse is SKIPPED — it cannot fail and
    /// it cannot pass, so it has left the set the run reports a percentage
    /// of. Warning was right for a tool exploring a tree and wrong for a
    /// gate; worse, the warning was behind `--verbose`, so by default the
    /// subject vanished in silence.
    ///
    /// Forty-four specs were in this state when it was first measured, and
    /// that number was a LOWER BOUND: only the first error per file is
    /// reported, so each repair uncovered the next (T1049).
    #[error(
        "{0} spec(s) could not be read, so they were neither run nor counted:\n{1}\n  \
             A spec that fails to parse its directives is not a skipped test — it is an \
             absent one, and a level cannot claim a percentage of a set it did not read. \
             Fix the directive, or mark the spec `@skip: <reason>` so it is counted and named."
    )]
    UnreadableSpecs(usize, Text),
}

/// Configuration for the test runner.
#[derive(Debug, Clone)]
pub struct RunnerConfig {
    /// Base paths to search for tests
    pub test_paths: List<PathBuf>,
    /// Glob pattern for test files
    pub test_pattern: Text,
    /// Patterns to exclude
    pub exclude_patterns: List<Text>,
    /// Tags to include (empty = all)
    pub include_tags: Set<Text>,
    /// Tags to exclude
    pub exclude_tags: Set<Text>,
    /// Levels to run (empty = all)
    pub levels: Set<Level>,
    /// Tiers to run (empty = all from test)
    pub tiers: Set<Tier>,
    /// Maximum parallel test execution
    pub parallel: usize,
    /// Default timeout in milliseconds
    pub default_timeout_ms: u64,
    /// Executor configuration
    pub executor_config: ExecutorConfig,
    /// Output format
    pub output_format: ReportFormat,
    /// Output path (None = stdout)
    pub output_path: Option<PathBuf>,
    /// Verbose mode
    pub verbose: bool,
    /// Use colors in output
    pub use_colors: bool,
    /// Fail fast (stop on first failure)
    pub fail_fast: bool,
    /// Watch mode
    pub watch: bool,
    /// Compiler version (for reports)
    pub compiler_version: Text,
    /// Show progress bar
    pub show_progress: bool,
    /// Shuffle test order (for detecting order-dependent failures)
    pub shuffle: bool,
    /// Random seed for shuffle
    pub shuffle_seed: Option<u64>,
    /// Retry failed tests
    pub retry_failed: usize,
    /// Run differential tests (compare Tier 0 vs Tier 3)
    pub differential: bool,
    /// Tolerance for floating-point comparison in differential tests
    pub differential_tolerance: f64,
    /// Update expected output files with actual results
    pub update_expectations: bool,
    /// Show only summary (no individual test results)
    pub summary_only: bool,
    /// Filter by test name pattern (supports glob patterns)
    pub filter_pattern: Option<Text>,
    /// Retry failed tests N times (duplicated for CLI compat)
    pub retries: u32,
    /// Save test results to a baseline file for comparison
    pub save_baseline: Option<PathBuf>,
    /// Compare results against a baseline file
    pub compare_baseline: Option<PathBuf>,
    /// Generate coverage information
    pub coverage: bool,
    /// Show diffs for failures
    pub show_diff: bool,
    /// Quiet mode (only show failures)
    pub quiet: bool,
    /// Execution isolation mode (`None`, `Worker`, or `Process`).
    pub isolation: isolation::IsolationLevel,
    /// Optional custom worker executable path (defaults to current_exe()).
    pub worker_program: Option<PathBuf>,
    /// Optional custom arguments for `worker_program` (empty defaults to `["__worker"]`).
    pub worker_args: List<Text>,
    /// Per-worker RSS ceiling in bytes before cleanly recycling between specs.
    pub worker_max_rss_bytes: u64,
    /// Outer grace period in milliseconds beyond per-spec timeout before force-killing a worker.
    pub worker_timeout_grace_ms: u64,
}

impl Default for RunnerConfig {
    fn default() -> Self {
        Self {
            test_paths: vec![PathBuf::from("specs")].into(),
            test_pattern: "**/*.vr".to_string().into(),
            exclude_patterns: vec![
                "**/skip/**".to_string().into(),
                "**/wip/**".to_string().into(),
            ]
            .into(),
            include_tags: Set::new(),
            exclude_tags: Set::new(),
            levels: Set::new(),
            tiers: Set::new(),
            parallel: default_parallel(),
            default_timeout_ms: 30_000,
            executor_config: ExecutorConfig::default(),
            output_format: ReportFormat::Console,
            output_path: None,
            verbose: false,
            use_colors: true,
            fail_fast: false,
            watch: false,
            compiler_version: "unknown".to_string().into(),
            show_progress: true,
            shuffle: false,
            shuffle_seed: None,
            retry_failed: 0,
            differential: false,
            differential_tolerance: 0.0001,
            update_expectations: false,
            summary_only: false,
            filter_pattern: None,
            retries: 0,
            save_baseline: None,
            compare_baseline: None,
            coverage: false,
            show_diff: true,
            quiet: false,
            isolation: isolation::IsolationLevel::None,
            worker_program: None,
            worker_args: List::new(),
            worker_max_rss_bytes: worker::DEFAULT_WORKER_MAX_RSS_BYTES,
            worker_timeout_grace_ms: worker::DEFAULT_WORKER_TIMEOUT_GRACE_MS,
        }
    }
}

/// Live statistics during test execution.
#[derive(Debug)]
pub struct LiveStats {
    /// Total tests to run
    pub total: AtomicUsize,
    /// Tests completed
    pub completed: AtomicUsize,
    /// Tests passed
    pub passed: AtomicUsize,
    /// Tests failed
    pub failed: AtomicUsize,
    /// Tests skipped
    pub skipped: AtomicUsize,
    /// Flag to stop execution (for fail-fast)
    pub should_stop: AtomicBool,
    /// WHY execution stopped, when it did.
    ///
    /// The flag alone reaches the report as silence: the futures that
    /// see it return without a result, the reporter counts results, and
    /// the run states a pass rate over the part it finished. The reason
    /// has to travel with the flag so the report can name it.
    pub stop_reason: std::sync::Mutex<Option<Text>>,
    /// Start time
    pub start_time: Instant,
}

impl LiveStats {
    /// Create new live stats.
    pub fn new(total: usize) -> Self {
        Self {
            total: AtomicUsize::new(total),
            completed: AtomicUsize::new(0),
            passed: AtomicUsize::new(0),
            failed: AtomicUsize::new(0),
            skipped: AtomicUsize::new(0),
            should_stop: AtomicBool::new(false),
            stop_reason: std::sync::Mutex::new(None),
            start_time: Instant::now(),
        }
    }

    /// Record a test result.
    pub fn record(&self, result: &TestResult) {
        self.completed.fetch_add(1, Ordering::SeqCst);

        if result.all_pass() {
            self.passed.fetch_add(1, Ordering::SeqCst);
        } else if result.outcomes.iter().all(|o| o.is_skip()) {
            self.skipped.fetch_add(1, Ordering::SeqCst);
        } else {
            self.failed.fetch_add(1, Ordering::SeqCst);
        }
    }

    /// Check if we should stop execution.
    pub fn should_stop(&self) -> bool {
        self.should_stop.load(Ordering::SeqCst)
    }

    /// Signal to stop execution.
    /// Stop, and record why so the report can say it.
    pub fn stop_with(&self, reason: impl Into<Text>) {
        if let Ok(mut slot) = self.stop_reason.lock() {
            if slot.is_none() {
                *slot = Some(reason.into());
            }
        }
        self.stop();
    }

    /// The reason execution stopped, if it was stopped with one.
    pub fn stop_reason(&self) -> Option<Text> {
        self.stop_reason.lock().ok().and_then(|g| g.clone())
    }

    pub fn stop(&self) {
        self.should_stop.store(true, Ordering::SeqCst);
    }

    /// Get completion percentage.
    pub fn progress_percent(&self) -> f64 {
        let total = self.total.load(Ordering::SeqCst);
        if total == 0 {
            return 100.0;
        }
        (self.completed.load(Ordering::SeqCst) as f64 / total as f64) * 100.0
    }

    /// Get elapsed time.
    pub fn elapsed(&self) -> Duration {
        self.start_time.elapsed()
    }

    /// Get estimated time remaining.
    pub fn estimated_remaining(&self) -> Option<Duration> {
        let completed = self.completed.load(Ordering::SeqCst);
        let total = self.total.load(Ordering::SeqCst);

        if completed == 0 {
            return None;
        }

        let elapsed = self.elapsed().as_secs_f64();
        let rate = completed as f64 / elapsed;
        let remaining = (total - completed) as f64 / rate;

        Some(Duration::from_secs_f64(remaining))
    }
}

/// Summary of test run results.
#[derive(Debug, Clone, Default)]
pub struct RunSummary {
    /// Total tests discovered
    pub total: usize,
    /// Tests passed
    pub passed: usize,
    /// Tests failed
    pub failed: usize,
    /// Tests skipped
    pub skipped: usize,
    /// Tests errored
    pub errored: usize,
    /// Total duration
    pub duration: Duration,
    /// Results by level
    pub by_level: Map<Level, LevelStats>,
    /// Results by tier
    pub by_tier: Map<Tier, TierStats>,
    /// Why the run stopped before reaching every discovered spec.
    pub stopped_early: Option<Text>,
}

/// Statistics for a level.
#[derive(Debug, Clone, Default)]
pub struct LevelStats {
    pub total: usize,
    pub passed: usize,
    pub failed: usize,
}

/// Statistics for a tier.
#[derive(Debug, Clone, Default)]
pub struct TierStats {
    pub total: usize,
    pub passed: usize,
    pub failed: usize,
    pub total_duration: Duration,
}

/// The main test runner.
pub struct VTestRunner {
    config: RunnerConfig,
    executor: Executor,
}

/// Path of the in-flight log: the specs a run has STARTED but not finished.
///
/// The breadcrumb below is off by default for a good reason — at parallel 4
/// it is one line per spec and drowns the run — and the cost of that was
/// paid twice on 2026-09-12, when `vtest run vcs/specs/L0-critical`
/// segfaulted after an hour with no summary, no exit line and no spec path,
/// exactly the case T0829 wrote the breadcrumb for. Both times the
/// breadcrumb was absent because nobody had set the variable IN ADVANCE of a
/// crash nobody expected.
///
/// A file costs no log noise and needs no foresight. It is truncated at the
/// start of a run, appended to before each spec, and REMOVED when the run
/// finishes normally — so its existence afterwards is itself the signal, and
/// its last lines name the specs that were in flight when the process died.
fn inflight_path() -> std::path::PathBuf {
    std::env::var_os("VTEST_INFLIGHT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::env::temp_dir().join("vtest-inflight.log"))
}

fn inflight_begin() -> std::path::PathBuf {
    let p = inflight_path();
    let _ = std::fs::write(&p, b"");
    p
}

pub(crate) fn inflight_note(path: &str) {
    use std::io::Write;
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(inflight_path())
    {
        let _ = writeln!(f, "{path}");
    }
}

fn inflight_end() {
    let _ = std::fs::remove_file(inflight_path());
}

impl VTestRunner {
    /// Create a new test runner with the given configuration.
    pub fn new(config: RunnerConfig) -> Self {
        let executor = Executor::new(config.executor_config.clone());
        Self { config, executor }
    }

    /// Discover all tests matching the configuration.
    pub fn discover(&self) -> Result<List<TestDirectives>, RunnerError> {
        let mut all_tests = List::new();
        let mut unreadable: Vec<String> = Vec::new();
        let exclude_refs: List<&str> = self
            .config
            .exclude_patterns
            .iter()
            .map(|s| s.as_str())
            .collect();

        for base_path in &self.config.test_paths {
            let test_paths = discover_tests(base_path, &self.config.test_pattern, &exclude_refs)?;

            for path in test_paths {
                match TestDirectives::from_file(Path::new(&path)) {
                    Ok(directives) => {
                        // Filter by level
                        if !self.config.levels.is_empty()
                            && !self.config.levels.contains(&directives.level)
                        {
                            continue;
                        }

                        // Filter by tags
                        if !directives
                            .matches_tags(&self.config.include_tags, &self.config.exclude_tags)
                        {
                            continue;
                        }

                        // Surface parse warnings (unknown `@foo:` directives,
                        // malformed @expected-error specs, etc.) so test-file
                        // bugs don't hide behind silent acceptance.
                        if self.config.verbose && !directives.parse_warnings.is_empty() {
                            for w in directives.parse_warnings.iter() {
                                eprintln!("{}: directive warning — {}", path, w);
                            }
                        }

                        all_tests.push(directives);
                    }
                    Err(DirectiveError::MissingTestDirective) => {
                        // Skip files without @test directive
                        continue;
                    }
                    Err(e) => {
                        // NOT a warning, and not gated on --verbose: see
                        // `RunnerError::UnreadableSpecs`.
                        unreadable.push(format!("    {}: {}", path, e));
                    }
                }
            }
        }

        if !unreadable.is_empty() {
            return Err(RunnerError::UnreadableSpecs(
                unreadable.len(),
                unreadable.join("\n").into(),
            ));
        }

        Ok(all_tests)
    }

    /// Run all tests matching the configuration.
    pub async fn run(&self) -> Result<(List<TestResult>, RunSummary), RunnerError> {
        let tests = self.discover()?;
        self.run_tests(tests).await
    }

    /// Run a specific list of tests.
    pub async fn run_tests(
        &self,
        tests: List<TestDirectives>,
    ) -> Result<(List<TestResult>, RunSummary), RunnerError> {
        let use_workers = matches!(
            self.config.isolation,
            isolation::IsolationLevel::Worker | isolation::IsolationLevel::Process
        ) || tests.iter().any(|t| {
            matches!(t.isolation.as_deref(), Some("worker") | Some("process"))
        });

        // Warm up the stdlib cache before parallel execution only in in-process
        // (`--isolation none`) mode. In worker/process mode, the orchestrator
        // never runs Verum directly; each worker warms its own process-local cache.
        if !use_workers && verum_compiler::get_cached_stdlib_registry().is_none() {
            let warmup_path = tests
                .first()
                .map(|t| PathBuf::from(&t.source_path))
                .unwrap_or_else(|| PathBuf::from("warmup.vr"));
            let options = CompilerOptions {
                input: warmup_path,
                output_format: OutputFormat::Human,
                ..Default::default()
            };
            let mut session = Session::new(options);
            let mut pipeline = CompilationPipeline::new_check(&mut session);
            let _ = pipeline.run_check_only();
            // Cache is now populated — subsequent tests use fast path
        }

        let start = Instant::now();
        let total = tests.len();
        let inflight = inflight_begin();
        if self.config.verbose {
            println!("  in-flight log: {}", inflight.display());
        }

        // Handle test shuffling if enabled
        let tests = if self.config.shuffle {
            self.shuffle_tests(tests)
        } else {
            tests
        };

        // Create live stats for progress tracking
        let stats = Arc::new(LiveStats::new(total));

        // Setup progress bar if enabled
        let progress_bar = if self.config.show_progress && !self.config.verbose {
            let pb = ProgressBar::new(total as u64);
            pb.set_style(
                ProgressStyle::default_bar()
                    .template("{spinner:.green} [{elapsed_precise}] [{bar:40.cyan/blue}] {pos}/{len} ({percent}%) {msg}")
                    .unwrap()
                    .progress_chars("=>-"),
            );
            Some(pb)
        } else {
            None
        };

        let results = if use_workers {
            let effective_mode = match self.config.isolation {
                isolation::IsolationLevel::Process => isolation::IsolationLevel::Process,
                _ => isolation::IsolationLevel::Worker,
            };
            let pool_cfg = worker::WorkerPoolConfig {
                parallel: self.config.parallel,
                isolation: effective_mode,
                executor_config: self.config.executor_config.clone(),
                worker_program: self.config.worker_program.clone(),
                worker_args: self.config.worker_args.clone(),
                max_worker_rss_bytes: self.config.worker_max_rss_bytes,
                timeout_grace_ms: self.config.worker_timeout_grace_ms,
                fail_fast: self.config.fail_fast,
                retry_count: self.config.retry_failed,
            };
            let (worker_results, _pids) = worker::run_tests_in_workers(
                tests,
                pool_cfg,
                stats.clone(),
                progress_bar.clone(),
            )
            .await?;
            worker_results
        } else {
            // Memory watchdog: monitor RSS and trigger fail-fast if memory exceeds 8GB.
            // This protects against in-process tests (direct library integration) that
            // cannot be constrained by setrlimit since they share the vtest process.
            let watchdog_stats = stats.clone();
            let _memory_watchdog = tokio::spawn(async move {
                const MAX_RSS_BYTES: u64 = 8 * 1024 * 1024 * 1024; // 8GB
                const CHECK_INTERVAL: Duration = Duration::from_secs(2);
                loop {
                    tokio::time::sleep(CHECK_INTERVAL).await;
                    if watchdog_stats.should_stop() {
                        break;
                    }
                    if let Some(rss) = get_current_rss_bytes() {
                        if rss > MAX_RSS_BYTES {
                            eprintln!(
                                "[vtest] MEMORY WATCHDOG: RSS {} MB exceeds {} MB limit — stopping tests",
                                rss / (1024 * 1024),
                                MAX_RSS_BYTES / (1024 * 1024),
                            );
                            watchdog_stats.stop_with(format!(
                                "the memory watchdog stopped the run at RSS {} MB (limit {} MB); \
                                 the specs it never reached are the tail of the discovery order",
                                rss / (1024 * 1024),
                                MAX_RSS_BYTES / (1024 * 1024),
                            ));
                            break;
                        }
                    }
                }
            });

            // Create a semaphore for parallel execution
            let semaphore = Arc::new(Semaphore::new(self.config.parallel));

            // Create results collector (thread-safe)
            let results = Arc::new(Mutex::new(List::new()));

            // Run tests in parallel with fail-fast support
            let fail_fast = self.config.fail_fast;
            let retry_count = self.config.retry_failed;

            let futures: Vec<_> = tests
                .into_iter()
                .map(|directives| {
                    let semaphore = semaphore.clone();
                    let stats = stats.clone();
                    let results = results.clone();
                    let progress_bar = progress_bar.clone();
                    let executor = self.executor.clone();

                    async move {
                        // Check if we should stop (fail-fast triggered)
                        if stats.should_stop() {
                            return;
                        }

                        // Acquire permit from semaphore
                        let _permit = match semaphore.acquire().await {
                            Ok(p) => p,
                            Err(_) => return,
                        };

                        // Check again after acquiring permit
                        if stats.should_stop() {
                            return;
                        }

                        if std::env::var_os("VTEST_TRACE_SPEC").is_some() {
                            eprintln!("[vtest] START {}", directives.source_path);
                        }
                        // The file costs nothing to read and survives a SIGSEGV.
                        inflight_note(&directives.source_path);

                        // Execute the test with optional retries
                        let mut result = match executor.execute(directives.clone()).await {
                            Ok(r) => r,
                            Err(e) => {
                                // Create an error result
                                TestResult {
                                    directives: directives.clone(),
                                    outcomes: vec![TestOutcome::Error {
                                        tier: Tier::Tier0,
                                        error: e.to_string().into(),
                                    }]
                                    .into(),
                                    total_duration: Duration::ZERO,
                                }
                            }
                        };

                        // Retry failed tests if configured
                        for _ in 0..retry_count {
                            if result.all_pass() {
                                break;
                            }
                            // Retry
                            result = match executor.execute(directives.clone()).await {
                                Ok(r) => r,
                                Err(e) => TestResult {
                                    directives: directives.clone(),
                                    outcomes: vec![TestOutcome::Error {
                                        tier: Tier::Tier0,
                                        error: e.to_string().into(),
                                    }]
                                    .into(),
                                    total_duration: Duration::ZERO,
                                },
                            };
                        }

                        // Record stats
                        stats.record(&result);

                        // Update progress bar
                        if let Some(ref pb) = progress_bar {
                            let passed = stats.passed.load(Ordering::SeqCst);
                            let failed = stats.failed.load(Ordering::SeqCst);
                            pb.set_message(format!("{} passed, {} failed", passed, failed));
                            pb.inc(1);
                        }

                        // Check for fail-fast
                        if fail_fast && !result.all_pass() {
                            stats.stop();
                        }

                        // Store result
                        let mut results_guard = results.lock().await;
                        results_guard.push(result);
                    }
                })
                .collect();

            // Execute all futures concurrently
            futures::future::join_all(futures).await;

            Arc::try_unwrap(results)
                .expect("All futures completed")
                .into_inner()
        };

        // REACHED ONLY ON A NORMAL FINISH. If the process dies before this,
        // the file stays behind and its tail names the specs in flight.
        inflight_end();

        // Finish progress bar
        if let Some(pb) = progress_bar {
            pb.finish_with_message("done");
        }

        // Build summary
        let mut summary = RunSummary {
            total,
            duration: start.elapsed(),
            stopped_early: stats.stop_reason(),
            ..Default::default()
        };

        for result in &results {
            // Level stats
            let level_stats = summary.by_level.entry(result.directives.level).or_default();
            level_stats.total += 1;

            let test_passed = result.all_pass();
            if test_passed {
                summary.passed += 1;
                level_stats.passed += 1;
            } else {
                summary.failed += 1;
                level_stats.failed += 1;
            }

            // Tier stats
            for outcome in &result.outcomes {
                let tier_stats = summary.by_tier.entry(outcome.tier()).or_default();
                tier_stats.total += 1;

                if let Some(duration) = outcome.duration() {
                    tier_stats.total_duration += duration;
                }

                if outcome.is_pass() {
                    tier_stats.passed += 1;
                } else if outcome.is_fail() {
                    tier_stats.failed += 1;
                }
            }
        }

        Ok((results, summary))
    }

    /// Shuffle tests using configured seed or random.
    fn shuffle_tests(&self, mut tests: List<TestDirectives>) -> List<TestDirectives> {
        use std::collections::hash_map::DefaultHasher;
        use std::hash::{Hash, Hasher};

        let seed = self.config.shuffle_seed.unwrap_or_else(|| {
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos() as u64)
                .unwrap_or(12345)
        });

        // Simple Fisher-Yates shuffle with deterministic seed
        let n = tests.len();
        let mut hasher = DefaultHasher::new();

        for i in (1..n).rev() {
            seed.hash(&mut hasher);
            i.hash(&mut hasher);
            let j = (hasher.finish() as usize) % (i + 1);
            tests.swap(i, j);
        }

        tests
    }

    /// Run differential tests (compare results across tiers).
    pub async fn run_differential(
        &self,
        tests: List<TestDirectives>,
    ) -> Result<(List<TestResult>, RunSummary), RunnerError> {
        let start = Instant::now();
        let mut results = List::new();
        let mut summary = RunSummary {
            total: tests.len(),
            duration: Duration::default(),
            ..Default::default()
        };

        for directives in tests {
            // Run on all specified tiers
            let mut tier_outputs: List<ProcessOutput> = List::new();
            let mut outcomes: List<TestOutcome> = List::new();

            for tier in &directives.tiers {
                match self.run_single_tier(&directives, *tier).await {
                    Ok((output, outcome)) => {
                        tier_outputs.push(output);
                        outcomes.push(outcome);
                    }
                    Err(e) => {
                        outcomes.push(TestOutcome::Error {
                            tier: *tier,
                            error: e.to_string().into(),
                        });
                    }
                }
            }

            // Compare results across tiers
            if tier_outputs.len() >= 2 {
                match compare_differential_results(&tier_outputs, 0.1) {
                    Ok(()) => {
                        // All tiers match - this is good
                        summary.passed += 1;
                    }
                    Err(reason) => {
                        // Tiers don't match - this is a failure
                        summary.failed += 1;
                        // Replace the first outcome with a failure
                        if !outcomes.is_empty() {
                            outcomes[0] = TestOutcome::Fail {
                                tier: outcomes[0].tier(),
                                reason,
                                expected: Some(
                                    "All tiers produce identical results".to_string().into(),
                                ),
                                actual: Some("Tier results differ".to_string().into()),
                                duration: outcomes[0].duration().unwrap_or_default(),
                            };
                        }
                    }
                }
            }

            results.push(TestResult {
                directives,
                outcomes,
                total_duration: start.elapsed(),
            });
        }

        summary.duration = start.elapsed();
        Ok((results, summary))
    }

    /// Run a single test on a single tier.
    async fn run_single_tier(
        &self,
        directives: &TestDirectives,
        tier: Tier,
    ) -> Result<(ProcessOutput, TestOutcome), RunnerError> {
        // This is a simplified version - in practice we'd want the executor
        // to return both the output and the outcome
        let result = self.executor.execute(directives.clone()).await?;

        // Find the outcome for this tier
        let outcome = result
            .outcomes
            .into_iter()
            .find(|o| o.tier() == tier)
            .unwrap_or_else(|| TestOutcome::Skip {
                tier,
                reason: "Tier not executed".to_string().into(),
            });

        // Create a dummy ProcessOutput since we don't have access to the raw output
        // In a real implementation, we'd modify the executor to return this
        let output = ProcessOutput::default();

        Ok((output, outcome))
    }

    /// Generate a report for the given results.
    pub fn generate_report(&self, results: List<TestResult>) -> Result<(), RunnerError> {
        let mut reporter = Reporter::new(self.config.compiler_version.clone())
            .with_colors(self.config.use_colors)
            .with_verbose(self.config.verbose);

        reporter.add_results(results);

        if let Some(ref path) = self.config.output_path {
            reporter.generate_to_file(path, self.config.output_format)?;
        } else {
            let mut stdout = std::io::stdout();
            reporter.generate(&mut stdout, self.config.output_format)?;
        }

        Ok(())
    }

    /// Run tests and generate a report.
    pub async fn run_and_report(&self) -> Result<i32, RunnerError> {
        let (results, summary) = self.run().await?;

        // Print progress if verbose
        if self.config.verbose {
            println!("Ran {} tests in {:?}", summary.total, summary.duration);
        }

        // Generate report
        let mut reporter = Reporter::new(self.config.compiler_version.clone())
            .with_colors(self.config.use_colors)
            .with_verbose(self.config.verbose);

        // THE REPORTER COUNTS RESULTS; DISCOVERY COUNTED SPECS. Hand it
        // both, so a run that stopped early cannot state a pass rate over
        // the part it finished.
        let ran = results.len();
        reporter.add_results(results);
        if summary.total > ran || summary.stopped_early.is_some() {
            reporter = reporter.with_coverage(summary.total, summary.stopped_early.clone());
        }

        if let Some(ref path) = self.config.output_path {
            reporter.generate_to_file(path, self.config.output_format)?;
        } else {
            let mut stdout = std::io::stdout();
            reporter.generate(&mut stdout, self.config.output_format)?;
        }

        // T1452 — A RUN THAT WAS ASKED FOR TESTS AND FOUND NONE IS NOT A PASS.
        //
        // The verdict line is the one field a reader checks, and it is the one
        // that cannot tell "every test passed" from "there were no tests":
        // both leave `failed` at zero. Everything that WOULD tell them apart —
        // the total, the elapsed time — is exactly what a reader skips once
        // the last line says PASSED.
        //
        // Measured 2026-09-12: `vtest run <path matching nothing>` printed
        // `Total: 0 tests` / `RESULT: PASSED` and exited 0, in seconds, over a
        // tree holding 3160 specs. A mistyped path, or a `cd` that makes a
        // repo-relative one resolve elsewhere, turns the suite green.
        //
        // DELIBERATELY HERE AND NOT IN `Reporter::exit_code`: an empty
        // Reporter is legitimately not a failure — `report.rs`'s own test
        // says so ("an empty complete run is not a failure") — and this is
        // the site that knows the difference, because it knows the run was
        // ASKED to discover and came back with nothing. The paths are named
        // so the reader can see what was searched rather than guess.
        if summary.total == 0 {
            let searched: Vec<String> = self
                .config
                .test_paths
                .iter()
                .map(|p| p.display().to_string())
                .collect();
            eprintln!(
                "  NO TESTS DISCOVERED — nothing matched under: {}",
                if searched.is_empty() {
                    "<no paths configured>".to_string()
                } else {
                    searched.join(", ")
                }
            );
            return Ok(1);
        }

        Ok(reporter.exit_code())
    }
}

/// List tests without running them.
pub fn list_tests(
    paths: &[PathBuf],
    pattern: &str,
    exclude: &[Text],
    levels: &Set<Level>,
    tags: &Set<Text>,
) -> Result<List<TestDirectives>, RunnerError> {
    let mut all_tests = List::new();
    let exclude_refs: List<&str> = exclude.iter().map(|s| s.as_str()).collect();

    for base_path in paths {
        let test_paths = discover_tests(base_path, pattern, &exclude_refs)?;

        for path in test_paths {
            match TestDirectives::from_file(Path::new(&path)) {
                Ok(directives) => {
                    // Filter by level
                    if !levels.is_empty() && !levels.contains(&directives.level) {
                        continue;
                    }

                    // Filter by tags
                    if !tags.is_empty() && !directives.tags.iter().any(|t| tags.contains(t)) {
                        continue;
                    }

                    all_tests.push(directives);
                }
                Err(DirectiveError::MissingTestDirective) => continue,
                Err(_) => continue,
            }
        }
    }

    Ok(all_tests)
}

/// Configuration from a vtest.toml file.
#[derive(Debug, Clone, Default, serde::Deserialize)]
pub struct VTestToml {
    #[serde(default)]
    pub discovery: DiscoveryConfig,
    #[serde(default)]
    pub execution: ExecutionConfig,
    #[serde(default)]
    pub reporting: ReportingConfig,
    #[serde(default)]
    pub tiers: TiersConfig,
    #[serde(default)]
    pub differential: DifferentialConfig,
    #[serde(default)]
    pub benchmarks: BenchmarksConfig,
}

#[derive(Debug, Clone, serde::Deserialize)]
pub struct DiscoveryConfig {
    #[serde(default = "default_paths")]
    pub paths: List<Text>,
    #[serde(default = "default_pattern")]
    pub pattern: Text,
    #[serde(default)]
    pub exclude: List<Text>,
}

fn default_paths() -> List<Text> {
    vec!["specs/".to_string().into()].into()
}

fn default_pattern() -> Text {
    "**/*.vr".to_string().into()
}

impl Default for DiscoveryConfig {
    fn default() -> Self {
        Self {
            paths: default_paths(),
            pattern: default_pattern(),
            exclude: vec![
                "**/skip/**".to_string().into(),
                "**/wip/**".to_string().into(),
            ]
            .into(),
        }
    }
}

#[derive(Debug, Clone, serde::Deserialize)]
pub struct ExecutionConfig {
    #[serde(default = "default_parallel")]
    pub parallel: usize,
    #[serde(default = "default_timeout")]
    pub timeout_default: u64,
    #[serde(default = "default_tier")]
    pub tier_default: Text,
}

fn default_parallel() -> usize {
    // Sequential execution: the type checker's large functions (5600+ lines each)
    // create massive stack frames. With 512MB per thread × N concurrent tests,
    // virtual memory exhaustion causes stack overflow. Sequential avoids this.
    1
}

fn default_timeout() -> u64 {
    30_000
}

fn default_tier() -> Text {
    "all".to_string().into()
}

impl Default for ExecutionConfig {
    fn default() -> Self {
        Self {
            parallel: default_parallel(),
            timeout_default: default_timeout(),
            tier_default: default_tier(),
        }
    }
}

#[derive(Debug, Clone, serde::Deserialize)]
pub struct ReportingConfig {
    #[serde(default = "default_format")]
    pub format: Text,
    #[serde(default = "default_colors")]
    pub colors: bool,
    #[serde(default)]
    pub verbose: bool,
    #[serde(default = "default_show_timing")]
    pub show_timing: bool,
}

fn default_format() -> Text {
    "console".to_string().into()
}

fn default_colors() -> bool {
    true
}

fn default_show_timing() -> bool {
    true
}

impl Default for ReportingConfig {
    fn default() -> Self {
        Self {
            format: default_format(),
            colors: default_colors(),
            verbose: false,
            show_timing: default_show_timing(),
        }
    }
}

#[derive(Debug, Clone, Default, serde::Deserialize)]
pub struct TiersConfig {
    pub tier0: Option<TierConfig>,
    pub tier1: Option<TierConfig>,
    pub tier2: Option<TierConfig>,
    pub tier3: Option<TierConfig>,
}

#[derive(Debug, Clone, serde::Deserialize)]
pub struct TierConfig {
    pub interpreter: Option<Text>,
    pub jit: Option<Text>,
    pub aot: Option<Text>,
}

#[derive(Debug, Clone, serde::Deserialize)]
pub struct DifferentialConfig {
    #[serde(default = "default_compare_tiers")]
    pub compare_tiers: List<u8>,
    #[serde(default = "default_tolerance_memory")]
    pub tolerance_memory: f64,
}

fn default_compare_tiers() -> List<u8> {
    vec![0, 3].into()
}

fn default_tolerance_memory() -> f64 {
    0.1
}

impl Default for DifferentialConfig {
    fn default() -> Self {
        Self {
            compare_tiers: default_compare_tiers(),
            tolerance_memory: default_tolerance_memory(),
        }
    }
}

#[derive(Debug, Clone, serde::Deserialize)]
pub struct BenchmarksConfig {
    #[serde(default = "default_warmup")]
    pub warmup_iterations: usize,
    #[serde(default = "default_measure")]
    pub measure_iterations: usize,
    #[serde(default)]
    pub baseline_path: Option<Text>,
}

fn default_warmup() -> usize {
    100
}

fn default_measure() -> usize {
    1000
}

impl Default for BenchmarksConfig {
    fn default() -> Self {
        Self {
            warmup_iterations: default_warmup(),
            measure_iterations: default_measure(),
            baseline_path: None,
        }
    }
}

impl VTestToml {
    /// Load configuration from a file.
    pub fn from_file(path: &Path) -> Result<Self, RunnerError> {
        let content = std::fs::read_to_string(path)?;
        toml::from_str(&content).map_err(|e| RunnerError::ConfigError(e.to_string().into()))
    }

    /// Load configuration from default location.
    pub fn load_default() -> Result<Self, RunnerError> {
        let paths = ["vtest.toml", ".vtest.toml", "test/vtest.toml"];

        for path in paths {
            if Path::new(path).exists() {
                return Self::from_file(Path::new(path));
            }
        }

        Ok(Self::default())
    }

    /// Convert to RunnerConfig.
    pub fn to_runner_config(&self) -> RunnerConfig {
        RunnerConfig {
            test_paths: self.discovery.paths.iter().map(PathBuf::from).collect(),
            test_pattern: self.discovery.pattern.clone(),
            exclude_patterns: self.discovery.exclude.clone(),
            parallel: self.execution.parallel,
            default_timeout_ms: self.execution.timeout_default,
            output_format: ReportFormat::from_str(&self.reporting.format)
                .unwrap_or(ReportFormat::Console),
            verbose: self.reporting.verbose,
            use_colors: self.reporting.colors,
            ..Default::default()
        }
    }
}

/// Get the current process RSS (resident set size) in bytes.
/// Returns None if the measurement is unavailable on this platform.
pub(crate) fn get_current_rss_bytes() -> Option<u64> {
    #[cfg(target_os = "macos")]
    {
        // Use getrusage(RUSAGE_SELF) — ru_maxrss is in bytes on macOS
        let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
        let ret = unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut usage) };
        if ret == 0 {
            Some(usage.ru_maxrss as u64)
        } else {
            None
        }
    }
    #[cfg(target_os = "linux")]
    {
        // Read /proc/self/statm — field 1 is RSS in pages
        if let Ok(statm) = std::fs::read_to_string("/proc/self/statm") {
            let fields: Vec<&str> = statm.split_whitespace().collect();
            if fields.len() >= 2 {
                if let Ok(pages) = fields[1].parse::<u64>() {
                    let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as u64;
                    return Some(pages * page_size);
                }
            }
        }
        None
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_runner_config_default() {
        let config = RunnerConfig::default();
        assert!(!config.test_paths.is_empty());
        assert!(config.parallel > 0);
        assert_eq!(config.output_format, ReportFormat::Console);
    }

    #[test]
    fn test_run_summary_default() {
        let summary = RunSummary::default();
        assert_eq!(summary.total, 0);
        assert_eq!(summary.passed, 0);
        assert_eq!(summary.failed, 0);
    }

    #[test]
    fn test_vtest_toml_default() {
        let config = VTestToml::default();
        assert!(!config.discovery.paths.is_empty());
        assert_eq!(config.execution.parallel, default_parallel());
    }

    /// The in-flight log exists only while a run is unfinished.
    ///
    /// That is the whole design: a crash cannot delete it, so its presence
    /// afterwards says the run died and its last lines say where. Measured
    /// 2026-09-12 — `vtest run vcs/specs/L0-critical` segfaulted twice after
    /// an hour with no summary and no spec path, which is exactly what the
    /// `VTEST_TRACE_SPEC` breadcrumb was written for and exactly what being
    /// off by default denied.
    #[test]
    fn the_in_flight_log_survives_an_unfinished_run_and_not_a_finished_one() {
        let dir = std::env::temp_dir().join(format!("vtest-inflight-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("inflight.log");
        // SAFETY: the test owns this variable for the duration of the test.
        unsafe { std::env::set_var("VTEST_INFLIGHT", &path) };

        let started = inflight_begin();
        assert_eq!(started, path);
        assert!(path.exists(), "a run in progress leaves the file behind");

        inflight_note("vcs/specs/L0-critical/a.vr");
        inflight_note("vcs/specs/L0-critical/b.vr");
        let body = std::fs::read_to_string(&path).unwrap();
        assert!(
            body.contains("a.vr") && body.contains("b.vr"),
            "both are recorded: {body}"
        );
        assert!(
            body.trim_end().ends_with("b.vr"),
            "the LAST line is the last spec started: {body}"
        );

        inflight_end();
        assert!(
            !path.exists(),
            "a finished run removes it — presence is the signal"
        );

        unsafe { std::env::remove_var("VTEST_INFLIGHT") };
        let _ = std::fs::remove_dir_all(&dir);
    }
}
