//! Crash-resilient subprocess worker pool for `vtest` (T0829).
//!
//! Each worker runs `vtest __worker` in its own Unix process group and executes
//! one spec at a time sequentially, reusing its process-local warmed stdlib
//! cache across specs while eliminating cross-thread global-state corruption
//! and containing native signal crashes (`SIGABRT`, `SIGSEGV`, `SIGBUS`, etc.).
//!
//! If a worker dies on a signal, exits unexpectedly, or exceeds its timeout:
//! 1. The worker's entire process group is killed (`SIGKILL`) so no grandchild
//!    processes survive as orphans.
//! 2. The exact in-flight spec is reported as `TestOutcome::Fail` naming the
//!    signal/exit status and trailing stderr output.
//! 3. A fresh worker process is spawned for subsequent specs so the suite
//!    always finishes and reports an authoritative pass/fail summary.

use crate::directive::{TestDirectives, Tier};
use crate::executor::{Executor, ExecutorConfig, TestOutcome, TestResult};
use crate::isolation::IsolationLevel;
use crate::{LiveStats, RunnerError, get_current_rss_bytes, inflight_note};
use indicatif::ProgressBar;
use serde::{Deserialize, Serialize};
use std::collections::VecDeque;
use std::io::{BufRead, Write};
use std::path::PathBuf;
use std::process::Stdio;
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader};
use tokio::process::{Child, ChildStdin, ChildStdout, Command};
use tokio::sync::Mutex as AsyncMutex;
use verum_common::{List, Text};

/// Unique sentinel line prefix separating structured JSON worker responses
/// from arbitrary compiler or test stdout output.
pub const WORKER_RESPONSE_PREFIX: &str = "__VTEST_WORKER_RESPONSE__:";

/// Default per-worker RSS ceiling (4 GiB) before recycling cleanly between specs.
pub const DEFAULT_WORKER_MAX_RSS_BYTES: u64 = 4 * 1024 * 1024 * 1024;

/// Default outer grace period beyond a spec's configured timeout before the
/// orchestrator forcefully kills a wedged worker process group.
pub const DEFAULT_WORKER_TIMEOUT_GRACE_MS: u64 = 5_000;

/// Maximum trailing stderr bytes retained per spec for crash attribution.
const MAX_STDERR_BYTES: usize = 32 * 1024;

/// Maximum trailing non-protocol stdout bytes retained per spec for crash attribution.
const MAX_STRAY_STDOUT_BYTES: usize = 8 * 1024;

/// One spec execution request sent from orchestrator to worker via stdin JSONL.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WorkerRequest {
    pub directives: TestDirectives,
    pub config: ExecutorConfig,
}

/// One spec execution response written by worker to stdout with `WORKER_RESPONSE_PREFIX`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WorkerResponse {
    pub result: TestResult,
    pub rss_bytes: Option<u64>,
    pub worker_pid: u32,
}

/// Configuration for the worker subprocess pool.
#[derive(Debug, Clone)]
pub struct WorkerPoolConfig {
    pub parallel: usize,
    pub isolation: IsolationLevel,
    pub executor_config: ExecutorConfig,
    pub worker_program: Option<PathBuf>,
    pub worker_args: List<Text>,
    pub max_worker_rss_bytes: u64,
    pub timeout_grace_ms: u64,
    pub fail_fast: bool,
    pub retry_count: usize,
}

/// Human-readable name for common Unix fatal signals.
pub fn signal_name(sig: i32) -> &'static str {
    #[cfg(unix)]
    {
        match sig {
            libc::SIGABRT => "SIGABRT",
            libc::SIGSEGV => "SIGSEGV",
            libc::SIGBUS => "SIGBUS",
            libc::SIGFPE => "SIGFPE",
            libc::SIGILL => "SIGILL",
            libc::SIGKILL => "SIGKILL",
            libc::SIGTERM => "SIGTERM",
            libc::SIGINT => "SIGINT",
            libc::SIGPIPE => "SIGPIPE",
            libc::SIGALRM => "SIGALRM",
            libc::SIGTRAP => "SIGTRAP",
            _ => "SIGNAL",
        }
    }
    #[cfg(not(unix))]
    {
        let _ = sig;
        "SIGNAL"
    }
}

/// Entry point for the hidden `vtest __worker` subprocess.
///
/// Reads newline-delimited `WorkerRequest` JSON frames from stdin, executes
/// each spec sequentially using direct library integration, and emits one
/// `WORKER_RESPONSE_PREFIX` JSON line per request to stdout.
pub async fn run_worker_loop() -> Result<i32, RunnerError> {
    let stdin = std::io::stdin();
    let mut reader = std::io::BufReader::new(stdin.lock());
    let mut line = String::new();

    loop {
        line.clear();
        let bytes = reader.read_line(&mut line)?;
        if bytes == 0 {
            break;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        let req: WorkerRequest = serde_json::from_str(trimmed).map_err(|e| {
            RunnerError::ConfigError(format!("Invalid worker request JSON: {e}").into())
        })?;

        let executor = Executor::new(req.config);
        let result = match executor.execute(req.directives.clone()).await {
            Ok(r) => r,
            Err(e) => TestResult {
                directives: req.directives,
                outcomes: vec![TestOutcome::Error {
                    tier: Tier::Tier0,
                    error: e.to_string().into(),
                }]
                .into(),
                total_duration: Duration::ZERO,
            },
        };

        let response = WorkerResponse {
            result,
            rss_bytes: get_current_rss_bytes(),
            worker_pid: std::process::id(),
        };
        let encoded = serde_json::to_string(&response).map_err(|e| {
            RunnerError::ConfigError(format!("Failed to serialize worker response: {e}").into())
        })?;

        let mut stdout = std::io::stdout().lock();
        // Leading newline protects frame alignment even if a test wrote
        // partial stdout without a trailing newline.
        writeln!(stdout, "\n{WORKER_RESPONSE_PREFIX}{encoded}")?;
        stdout.flush()?;
    }

    Ok(0)
}

/// Bounded trailing byte buffer shared between a stderr reader task and its worker handle.
#[derive(Clone, Default)]
struct BoundedCapture {
    bytes: Arc<StdMutex<VecDeque<u8>>>,
}

impl BoundedCapture {
    fn push(&self, chunk: &[u8], limit: usize) {
        if let Ok(mut buf) = self.bytes.lock() {
            for &b in chunk {
                if buf.len() >= limit {
                    buf.pop_front();
                }
                buf.push_back(b);
            }
        }
    }

    fn clear(&self) {
        if let Ok(mut buf) = self.bytes.lock() {
            buf.clear();
        }
    }

    fn snapshot(&self) -> String {
        if let Ok(buf) = self.bytes.lock() {
            let collected: Vec<u8> = buf.iter().copied().collect();
            String::from_utf8_lossy(&collected).trim().to_string()
        } else {
            String::new()
        }
    }
}

/// Live child worker process handle owned exclusively by one supervisor task.
struct WorkerProcess {
    child: Child,
    pid: Option<u32>,
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    stderr_capture: BoundedCapture,
    stderr_task: Option<tokio::task::JoinHandle<()>>,
    specs_executed: usize,
}

enum WorkerCallOutcome {
    Response(WorkerResponse),
    Crashed {
        signal: Option<i32>,
        exit_code: Option<i32>,
        stderr: String,
        stray_stdout: String,
    },
    TimedOut {
        timeout_ms: u64,
        stderr: String,
        stray_stdout: String,
    },
}

impl WorkerProcess {
    fn spawn(program: &PathBuf, extra_args: &[Text]) -> Result<Self, RunnerError> {
        let mut cmd = Command::new(program);
        if extra_args.is_empty() {
            cmd.arg("__worker");
        } else {
            for arg in extra_args {
                cmd.arg(arg.as_str());
            }
        }
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true);

        // Place each worker in its own process group so timeout/crash cleanup
        // can terminate the entire subtree (e.g. AOT child binaries) via
        // kill(-pgid, SIGKILL) with zero leaked grandchildren.
        #[cfg(unix)]
        cmd.process_group(0);

        let mut child = cmd.spawn()?;
        let pid = child.id();
        let stdin = child.stdin.take().ok_or_else(|| {
            RunnerError::ConfigError("Failed to capture worker stdin".into())
        })?;
        let stdout = child.stdout.take().ok_or_else(|| {
            RunnerError::ConfigError("Failed to capture worker stdout".into())
        })?;
        let stderr = child.stderr.take();

        let stderr_capture = BoundedCapture::default();
        let stderr_task = stderr.map(|mut err_pipe| {
            let capture = stderr_capture.clone();
            tokio::spawn(async move {
                let mut buf = [0u8; 4096];
                loop {
                    match err_pipe.read(&mut buf).await {
                        Ok(0) | Err(_) => break,
                        Ok(n) => capture.push(&buf[..n], MAX_STDERR_BYTES),
                    }
                }
            })
        });

        Ok(Self {
            child,
            pid,
            stdin: Some(stdin),
            stdout: BufReader::new(stdout),
            stderr_capture,
            stderr_task,
            specs_executed: 0,
        })
    }

    async fn execute_spec(
        &mut self,
        directives: &TestDirectives,
        config: &ExecutorConfig,
        timeout_grace_ms: u64,
    ) -> WorkerCallOutcome {
        self.stderr_capture.clear();

        let req = WorkerRequest {
            directives: directives.clone(),
            config: config.clone(),
        };
        let mut payload = match serde_json::to_string(&req) {
            Ok(s) => s,
            Err(e) => {
                return WorkerCallOutcome::Crashed {
                    signal: None,
                    exit_code: None,
                    stderr: format!("Failed to serialize worker request: {e}"),
                    stray_stdout: String::new(),
                };
            }
        };
        payload.push('\n');

        let tiers = directives.tiers.len().max(1) as u64;
        let per_tier_timeout = directives.effective_timeout_ms();
        let grace = timeout_grace_ms.min(per_tier_timeout.max(250));
        let outer_timeout_ms = per_tier_timeout
            .saturating_mul(tiers)
            .saturating_add(grace);
        let timeout_dur = Duration::from_millis(outer_timeout_ms);

        let Some(stdin) = self.stdin.as_mut() else {
            return WorkerCallOutcome::Crashed {
                signal: None,
                exit_code: None,
                stderr: "Worker stdin already closed".to_string(),
                stray_stdout: String::new(),
            };
        };
        if let Err(e) = stdin.write_all(payload.as_bytes()).await {
            let (signal, exit_code, stderr) = self.reap_after_failure().await;
            let detail = if stderr.is_empty() {
                format!("Broken worker stdin pipe: {e}")
            } else {
                stderr
            };
            return WorkerCallOutcome::Crashed {
                signal,
                exit_code,
                stderr: detail,
                stray_stdout: String::new(),
            };
        }
        let _ = stdin.flush().await;

        let mut stray_stdout = VecDeque::<u8>::new();
        let read_result = tokio::time::timeout(timeout_dur, async {
            let mut line = String::new();
            loop {
                line.clear();
                match self.stdout.read_line(&mut line).await {
                    Ok(0) => return Ok(None),
                    Ok(_) => {
                        let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
                        if let Some(json) = trimmed.strip_prefix(WORKER_RESPONSE_PREFIX) {
                            match serde_json::from_str::<WorkerResponse>(json) {
                                Ok(resp) => return Ok(Some(resp)),
                                Err(e) => {
                                    return Err(format!(
                                        "Malformed worker response JSON: {e} (line: {json})"
                                    ));
                                }
                            }
                        } else if !trimmed.is_empty() {
                            for b in line.as_bytes() {
                                if stray_stdout.len() >= MAX_STRAY_STDOUT_BYTES {
                                    stray_stdout.pop_front();
                                }
                                stray_stdout.push_back(*b);
                            }
                        }
                    }
                    Err(e) => return Err(format!("Worker stdout read error: {e}")),
                }
            }
        })
        .await;

        let stray_str = {
            let collected: Vec<u8> = stray_stdout.into_iter().collect();
            String::from_utf8_lossy(&collected).trim().to_string()
        };

        match read_result {
            Ok(Ok(Some(resp))) => {
                self.specs_executed += 1;
                WorkerCallOutcome::Response(resp)
            }
            Ok(Ok(None)) => {
                let (signal, exit_code, stderr) = self.reap_after_failure().await;
                WorkerCallOutcome::Crashed {
                    signal,
                    exit_code,
                    stderr,
                    stray_stdout: stray_str,
                }
            }
            Ok(Err(err_msg)) => {
                self.kill_process_group();
                let (signal, exit_code, mut stderr) = self.reap_after_failure().await;
                if !stderr.is_empty() {
                    stderr.push('\n');
                }
                stderr.push_str(&err_msg);
                WorkerCallOutcome::Crashed {
                    signal,
                    exit_code,
                    stderr,
                    stray_stdout: stray_str,
                }
            }
            Err(_) => {
                self.kill_process_group();
                let (_, _, stderr) = self.reap_after_failure().await;
                WorkerCallOutcome::TimedOut {
                    timeout_ms: outer_timeout_ms,
                    stderr,
                    stray_stdout: stray_str,
                }
            }
        }
    }

    fn kill_process_group(&mut self) {
        #[cfg(unix)]
        if let Some(pid) = self.pid {
            // SAFETY: kill(2) with negative pid signals the worker's dedicated
            // process group created via `process_group(0)`, reaping the worker
            // and every descendant process atomically.
            unsafe {
                libc::kill(-(pid as i32), libc::SIGKILL);
            }
        }
        let _ = self.child.start_kill();
    }

    async fn reap_after_failure(&mut self) -> (Option<i32>, Option<i32>, String) {
        let status = tokio::time::timeout(Duration::from_millis(500), self.child.wait())
            .await
            .ok()
            .and_then(|r| r.ok());

        if status.is_none() {
            self.kill_process_group();
            let _ = tokio::time::timeout(Duration::from_millis(500), self.child.wait()).await;
        }

        // Wait briefly for the stderr drain task to flush trailing crash lines
        // (e.g. glibc malloc abort banner) once the child has exited.
        if let Some(handle) = self.stderr_task.take() {
            let _ = tokio::time::timeout(Duration::from_millis(200), handle).await;
        }

        let exit_code = status.and_then(|s| s.code());
        #[cfg(unix)]
        let signal = status.and_then(|s| {
            use std::os::unix::process::ExitStatusExt;
            s.signal()
        });
        #[cfg(not(unix))]
        let signal: Option<i32> = None;

        (signal, exit_code, self.stderr_capture.snapshot())
    }

    async fn shutdown(mut self) {
        drop(self.stdin.take());
        if tokio::time::timeout(Duration::from_millis(500), self.child.wait())
            .await
            .is_err()
        {
            self.kill_process_group();
            let _ = tokio::time::timeout(Duration::from_millis(500), self.child.wait()).await;
        }
        if let Some(handle) = self.stderr_task.take() {
            let _ = tokio::time::timeout(Duration::from_millis(100), handle).await;
        }
    }
}

fn crash_result(
    directives: &TestDirectives,
    signal: Option<i32>,
    exit_code: Option<i32>,
    stderr: &str,
    stray_stdout: &str,
    duration: Duration,
) -> TestResult {
    let status_desc = match (signal, exit_code) {
        (Some(sig), _) => format!("signal {} ({})", sig, signal_name(sig)),
        (None, Some(code)) => format!("exit code {}", code),
        (None, None) => "unexpected EOF".to_string(),
    };

    let mut reason = format!(
        "Worker process crashed with {} while executing {}",
        status_desc, directives.source_path
    );
    if !stderr.is_empty() {
        reason.push_str("\nWorker stderr:\n");
        reason.push_str(stderr);
    }
    if !stray_stdout.is_empty() {
        reason.push_str("\nWorker stdout:\n");
        reason.push_str(stray_stdout);
    }

    let tiers: Vec<Tier> = if directives.tiers.is_empty() {
        vec![Tier::Tier0]
    } else {
        directives.tiers.iter().copied().collect()
    };

    let outcomes: List<TestOutcome> = tiers
        .into_iter()
        .map(|tier| TestOutcome::Fail {
            tier,
            reason: reason.clone().into(),
            expected: Some("Normal test completion".into()),
            actual: Some(status_desc.clone().into()),
            duration,
        })
        .collect();

    TestResult {
        directives: directives.clone(),
        outcomes,
        total_duration: duration,
    }
}

fn timeout_result(
    directives: &TestDirectives,
    timeout_ms: u64,
    stderr: &str,
    stray_stdout: &str,
    duration: Duration,
) -> TestResult {
    let mut reason = format!(
        "Worker process timed out after {}ms while executing {} (process group killed)",
        timeout_ms, directives.source_path
    );
    if !stderr.is_empty() {
        reason.push_str("\nWorker stderr:\n");
        reason.push_str(stderr);
    }
    if !stray_stdout.is_empty() {
        reason.push_str("\nWorker stdout:\n");
        reason.push_str(stray_stdout);
    }

    let tiers: Vec<Tier> = if directives.tiers.is_empty() {
        vec![Tier::Tier0]
    } else {
        directives.tiers.iter().copied().collect()
    };

    let outcomes: List<TestOutcome> = tiers
        .into_iter()
        .map(|tier| TestOutcome::Fail {
            tier,
            reason: reason.clone().into(),
            expected: Some("Completion within timeout".into()),
            actual: Some("timeout".into()),
            duration,
        })
        .collect();

    TestResult {
        directives: directives.clone(),
        outcomes,
        total_duration: duration,
    }
}

/// Execute a batch of specs across an isolated pool of worker subprocesses.
pub async fn run_tests_in_workers(
    tests: List<TestDirectives>,
    pool_cfg: WorkerPoolConfig,
    stats: Arc<LiveStats>,
    progress_bar: Option<ProgressBar>,
) -> Result<(List<TestResult>, List<u32>), RunnerError> {
    let program = match pool_cfg.worker_program {
        Some(path) => path,
        None => std::env::current_exe()?,
    };
    let worker_args = Arc::new(pool_cfg.worker_args);
    let executor_config = Arc::new(pool_cfg.executor_config);
    let queue: Arc<AsyncMutex<VecDeque<TestDirectives>>> =
        Arc::new(AsyncMutex::new(tests.into_iter().collect()));
    let results: Arc<AsyncMutex<List<TestResult>>> = Arc::new(AsyncMutex::new(List::new()));
    let observed_pids: Arc<AsyncMutex<List<u32>>> = Arc::new(AsyncMutex::new(List::new()));

    let num_workers = pool_cfg.parallel.max(1);
    let mut handles = Vec::with_capacity(num_workers);

    for _ in 0..num_workers {
        let program = program.clone();
        let worker_args = worker_args.clone();
        let executor_config = executor_config.clone();
        let queue = queue.clone();
        let results = results.clone();
        let observed_pids = observed_pids.clone();
        let stats = stats.clone();
        let progress_bar = progress_bar.clone();
        let mode = pool_cfg.isolation;
        let max_rss = pool_cfg.max_worker_rss_bytes;
        let grace_ms = pool_cfg.timeout_grace_ms;
        let fail_fast = pool_cfg.fail_fast;
        let retry_count = pool_cfg.retry_count;

        handles.push(tokio::spawn(async move {
            let mut persistent_worker: Option<WorkerProcess> = None;

            loop {
                if stats.should_stop() {
                    break;
                }
                let directives = {
                    let mut q = queue.lock().await;
                    q.pop_front()
                };
                let Some(directives) = directives else {
                    break;
                };
                if stats.should_stop() {
                    break;
                }

                if std::env::var_os("VTEST_TRACE_SPEC").is_some() {
                    eprintln!("[vtest] START {}", directives.source_path);
                }
                inflight_note(&directives.source_path);

                let per_spec_fresh = mode == IsolationLevel::Process
                    || directives.isolation.as_deref() == Some("process");

                let mut attempt = 0;
                let final_result = loop {
                    let spec_start = Instant::now();
                    let call_result = if per_spec_fresh {
                        match WorkerProcess::spawn(&program, &worker_args) {
                            Ok(mut one_shot) => {
                                let out = one_shot
                                    .execute_spec(&directives, &executor_config, grace_ms)
                                    .await;
                                one_shot.shutdown().await;
                                out
                            }
                            Err(e) => WorkerCallOutcome::Crashed {
                                signal: None,
                                exit_code: None,
                                stderr: format!("Failed to spawn worker process: {e}"),
                                stray_stdout: String::new(),
                            },
                        }
                    } else {
                        if persistent_worker.is_none() {
                            match WorkerProcess::spawn(&program, &worker_args) {
                                Ok(w) => persistent_worker = Some(w),
                                Err(e) => {
                                    break crash_result(
                                        &directives,
                                        None,
                                        None,
                                        &format!("Failed to spawn worker process: {e}"),
                                        "",
                                        spec_start.elapsed(),
                                    );
                                }
                            }
                        }
                        let worker = persistent_worker.as_mut().expect("worker spawned above");
                        let out = worker
                            .execute_spec(&directives, &executor_config, grace_ms)
                            .await;
                        match &out {
                            WorkerCallOutcome::Response(resp) => {
                                if let Some(rss) = resp.rss_bytes {
                                    if max_rss > 0 && rss > max_rss {
                                        if let Some(old) = persistent_worker.take() {
                                            old.shutdown().await;
                                        }
                                    }
                                }
                            }
                            WorkerCallOutcome::Crashed { .. }
                            | WorkerCallOutcome::TimedOut { .. } => {
                                // Drop dead/killed worker so the next spec respawns cleanly.
                                persistent_worker = None;
                            }
                        }
                        out
                    };

                    let spec_result = match call_result {
                        WorkerCallOutcome::Response(resp) => {
                            observed_pids.lock().await.push(resp.worker_pid);
                            resp.result
                        }
                        WorkerCallOutcome::Crashed {
                            signal,
                            exit_code,
                            stderr,
                            stray_stdout,
                        } => crash_result(
                            &directives,
                            signal,
                            exit_code,
                            &stderr,
                            &stray_stdout,
                            spec_start.elapsed(),
                        ),
                        WorkerCallOutcome::TimedOut {
                            timeout_ms,
                            stderr,
                            stray_stdout,
                        } => timeout_result(
                            &directives,
                            timeout_ms,
                            &stderr,
                            &stray_stdout,
                            spec_start.elapsed(),
                        ),
                    };

                    if spec_result.all_pass() || attempt >= retry_count {
                        break spec_result;
                    }
                    attempt += 1;
                };

                stats.record(&final_result);
                if let Some(ref pb) = progress_bar {
                    let passed = stats.passed.load(std::sync::atomic::Ordering::SeqCst);
                    let failed = stats.failed.load(std::sync::atomic::Ordering::SeqCst);
                    pb.set_message(format!("{passed} passed, {failed} failed"));
                    pb.inc(1);
                }
                if fail_fast && !final_result.all_pass() {
                    stats.stop();
                }

                results.lock().await.push(final_result);
            }

            if let Some(w) = persistent_worker {
                w.shutdown().await;
            }
        }));
    }

    for handle in handles {
        let _ = handle.await;
    }

    let final_results = Arc::try_unwrap(results)
        .expect("all worker tasks joined")
        .into_inner();
    let final_pids = Arc::try_unwrap(observed_pids)
        .expect("all worker tasks joined")
        .into_inner();
    Ok((final_results, final_pids))
}
