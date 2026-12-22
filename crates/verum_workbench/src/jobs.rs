//! Bounded, cancellable child execution. No shell, and no compiler in the UI host.
use crate::workspace::{SOURCE_LIMIT, digest, private_dir};
use crate::execution::{ExecutionPlan, OperationKind};
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    io::Write,
    path::PathBuf,
    process::Stdio,
    sync::Arc,
    time::{Duration, Instant},
};
use tokio::{
    io::{AsyncRead, AsyncReadExt, AsyncWriteExt},
    process::Command,
    sync::{Mutex, watch},
};
use verum_common::{List, Set, Text};
use verum_common::runtime_diagnostics::RuntimeReport;
use verum_source_proof::{
    RECEIPT_JSON_NESTING_LIMIT, SourceOutcome, SourceReport, SourceRequest, WORKER_LIMITS,
    decode_bounded_json,
};

mod check;

const OUTPUT_LIMIT: usize = 256 * 1024;
// Includes the structured proof and escaped raw worker output in a receipt.
const RECEIPT_LIMIT: u64 = 4 * WORKER_LIMITS.process.output_bytes;
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TestCaseOutcome {
    pub name: Text,
    pub status: Text,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub duration_ms: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub message: Option<Text>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct TestRunSummary {
    pub passed: usize,
    pub failed: usize,
    pub skipped: usize,
    pub total: usize,
    #[serde(default, skip_serializing_if = "List::is_empty")]
    pub cases: List<TestCaseOutcome>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Receipt {
    pub id: Text,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub agent: Option<crate::agent_runtime::ReviewOrigin>,
    #[serde(flatten)]
    pub plan: ExecutionPlan,
    pub status: Text,
    pub stdout: Text,
    pub stderr: Text,
    /// Exact sibling filename passed to check. Never infer it from child output.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub check_snapshot: Option<Text>,
    /// Structured, source-bound diagnostics for completed language-service checks.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub check_diagnostics: Option<Value>,
    pub exit_code: Option<i32>,
    pub elapsed_ms: u64,
    pub proof: Option<Value>,
    // Local provenance, never accepted from a receipt on disk.
    #[serde(skip_deserializing, skip_serializing_if = "Option::is_none")]
    pub saved_requires: Option<bool>,
    // A compact projection from a live, validated worker response. A
    // persisted file cannot supply a diagnostic or a counterexample.
    #[serde(skip_deserializing, skip_serializing_if = "Option::is_none")]
    pub input_diagnostic: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub test_summary: Option<TestRunSummary>,
    #[serde(default)]
    pub runtime: Option<RuntimeReport>,
    #[serde(default)]
    pub runtime_error: Option<Text>,
    pub evidence_path: PathBuf,
    pub started_unix_ms: u64,
    pub termination: Text,
    #[serde(default)]
    pub version: u64,
}
pub struct Job {
    pub receipt: Arc<Mutex<Receipt>>,
    cancel: watch::Sender<bool>,
    /// Signals `true` once the job reaches a terminal state and its receipt
    /// has been updated and persisted (eliminates sleep-loop polling).
    done: watch::Sender<bool>,
}
/// Returns `true` when `path` names the default Verum CLI executable (`verum`
/// or `verum.exe`). Custom wrapper scripts and test fixtures (e.g.
/// `/usr/bin/false`, `/usr/bin/true`, `fixture`) return `false` and continue
/// to run via the subprocess path so test contracts remain intact (T5585).
pub(crate) fn is_default_verum_executable(path: &std::path::Path) -> bool {
    path.file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|name| name == "verum" || name.eq_ignore_ascii_case("verum.exe"))
}

pub struct Jobs {
    pub jobs: List<Job>,
    pub verum: PathBuf,
    pub proof: PathBuf,
    pub root: PathBuf,
    pub events: Option<Arc<crate::events::EventHub>>,
}
impl Jobs {
    pub fn restore(&mut self) -> Result<()> {
        let root = private_dir(&self.root, &[".verum-studio", "runs"])?;
        let mut receipts = List::new();
        for entry in std::fs::read_dir(root)? {
            let entry = entry?;
            if !entry.file_type()?.is_dir() {
                continue;
            }
            let path = entry.path().join("receipt.json");
            let Ok(meta) = std::fs::symlink_metadata(&path) else {
                continue;
            };
            if !meta.is_file() || meta.file_type().is_symlink() || meta.len() > RECEIPT_LIMIT {
                continue;
            }
            let raw_receipt = std::fs::read(path)?;
            let Ok(mut receipt) = decode_bounded_json::<Receipt>(
                &raw_receipt,
                RECEIPT_LIMIT as usize,
                RECEIPT_JSON_NESTING_LIMIT,
            ) else {
                continue;
            };
            if entry.file_name().to_str() != Some(receipt.id.as_str()) {
                continue;
            }
            let Ok(source) = std::fs::read(entry.path().join("source.vr")) else {
                continue;
            };
            if source.len() > SOURCE_LIMIT || digest(&source) != receipt.plan.source_hash {
                continue;
            }
            receipt.evidence_path = entry.path();
            receipt.check_diagnostics = receipt.check_diagnostics.take().and_then(|saved| {
                check::restore(saved, &self.root, &receipt.plan, &receipt.status, receipt.exit_code)
            });
            if receipt.status == "running" {
                receipt.status = "inconclusive".into();
                receipt.termination = "Studio stopped before receiving a terminal result".into();
            }
            if receipt.plan.kind == OperationKind::Proof
                && (receipt.status == "succeeded" || (receipt.plan.check_requires == Some(true) && receipt.proof.is_some()))
            {
                let valid = (|| {
                    let request = SourceRequest {
                        profile: receipt.plan.proof_profile?.as_str().into(),
                        source: std::str::from_utf8(&source).ok()?.into(),
                        declaration: receipt.plan.declaration.as_ref()?.to_string(),
                    };
                    let requested = receipt.plan.check_requires == Some(true);
                    let retained = receipt.proof.as_ref()?;
                    let proof_bytes = serde_json::to_vec(retained).ok()?;
                    let (proof, outcome) = SourceReport::decode_for_mode(&proof_bytes, &request, requested).ok()?;
                    if requested && (receipt.exit_code != Some(0)
                        || serde_json::to_vec(&proof).ok()?.as_slice() != receipt.stdout.as_bytes())
                    {
                        return None;
                    }
                    (proof_status(&proof, outcome) == receipt.status.as_str()).then_some(())
                })().is_some();
                if !valid {
                    receipt.status = "inconclusive".into();
                    receipt.proof = None;
                    receipt.termination = "Retained proof evidence does not match this request and checker version".into();
                } else if receipt.plan.check_requires == Some(true) {
                    // A file on disk cannot attest to native execution. Do not
                    // launch processes during restore or present it as fresh.
                    receipt.saved_requires = Some(true);
                    receipt.input_diagnostic = Some(json!({"status":"saved","next_action":"recheck_inputs"}));
                    receipt.status = "inconclusive".into();
                    receipt.termination = "Saved proof result. Run the input check again for this source revision.".into();
                    receipt.version = receipt.version.saturating_add(1);
                }
            }
            load_runtime_report(&mut receipt);
            receipts.push(receipt);
        }
        receipts.sort_by_key(|r| r.started_unix_ms);
        for receipt in receipts
            .into_iter()
            .rev()
            .take(126)
            .collect::<List<_>>()
            .into_iter()
            .rev()
        {
            let (cancel, _) = watch::channel(false);
            let (done, _) = watch::channel(true);
            self.jobs.push(Job {
                receipt: Arc::new(Mutex::new(receipt)),
                cancel,
                done,
            });
        }
        Ok(())
    }
    pub fn plan(&self, params: &Value) -> Result<ExecutionPlan> {
        ExecutionPlan::parse(params, &self.verum, &self.proof)
    }
    pub fn start(&mut self, params: &Value, source_path: PathBuf) -> Result<Value> {
        self.start_inner(params, source_path, None, None)
    }
    pub fn start_with_language(
        &mut self,
        params: &Value,
        source_path: PathBuf,
        language: Option<crate::language::Language>,
    ) -> Result<Value> {
        self.start_inner(params, source_path, None, language)
    }
    pub(crate) fn start_owned_with_language(
        &mut self,
        params: &Value,
        source_path: PathBuf,
        owner: &crate::agent_runtime::Scope,
        language: Option<crate::language::Language>,
    ) -> Result<Value> {
        owner.admit(|| self.start_inner(params, source_path, Some(owner.clone()), language))
    }
    fn start_inner(
        &mut self,
        params: &Value,
        source_path: PathBuf,
        owner: Option<crate::agent_runtime::Scope>,
        language: Option<crate::language::Language>,
    ) -> Result<Value> {
        let agent = owner.as_ref().map(crate::agent_runtime::Scope::review_origin).transpose()?;
        let plan = self.plan(params)?;
        let source = if plan.kind == OperationKind::Test {
            params.get("source").and_then(Value::as_str).unwrap_or("")
        } else {
            params["source"].as_str().context("Expected source")?
        };
        let timeout = plan.timeout_ms;
        if self.jobs.len() == 128 {
            let index = self
                .jobs
                .iter()
                .position(|j| j.receipt.try_lock().is_ok_and(|r| r.status != "running"))
                .context("Too many active runs")?;
            self.jobs.remove(index);
        }
        let id: Text = uuid::Uuid::new_v4().to_string().into();
        let evidence_path = private_dir(&self.root, &[".verum-studio", "runs", &id])?;
        std::fs::write(evidence_path.join("source.vr"), source)?;
        if plan.kind == OperationKind::Check && is_default_verum_executable(&plan.executable)
            && let Some(language) = language
        {
            let source_text = Text::from(source);
            let source_mode = plan.source_mode.unwrap_or_default();
            let receipt = Arc::new(Mutex::new(Receipt {
                id: id.clone(),
                agent,
                plan,
                status: "running".into(),
                stdout: Text::new(),
                stderr: Text::new(),
                check_snapshot: None,
                check_diagnostics: None,
                exit_code: None,
                elapsed_ms: 0,
                proof: None,
                saved_requires: None,
                input_diagnostic: None,
                test_summary: None,
                runtime: None,
                runtime_error: None,
                evidence_path,
                started_unix_ms: std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)?
                    .as_millis() as u64,
                termination: Text::new(),
                version: 0,
            }));
            let (cancel, receiver) = watch::channel(false);
            let (done, _) = watch::channel(false);
            let done_signal = done.clone();
            let events = self.events.clone();
            if let Some(hub) = &events {
                hub.emit_operation_updated(&id, "running");
            }
            self.jobs.push(Job {
                receipt: receipt.clone(),
                cancel,
                done,
            });
            tokio::spawn(async move {
                let _finish_guard = FinishSignal(done_signal);
                {
                    let record = receipt.lock().await;
                    let _ = persist(&record);
                }
                execute_in_process_check(
                    language,
                    source_path,
                    source_text,
                    source_mode,
                    receipt,
                    receiver,
                    owner,
                    Duration::from_millis(timeout),
                    events,
                )
                .await;
            });
            return Ok(json!({"id":id}));
        }
        let mut command = Command::new(&plan.executable);
        command
            .current_dir(&self.root)
            .env("NO_COLOR", "1")
            .env("CLICOLOR", "0")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true);
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.as_std_mut().process_group(0);
        }
        let proof_request = if plan.kind == OperationKind::Proof {
            Some(SourceRequest {
                profile: plan.proof_profile.expect("validated proof profile").as_str().into(),
                source: source.into(),
                declaration: plan.declaration.as_ref().expect("validated declaration").to_string(),
            })
        } else { None };
        let (input, snapshot) = if let Some(request) = &proof_request {
            command.arg(if plan.check_requires == Some(true) { "--check-requires" } else { "--worker" });
            (Some(List::from(serde_json::to_vec(request)?)), None)
        } else if plan.kind == OperationKind::Run {
            command.args(["run", "--interp"]);
            if let Some(flag) = plan.permissions.and_then(|policy| policy.cli_flag()) {
                command.arg(flag);
            }
            if plan.runtime_diagnostics == Some(true) {
                command.arg("--runtime-report").arg(evidence_path.join("runtime.json"))
                    .arg("--runtime-run-id").arg(id.as_str());
            }
            command.arg("--stdin-filepath").arg(&source_path).arg("-");
            command.arg("--stdin-mode").arg(plan.source_mode.unwrap_or_default().as_str());
            (Some(source.as_bytes().iter().copied().collect()), None)
        } else if plan.kind == OperationKind::Test {
            command.args(["test", "--interp", "--format", "json"]);
            if let Some(filter) = plan.test_filter.as_deref() {
                command.arg("--filter").arg(filter);
            }
            (None, None)
        } else {
            let mut snapshot = tempfile::Builder::new()
                .prefix(".verum-workbench-")
                .suffix(".vr")
                .tempfile_in(source_path.parent().context("Source parent")?)?;
            snapshot.write_all(source.as_bytes())?;
            command.arg("check").arg(snapshot.path());
            if plan.source_mode == Some(verum_common::source_mode::SourceMode::Script) {
                command.arg("--script");
            }
            (None, Some(snapshot))
        };
        let child = command
            .spawn()
            .with_context(|| format!("Start {}", plan.executable.display()))?;
        let receipt = Arc::new(Mutex::new(Receipt {
            id: id.clone(),
            agent,
            plan,
            status: "running".into(),
            stdout: Text::new(),
            stderr: Text::new(),
            check_diagnostics: None,
            check_snapshot: snapshot.as_ref()
                .and_then(|file| file.path().file_name()?.to_str())
                .map(Text::from),
            exit_code: None,
            elapsed_ms: 0,
            proof: None,
            saved_requires: None,
            input_diagnostic: None,
            test_summary: None,
            runtime: None,
            runtime_error: None,
            evidence_path,
            started_unix_ms: std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)?
                .as_millis() as u64,
            termination: Text::new(),
            version: 0,
        }));
        let (cancel, receiver) = watch::channel(false);
        let (done, _) = watch::channel(false);
        let done_signal = done.clone();
        let events = self.events.clone();
        if let Some(hub) = &events {
            hub.emit_operation_updated(&id, "running");
        }
        self.jobs.push(Job {
            receipt: receipt.clone(),
            cancel,
            done,
        });
        tokio::spawn(async move {
            let _finish_guard = FinishSignal(done_signal);
            {
                let record = receipt.lock().await;
                let _ = persist(&record);
            }
            execute(
                child,
                input,
                proof_request,
                receipt,
                receiver,
                owner,
                Duration::from_millis(timeout),
                events,
            )
            .await;
            drop(snapshot);
        });
        Ok(json!({"id":id}))
    }
    pub async fn list(&self) -> Value {
        self.changes(&Value::Null, false).await
    }
    pub async fn changes(&self, known: &Value, include_removed: bool) -> Value {
        let mut values = List::new();
        // Membership and versions must describe the same locked history. A
        // running job can outlive hundreds of newer, already retired jobs.
        let mut missing = Set::new();
        if include_removed && let Some(versions) = known.as_object() {
            for key in versions.keys() {
                missing.insert(Text::from(key.as_str()));
            }
        }
        for job in &self.jobs {
            let receipt = job.receipt.lock().await;
            missing.remove(&receipt.id);
            if known.get(receipt.id.as_str()).and_then(Value::as_u64) != Some(receipt.version) {
                values.push(receipt.clone());
            }
        }
        if include_removed {
            let mut removed: List<_> = missing.into_iter().collect();
            removed.sort_unstable();
            return json!({"changes": values, "removed": removed});
        }
        json!(values)
    }
    pub async fn read(&self, id: &Value) -> Option<Receipt> {
        for job in &self.jobs {
            let receipt = job.receipt.lock().await;
            if id.as_str() == Some(receipt.id.as_str()) {
                return Some(receipt.clone());
            }
        }
        None
    }
    /// Subscribe to terminal-state notification for a running or finished job.
    pub async fn subscribe_completion(&self, id: &Value) -> Option<watch::Receiver<bool>> {
        for job in &self.jobs {
            if id.as_str() == Some(job.receipt.lock().await.id.as_str()) {
                return Some(job.done.subscribe());
            }
        }
        None
    }
    pub async fn cancel(&self, id: &str) -> Result<Value> {
        for job in &self.jobs {
            if job.receipt.lock().await.id.as_str() == id {
                let _ = job.cancel.send(true);
                if let Some(hub) = &self.events {
                    hub.emit_operation_updated(id, "cancelling");
                }
                return Ok(json!({"cancelled":true}));
            }
        }
        anyhow::bail!("Unknown operation")
    }
}
async fn capture(
    mut stream: impl AsyncRead + Unpin,
    receipt: Arc<Mutex<Receipt>>,
    stderr: bool,
    events: Option<Arc<crate::events::EventHub>>,
) -> Result<()> {
    let artifact = !stderr && receipt.lock().await.plan.kind == OperationKind::Proof;
    let limit = if artifact { WORKER_LIMITS.process.output_bytes as usize } else { OUTPUT_LIMIT };
    let mut bytes = List::<u8>::new();
    let mut chunk = [0u8; 4096];
    loop {
        let n = stream.read(&mut chunk).await?;
        if n == 0 {
            break;
        }
        if bytes.len() + n > limit {
            return Err(OutputBudget.into());
        }
        bytes.extend_from_slice(&chunk[..n]);
        // A proof report is one JSON artifact, not a text stream. Publish it
        // once instead of repeatedly copying a growing multi-megabyte document.
        if artifact { continue; }
        let text = Text::from_utf8_lossy(&bytes);
        let mut record = receipt.lock().await;
        if stderr {
            record.stderr = text;
        } else {
            record.stdout = text;
        }
        record.version += 1;
        let id = record.id.clone();
        let status = record.status.clone();
        drop(record);
        if let Some(hub) = &events {
            hub.emit_operation_updated(&id, &status);
        }
    }
    if artifact {
        let mut record = receipt.lock().await;
        record.stdout = Text::from_utf8_lossy(&bytes);
        record.version += 1;
        let id = record.id.clone();
        let status = record.status.clone();
        drop(record);
        if let Some(hub) = &events {
            hub.emit_operation_updated(&id, &status);
        }
    }
    Ok(())
}
fn truncate_output_to_budget(input: &str) -> Text {
    if input.len() <= OUTPUT_LIMIT {
        return Text::from(input);
    }
    let mut end = OUTPUT_LIMIT;
    while end > 0 && !input.is_char_boundary(end) {
        end -= 1;
    }
    Text::from(&input[..end])
}

async fn execute_in_process_check(
    language: crate::language::Language,
    source_path: PathBuf,
    source_text: Text,
    source_mode: verum_common::source_mode::SourceMode,
    receipt: Arc<Mutex<Receipt>>,
    mut cancel: watch::Receiver<bool>,
    owner: Option<crate::agent_runtime::Scope>,
    timeout: Duration,
    events: Option<Arc<crate::events::EventHub>>,
) {
    let started = Instant::now();
    let owner_ended = async {
        match &owner {
            Some(owner) => owner.cancelled().await,
            None => std::future::pending().await,
        }
    };
    let uri = tower_lsp::lsp_types::Url::from_file_path(&source_path).ok();
    let hash = receipt.lock().await.plan.source_hash.clone();
    let mut diagnostics = None;
    let (state, exit, stdout, stderr, reason) = tokio::select! {
        biased;
        reason = owner_ended => (
            "cancelled",
            None,
            Text::new(),
            Text::new(),
            Text::from(reason.reason()),
        ),
        _ = cancel.changed() => (
            "cancelled",
            None,
            Text::new(),
            Text::new(),
            Text::from("Cancelled by user"),
        ),
        result = language.check_snapshot(source_path, source_text, source_mode, timeout) => match result {
            Ok(mut snapshot) => {
                diagnostics = uri.as_ref().and_then(|uri| {
                    check::project(&mut snapshot, uri, &hash, source_mode)
                });
                let ok = snapshot["ok"].as_bool().unwrap_or(false);
                let error_count = snapshot["error_count"].as_u64().unwrap_or(0);
                let warning_count = snapshot["warning_count"].as_u64().unwrap_or(0);
                let out = truncate_output_to_budget(snapshot["stdout"].as_str().unwrap_or(""));
                let err = truncate_output_to_budget(snapshot["stderr"].as_str().unwrap_or(""));
                if diagnostics.is_none() {
                    ("inconclusive", None, Text::new(), Text::new(),
                        Text::from("Check snapshot does not match this source, mode or schema. Run the check again."))
                } else if ok {
                    (
                        "succeeded",
                        Some(0),
                        out,
                        err,
                        Text::from(format!(
                            "Checked in-process (0 errors, {warning_count} warnings)"
                        )),
                    )
                } else {
                    (
                        "failed",
                        Some(1),
                        out,
                        err,
                        Text::from(format!(
                            "Check failed in-process ({error_count} errors, {warning_count} warnings)"
                        )),
                    )
                }
            }
            Err(error) => {
                let msg = error.to_string();
                let (st, reason) = if msg.contains("timed out") {
                    ("exhausted", Text::from("Wall-time budget exceeded"))
                } else {
                    ("inconclusive", Text::from(msg.clone()))
                };
                (st, None, Text::new(), truncate_output_to_budget(&msg), reason)
            }
        },
        _ = tokio::time::sleep(timeout) => (
            "exhausted",
            None,
            Text::new(),
            Text::new(),
            Text::from("Wall-time budget exceeded"),
        ),
    };
    let mut record = receipt.lock().await;
    record.status = state.into();
    record.exit_code = exit;
    record.check_diagnostics = diagnostics;
    record.stdout = stdout;
    record.stderr = stderr;
    record.elapsed_ms = started.elapsed().as_millis() as u64;
    record.termination = reason;
    record.version += 1;
    if record.plan.kind == OperationKind::Test {
        record.test_summary = parse_test_run_summary(record.stdout.as_str());
    }
    if let Err(error) = persist(&record) {
        record
            .stderr
            .push_str(&format!("\nCould not retain receipt: {error}"));
    }
    if let Some(hub) = &events {
        hub.emit_operation_updated(&record.id, &record.status);
    }
}

async fn execute(
    mut child: tokio::process::Child,
    input: Option<List<u8>>,
    proof_request: Option<SourceRequest>,
    receipt: Arc<Mutex<Receipt>>,
    mut cancel: watch::Receiver<bool>,
    owner: Option<crate::agent_runtime::Scope>,
    timeout: Duration,
    events: Option<Arc<crate::events::EventHub>>,
) {
    let group = ProcessGroup(child.id());
    let started = Instant::now();
    let mut stdin = child.stdin.take().expect("piped stdin");
    let stdout = child.stdout.take().expect("piped stdout");
    let stderr = child.stderr.take().expect("piped stderr");
    let out_record = receipt.clone();
    let err_record = receipt.clone();
    let out_events = events.clone();
    let err_events = events.clone();
    let io = async {
        let write = async {
            if let Some(input) = input {
                stdin.write_all(&input).await?;
            }
            drop(stdin);
            Ok::<_, anyhow::Error>(())
        };
        tokio::try_join!(
            write,
            capture(stdout, out_record, false, out_events),
            capture(stderr, err_record, true, err_events)
        )?;
        Ok::<_, anyhow::Error>(())
    };
    let work = async {
        let (status, ()) =
            tokio::try_join!(async { Ok::<_, anyhow::Error>(child.wait().await?) }, io)?;
        Ok::<_, anyhow::Error>(status)
    };
    let proof_job = receipt.lock().await.plan.kind == OperationKind::Proof;
    let owner_ended = async {
        match &owner {
            Some(owner) => owner.cancelled().await,
            None => std::future::pending().await,
        }
    };
    let (state, exit, reason) = tokio::select! {
        biased;
        reason = owner_ended => ("cancelled",None,Text::from(reason.reason())),
        _ = cancel.changed() => ("cancelled",None,Text::from("Cancelled by user")),
        result = work => match result { Ok(s) => (process_status(s,proof_job), s.code(),Text::from(format!("Process {s}"))), Err(e) => (if e.is::<OutputBudget>() {"exhausted"} else {"inconclusive"},None,Text::from(e.to_string())) },
        _ = tokio::time::sleep(timeout) => ("exhausted",None,Text::from("Wall-time budget exceeded")),
    };
    drop(group);
    let _ = child.kill().await;
    let _ = child.wait().await;
    let mut record = receipt.lock().await;
    record.status = state.into();
    record.exit_code = exit;
    record.elapsed_ms = started.elapsed().as_millis() as u64;
    record.termination = reason;
    record.version += 1;
    load_runtime_report(&mut record);
    if record.plan.kind == OperationKind::Proof && state == "succeeded" {
        let validated = SourceReport::decode_for_mode(
            record.stdout.as_bytes(),
            proof_request.as_ref().expect("proof request retained"),
            record.plan.check_requires == Some(true),
        );
        match validated {
            Ok((proof, outcome)) => {
                record.status = proof_status(&proof, outcome).into();
                if record.plan.check_requires == Some(true) {
                    record.input_diagnostic = Some(input_diagnostic(&proof));
                }
                record.proof = Some(serde_json::to_value(proof).expect("serializable source report"));
            }
            Err(message) => {
                record.status = "inconclusive".into();
                record.stderr.push_str(&format!("\n{message}"));
            }
        }
    }
    if record.plan.check_requires == Some(true) && record.input_diagnostic.is_none()
        && record.status != "cancelled"
    {
        let exhausted = record.status == "exhausted";
        record.input_diagnostic = Some(json!({
            "status":if exhausted { "limit" } else { "inconclusive" },
            "reason":record.termination,
            "next_action":if exhausted { "decompose_contract" } else { "verify_worker" },
        }));
    }
    if record.plan.kind == OperationKind::Test {
        record.test_summary = parse_test_run_summary(record.stdout.as_str());
    }
    if let Err(error) = persist(&record) {
        record
            .stderr
            .push_str(&format!("\nCould not retain receipt: {error}"));
    }
    if let Some(hub) = &events {
        hub.emit_operation_updated(&record.id, &record.status);
    }
}
fn parse_test_run_summary(stdout: &str) -> Option<TestRunSummary> {
    let mut summary = TestRunSummary::default();
    let mut parsed_any = false;

    // 1. Try single JSON object or NDJSON lines emitted by `verum test --format json`.
    let try_value = |val: &Value, summary: &mut TestRunSummary| -> bool {
        let mut matched = false;
        if let Some(tests) = val.get("tests").and_then(Value::as_array) {
            for entry in tests.iter().take(256) {
                let name = entry
                    .get("name")
                    .and_then(Value::as_str)
                    .unwrap_or("unnamed");
                let status = entry
                    .get("status")
                    .or_else(|| entry.get("outcome"))
                    .and_then(Value::as_str)
                    .unwrap_or("unknown");
                match status {
                    "passed" | "ok" | "pass" => summary.passed += 1,
                    "failed" | "fail" | "error" => summary.failed += 1,
                    "skipped" | "ignored" | "skip" => summary.skipped += 1,
                    _ => {}
                }
                summary.cases.push(TestCaseOutcome {
                    name: name.into(),
                    status: status.into(),
                    duration_ms: entry.get("duration_ms").and_then(Value::as_u64),
                    message: entry
                        .get("message")
                        .or_else(|| entry.get("error"))
                        .and_then(Value::as_str)
                        .map(Text::from),
                });
            }
            matched = true;
        } else if let Some(kind) = val.get("type").or_else(|| val.get("event")).and_then(Value::as_str) {
            if matches!(kind, "test" | "case" | "result")
                && let Some(name) = val.get("name").and_then(Value::as_str)
            {
                let status = val
                    .get("status")
                    .or_else(|| val.get("outcome"))
                    .and_then(Value::as_str)
                    .unwrap_or("unknown");
                match status {
                    "passed" | "ok" | "pass" => summary.passed += 1,
                    "failed" | "fail" | "error" => summary.failed += 1,
                    "skipped" | "ignored" | "skip" => summary.skipped += 1,
                    _ => {}
                }
                if summary.cases.len() < 256 {
                    summary.cases.push(TestCaseOutcome {
                        name: name.into(),
                        status: status.into(),
                        duration_ms: val.get("duration_ms").and_then(Value::as_u64),
                        message: val
                            .get("message")
                            .or_else(|| val.get("error"))
                            .and_then(Value::as_str)
                            .map(Text::from),
                    });
                }
                matched = true;
            }
        }
        if let Some(s) = val.get("summary").and_then(Value::as_object) {
            if let Some(p) = s.get("passed").and_then(Value::as_u64) {
                summary.passed = p as usize;
                matched = true;
            }
            if let Some(f) = s.get("failed").and_then(Value::as_u64) {
                summary.failed = f as usize;
                matched = true;
            }
            if let Some(sk) = s.get("skipped").or_else(|| s.get("ignored")).and_then(Value::as_u64) {
                summary.skipped = sk as usize;
                matched = true;
            }
        }
        matched
    };

    if let Ok(val) = serde_json::from_str::<Value>(stdout.trim()) {
        parsed_any |= try_value(&val, &mut summary);
    } else {
        for line in stdout.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with('{') && trimmed.ends_with('}')
                && let Ok(val) = serde_json::from_str::<Value>(trimmed)
            {
                parsed_any |= try_value(&val, &mut summary);
            }
        }
    }
    if !parsed_any {
        return None;
    }
    summary.total = summary.passed + summary.failed + summary.skipped;
    Some(summary)
}

fn load_runtime_report(receipt: &mut Receipt) {
    receipt.runtime = None;
    receipt.runtime_error = None;
    if receipt.plan.kind != OperationKind::Run || receipt.plan.runtime_diagnostics != Some(true) {
        return;
    }
    match crate::runtime_diagnostics::read_report(
        &receipt.evidence_path.join("runtime.json"), &receipt.id, &receipt.plan.source_hash,
    ) {
        Ok(report) => receipt.runtime = Some(report),
        Err(error) => receipt.runtime_error = Some(error.to_string().into()),
    }
}
fn input_diagnostic(report: &SourceReport) -> Value {
    use verum_source_proof::finite::{ObligationKind, reachability::Outcome};
    let span = report.diagnostic_span.as_ref().or(report.source.span.as_ref());
    if let Some(example) = &report.counterexample {
        let call = example.obligation.kind != ObligationKind::FunctionContract;
        return json!({
            "status":"counterexample", "span":span, "owner":example.obligation.owner.declaration,
            "callee":example.obligation.callee.as_ref().map(|c| c.declaration.as_str()),
            "kind":example.obligation.kind, "arguments":example.arguments,
            "next_action":if call { "guard_call" } else { "reproduce_input" },
        });
    }
    let diagnostic = match report.implementation.as_ref().and_then(|i| i.requires_evidence.as_ref()) {
        Some(Outcome::Empty { .. }) => return json!({
            "status":"empty", "span":span, "contract":"verified", "next_action":"review_preconditions",
        }),
        Some(Outcome::Inhabited { .. }) => return json!({"status":"inhabited","contract":"verified"}),
        Some(Outcome::Unconditional) => return json!({"status":"unconditional","contract":"verified"}),
        Some(Outcome::Inconclusive { diagnostic }) => Some(diagnostic),
        None => report.diagnostic.as_ref(),
    };
    let code = diagnostic.map(|d| d.code.as_str());
    let limited = matches!(code, Some("finite_case_limit" | "finite_reachability_limit" | "output_limit" | "byte_limit"))
        || report.native.as_ref().is_some_and(|native| native.outcome.tag() == "resource_exhausted");
    let (status, action) = match report.status.as_str() {
        _ if limited => ("limit", "decompose_contract"),
        "unsupported" => ("unsupported", "inspect_scope"),
        "rejected" => ("rejected", "inspect_rejection"),
        _ => ("inconclusive", "verify_worker"),
    };
    json!({"status":status,"code":code,"span":span,"contract":report.status,
        "reason":diagnostic.map(|d| d.message.as_str()),"next_action":action})
}

// The operation requests both facts. The embedded report still records
// the implication as verified even if no input can satisfy its guard.
fn proof_status(report: &SourceReport, outcome: SourceOutcome) -> &'static str {
    use verum_source_proof::finite::reachability::Outcome;
    match outcome {
        SourceOutcome::Verified => match report.implementation.as_ref().and_then(|i| i.requires_evidence.as_ref()) {
            Some(Outcome::Empty { .. }) => "failed",
            Some(Outcome::Inconclusive { .. }) => "inconclusive",
            _ => "succeeded",
        },
        SourceOutcome::Rejected => "failed",
        SourceOutcome::Unsupported => "unsupported",
        SourceOutcome::Inconclusive | SourceOutcome::Unavailable => "inconclusive",
    }
}

fn process_status(status: std::process::ExitStatus, proof: bool) -> &'static str {
    if status.success() {
        return "succeeded";
    }
    if !proof {
        return "failed";
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if status.signal() == Some(libc::SIGXCPU) {
            return "exhausted";
        }
    }
    // A terminated checker has not rejected a theorem.
    "inconclusive"
}
#[derive(Debug)]
struct OutputBudget;
impl std::fmt::Display for OutputBudget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Output budget exceeded")
    }
}
impl std::error::Error for OutputBudget {}
fn persist(receipt: &Receipt) -> Result<()> {
    let mut file = tempfile::NamedTempFile::new_in(&receipt.evidence_path)?;
    serde_json::to_writer_pretty(file.as_file_mut(), receipt)?;
    file.as_file().sync_all()?;
    file.persist(receipt.evidence_path.join("receipt.json"))?;
    Ok(())
}
struct FinishSignal(watch::Sender<bool>);
impl Drop for FinishSignal {
    fn drop(&mut self) {
        let _ = self.0.send(true);
    }
}

pub(crate) struct ProcessGroup(pub(crate) Option<u32>);
impl Drop for ProcessGroup {
    fn drop(&mut self) {
        #[cfg(unix)]
        if let Some(pid) = self.0 {
            // SAFETY: the child was spawned into its own process group. This
            // signal addresses that group, not Studio or its caller's shell.
            unsafe {
                libc::kill(-(pid as i32), libc::SIGKILL);
            }
        }
    }
}
