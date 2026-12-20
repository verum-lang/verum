//! Verum Studio: one local operation service, with browser and provider adapters.
mod acp;
mod antigravity;
mod action_order;
pub mod agent_tools;
pub mod agent_runtime;
pub mod checkpoints;
pub mod codex;
pub mod debug;
pub mod events;
mod evidence;
mod handoffs;
pub mod execution;
pub mod inspect;
pub mod jobs;
pub mod language;
pub mod project_files;
pub mod project_git;
mod providers;
pub mod server;
pub mod runtime_diagnostics;
pub mod verify_gate;
pub mod workspace;

use anyhow::{Context, Result, bail, ensure};
use action_order::Step;
use serde_json::{Value, json};
use std::{path::PathBuf, sync::Arc};
use tokio::sync::Mutex;
use verum_common::{List, Set, Text};

pub(crate) fn data_home() -> Option<PathBuf> {
    std::env::var_os("VERUM_STUDIO_DATA_HOME").map(PathBuf::from).or_else(dirs::data_local_dir)
}

pub struct Config {
    pub workspace: PathBuf,
    pub verum: PathBuf,
    pub proof: PathBuf,
    pub codex: PathBuf,
    pub port: u16,
}
pub struct Studio {
    pub workspace: Mutex<workspace::Workspace>,
    pub jobs: Mutex<jobs::Jobs>,
    pub events: Arc<events::EventHub>,
    pub debugger: debug::DebugService,
    language: language::Language,
    handoffs: handoffs::Handoffs,
    agent: Mutex<Option<Arc<codex::Codex>>>,
    agy: Mutex<Option<Arc<acp::Acp>>>,
    agy_executable: PathBuf,
    pub config: Config,
}

enum Connection {
    Codex(Arc<codex::Codex>),
    Antigravity(Arc<acp::Acp>),
}

impl Connection {
    fn events(&self) -> Arc<Mutex<codex::Events>> {
        match self { Self::Codex(p) => p.events.clone(), Self::Antigravity(p) => p.events.clone() }
    }
}

#[derive(Debug)]
struct ReceiptUnavailable;

impl std::fmt::Display for ReceiptUnavailable {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        output.write_str("Operation receipt is unavailable")
    }
}

impl Studio {
    pub fn open(config: Config) -> Result<Self> {
        Self::open_with_library(config, None)
    }
    pub fn open_with_library(
        config: Config,
        library: Option<Arc<verum_lsp::library_metadata::LibraryMetadata>>,
    ) -> Result<Self> {
        Self::open_with_providers(config, library, PathBuf::from("agy"))
    }

    pub fn open_with_providers(
        mut config: Config,
        library: Option<Arc<verum_lsp::library_metadata::LibraryMetadata>>,
        mut agy_executable: PathBuf,
    ) -> Result<Self> {
        for executable in [&mut config.verum, &mut config.proof, &mut config.codex, &mut agy_executable] {
            if executable.is_relative() && executable.components().count() > 1 {
                *executable = std::env::current_dir()?.join(&*executable);
            }
        }
        let workspace = workspace::Workspace::open(&config.workspace)?;
        config.workspace = workspace.root.clone();
        let events = events::EventHub::watch(&workspace.root);
        let mut jobs = jobs::Jobs {
            jobs: List::new(),
            verum: config.verum.clone(),
            proof: config.proof.clone(),
            root: workspace.root.clone(),
            events: Some(events.clone()),
        };
        jobs.restore()?;
        Ok(Self {
            handoffs: handoffs::Handoffs::for_workspace(&config.workspace),
            language: language::Language::start_with_library_and_events(
                workspace.root.clone(),
                library,
                Some(config.verum.clone()),
                Some(events.clone()),
            )?,
            workspace: Mutex::new(workspace),
            jobs: Mutex::new(jobs),
            events,
            debugger: debug::DebugService::spawn(),
            agent: Mutex::new(None),
            agy: Mutex::new(None),
            agy_executable,
            config,
        })
    }
    async fn connection(&self, id: Option<uuid::Uuid>, journal_only: bool) -> Result<Connection> {
        if let Some(codex) = self.agent.lock().await.clone()
            && (journal_only || codex.connected())
            && (id.is_none() || id == Some(codex.events.lock().await.connection()))
        { return Ok(Connection::Codex(codex)); }
        if let Some(expected) = id
            && let Some(agent) = self.agy.lock().await.clone()
            && (journal_only || agent.connected()) && agent.events.lock().await.connection() == expected
        { return Ok(Connection::Antigravity(agent)); }
        bail!("Provider connection changed or disconnected; reconnect first")
    }

    async fn connection_events(&self, id: uuid::Uuid) -> Result<Arc<Mutex<codex::Events>>> {
        Ok(self.connection(Some(id), false).await?.events())
    }

    async fn connect_agent(&self, params:&Value) -> Result<Value> {
        let driver: providers::Driver = params.get("provider")
            .map(|value| serde_json::from_value(value.clone())).transpose().context("Unknown provider")?
            .unwrap_or_default();
        let (mut account, events) = match driver {
            providers::Driver::Codex => {
                let mut slot = self.agent.lock().await;
                if slot.as_ref().is_none_or(|p| !p.connected()) {
                    *slot = Some(Arc::new(codex::Codex::connect(&self.config.codex, &self.config.workspace).await?));
                }
                let provider = slot.as_ref().context("Codex unavailable")?;
                provider
                    .events
                    .lock()
                    .await
                    .attach_hub(self.events.clone(), "codex");
                (provider.request("account/read", json!({"refreshToken":false})).await?, provider.events.clone())
            }
            providers::Driver::Antigravity => {
                let mut slot = self.agy.lock().await;
                if slot.as_ref().is_none_or(|p| !p.connected()) {
                    *slot = Some(Arc::new(acp::Acp::connect(&self.agy_executable).await?));
                }
                let provider = slot.as_ref().context("Antigravity unavailable")?;
                provider
                    .events
                    .lock()
                    .await
                    .attach_hub(self.events.clone(), "antigravity");
                (provider.account().await?, provider.events.clone())
            }
        };
        account["connectionId"] = json!(events.lock().await.connection());
        account["provider"] = json!(driver);
        Ok(account)
    }

    pub async fn call(&self, method: &str, params: Value) -> Result<Value> {
        match method {
            "agent.providers" => Ok(self.provider_catalog().await),
            "agent.handoff.preview" => self.preview_handoff(params).await,
            "agent.handoff.send" => self.send_handoff(params).await,
            "agent.handoff.history" => self.handoff_history(params).await,
            "agent.handoff.list" => self.list_handoffs(params, None).await,
            "agent.tools" => Ok(agent_tools::catalog()),
            "agent.connect" => self.connect_agent(&params).await,
            "agent.login" | "agent.request" | "agent.events" | "agent.respond" | "agent.preview" => {
                let id = params.get("connectionId").map(|value| serde_json::from_value(value.clone())).transpose()
                    .context("Provider connection changed or has an invalid ID; reconnect first")?;
                let provider = self.connection(id, method == "agent.events").await?;
                if method == "agent.events" {
                    return Ok(provider.events().lock().await.read(params["after"].as_u64().unwrap_or(0), params["threadId"].as_str()));
                }
                match provider {
                    Connection::Antigravity(agy) => match method {
                        "agent.login" => agy.login().await,
                        "agent.request" => agy.request(field(&params,"method")?, &params["params"], params.get("role")).await,
                        _ => bail!("Antigravity text conversations have no Studio tool reviews"),
                    },
                    Connection::Codex(codex) => match method {
                        "agent.login" => codex.request("account/login/start", json!({"type":"chatgpt"})).await,
                        "agent.preview" => self.preview_execution(&codex,params).await,
                        "agent.respond" => self.respond(&codex,params).await,
                        _ => self.codex_request(&codex,params).await,
                    }
                }
            }
            _ => self.workspace_operation(method, params).await,
        }
    }

    async fn codex_request(&self, provider:&codex::Codex, params:Value) -> Result<Value> {
        let method = field(&params, "method")?;
        let mut args = params["params"].clone();
        ensure!(args.is_object(), "Agent params must be an object");
        ensure!(
            matches!(
                method,
                "thread/start"
                    | "turn/start"
                    | "turn/interrupt"
                    | "model/list"
                    | "account/read"
            ),
            "Unsupported agent operation"
        );
        if method == "thread/start" {
            let role: agent_tools::Role = params.get("role").map(|value| serde_json::from_value(value.clone()))
                .transpose().context("Expected author or reviewer role")?.unwrap_or_default();
            let instructions = match role {
                agent_tools::Role::Author => "You are the Verum Studio research assistant. Work only in Verum. Use verum_analyze for revision-bound diagnostics, declarations and context requirements from the same language service as the editor. Read the reported analysis_scope and library_metadata identity: captured dependency declarations and available release metadata inform open-document checks; unopened dependency bodies are not whole-program verification. Use verum_read and propose complete .vr edits through verum_propose for human review. Execute and check only through verum_run, verum_check and verum_proof. Never substitute Python, Rust, JavaScript, a shell, or another language for a Verum experiment. Never treat passing tests as a theorem or logical proof as runtime implementation correspondence. Cite source hashes and exact evidence, and preserve rejected/exhausted/inconclusive outcomes. Read files before proposing changes. Ask the user to select a file if no path is known. Tools require human approval.",
                agent_tools::Role::Reviewer => "Independently review Verum source and explicitly identified Studio receipts using only the available read tools. Check the source hash, analysis scope and proof outcome. Distinguish a verified theorem from implementation correspondence and a passing execution. Report reproducible findings and missing evidence. Request the relevant paths and receipt IDs from the user when needed.",
            };
            let model = args.get("model").cloned();
            args = json!({"cwd":self.config.workspace,"sandbox":"read-only","approvalPolicy":"untrusted",
                "baseInstructions":instructions,
                "dynamicTools":role.catalog()});
            if let Some(model) = model {
                args["model"] = model;
            }
            return provider.start_thread(role, args).await;
        }
        ensure!(params.get("role").is_none(), "Conversation role is fixed at creation");
        if matches!(method, "turn/start" | "turn/interrupt") {
            ensure!(provider.events.lock().await.role(field(&args, "threadId")?).is_some(), "Unknown or retired conversation");
        }
        if method == "turn/start" {
            // Client controls conversation input, not sandbox or execution policy.
            args = json!({"threadId":args["threadId"],"input":args["input"]});
        }
        if method == "turn/interrupt" {
            // Revoke local authority before waiting for a provider acknowledgement.
            provider.events.lock().await.end_turn(
                field(&args, "threadId")?, field(&args, "turnId")?, agent_runtime::End::Interrupted,
            )?;
        }
        provider.request(method, args).await
    }
    async fn preview_execution(&self, provider:&codex::Codex, mut params: Value) -> Result<Value> {
        if let Some(obj) = params.as_object_mut() { obj.remove("connectionId"); }
        #[derive(serde::Deserialize)]
        #[serde(rename_all = "camelCase", deny_unknown_fields)]
        struct Review {
            review_id: Text,
            thread_id: Text,
        }
        let review: Review = serde_json::from_value(params)?;
        let mut args = {
            let events = provider.events.lock().await;
            let request = events.pending_execution(&review.review_id, &review.thread_id)?;
            agent_tools::operation(request)?.1
        };
        let plan = self.execution_plan(&args).await?;
        // Resolution or interruption may have occurred while the planner waited.
        provider.events.lock().await.pending_execution(&review.review_id, &review.thread_id)?;
        Ok(json!({"plan": plan, "source": args["source"].take()}))
    }

    async fn execution_plan(&self, params: &Value) -> Result<execution::ExecutionPlan> {
        if params.get("kind").and_then(Value::as_str) != Some("test") {
            self.workspace.lock().await.path(field(params, "path")?)?;
        }
        self.jobs.lock().await.plan(params)
    }

    async fn respond(&self, provider:&codex::Codex, params: Value) -> Result<Value> {
        let thread = params["threadId"].as_str();
        let approved = params["result"]["approved"].as_bool() == Some(true);
        let gate_override = params["result"]["gateOverride"].as_bool() == Some(true);
        let (request, role, scope) = {
            let mut events = provider.events.lock().await;
            let (request, scope) = events.take_review(field(&params, "reviewId")?, thread)?;
            let role = thread.and_then(|id| events.role(id));
            if let Some(scope) = &scope {
                let tool = field(&request["params"], "tool")?;
                if !approved {
                    scope.record_action(tool, Step::Declined);
                } else if role.and_then(|role| role.review_kind(tool)).is_some() {
                    scope.record_action(tool, Step::Approved);
                }
            }
            (request, role, scope)
        };
        let _guard = scope.as_ref().map(agent_runtime::Scope::guard);
        let id = &request["id"];
        if request["method"] != "item/tool/call" {
            // No generic shell/permission escalation in a Verum-only research workspace.
            provider.send(json!({"id":id,"error":{"code":-32601,"message":"Studio exposes only reviewed Verum tools"}})).await?;
            return Ok(json!({"declined":true}));
        }
        let result = if !approved {
            Err(anyhow::anyhow!("User declined this operation"))
        } else if role.and_then(|role| role.review_kind(request["params"]["tool"].as_str()?)).is_none() {
            Err(anyhow::anyhow!("This conversation is not authorized to invoke the requested tool"))
        } else {
            let gate_block = if request["params"]["tool"].as_str() == Some("verum_propose") {
                if let Ok((_, args)) = agent_tools::operation(&request["params"])
                    && let (Some(path), Some(after)) =
                        (args["path"].as_str(), args["source"].as_str())
                    && path.ends_with(".vr")
                {
                    let before = self
                        .workspace
                        .lock()
                        .await
                        .read(path)
                        .ok()
                        .and_then(|val| val["source"].as_str().map(str::to_owned));
                    let verdict = verify_gate::verify_proposal(before.as_deref(), after);
                    if verdict.verdict == "block" {
                        if gate_override {
                            // Always run the honesty gate and record explicit overrides in the audit journal (T5603).
                            if let Some(scope) = &scope {
                                scope.record_action("verum_propose", Step::GateOverridden);
                            }
                            None
                        } else {
                            let codes: Vec<&str> = verdict
                                .findings
                                .iter()
                                .filter(|f| f.severity == verify_gate::GateSeverity::Block)
                                .map(|f| f.code.as_str())
                                .collect();
                            Some(format!(
                                "Verification gate blocked `{path}` ({}). Pass gateOverride: true after explicit review to override.",
                                codes.join(", ")
                            ))
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            };
            if let Some(reason) = gate_block {
                if let Some(scope) = &scope {
                    scope.record_action("verum_propose", Step::RefusedBeforeDispatch);
                }
                Err(anyhow::anyhow!(reason))
            } else {
                match &scope {
                    Some(scope) => self.tool_owned(&request["params"], Some(scope)).await,
                    None => Err(anyhow::anyhow!("Agent operation has no live turn owner")),
                }
            }
        };
        let (success, tool_result) = result.unwrap_or_else(|error| (false, json!({"error":error.to_string()})));
        let content = tool_result.to_string();
        // Keep the provider's wire ID reserved until its response is written.
        let mut events = provider.events.lock().await;
        if let Some(scope) = &scope
            && !events.finish_review(id, scope)
        {
            return Ok(json!({"delivered":false,"success":false,"cancelled":true,"tool_result":tool_result}));
        }
        provider.send(json!({"id":id,"result":{"success":success,"contentItems":[{"type":"inputText","text":content}]}})).await?;
        Ok(json!({"delivered":true,"success":success,"tool_result":tool_result}))
    }
    #[cfg(test)]
    async fn tool(&self, params: &Value) -> Result<Value> {
        Ok(self.tool_owned(params, None).await?.1)
    }
    async fn tool_owned(&self, params: &Value, owner: Option<&agent_runtime::Scope>) -> Result<(bool, Value)> {
        let tool = field(params, "tool")?;
        let (method, args) = agent_tools::operation(params).inspect_err(|_| {
            if let Some(owner) = owner { owner.record_action(tool, Step::RefusedBeforeDispatch); }
        })?;
        if let Some(owner) = owner {
            owner.admit(|| { owner.record_action(tool, Step::Dispatched); Ok(()) })
                .inspect_err(|_| owner.record_action(tool, Step::RefusedBeforeDispatch))?;
        }
        let outcome = self.dispatch_tool(method, args, owner).await;
        if let Some(owner) = owner {
            let step = match &outcome {
                Ok((success, receipt)) if method == "operation.start" => action_order::receipt_outcome(&owner.review_origin()?, &receipt["agent"], *success),
                Ok((true, _)) => Step::Succeeded,
                Err(error) if error.is::<ReceiptUnavailable>() => Step::ReceiptUnavailable,
                _ => Step::Failed,
            };
            owner.record_action(tool, step);
        }
        outcome
    }
    async fn dispatch_tool(&self, method: &str, args: Value, owner: Option<&agent_runtime::Scope>) -> Result<(bool, Value)> {
        let operation = self.workspace_operation_owned(method, args, owner);
        let result = if let Some(owner) = owner {
            tokio::select! {
                biased;
                reason = owner.cancelled() => bail!("{}", reason.reason()),
                result = operation => result?,
            }
        } else { operation.await? };
        if method != "operation.start" {
            return Ok((true, result));
        }
        let mut done = self
            .jobs
            .lock()
            .await
            .subscribe_completion(&result["id"])
            .await
            .context(ReceiptUnavailable)?;
        let _ = done.wait_for(|&finished| finished).await;
        let receipt = self
            .jobs
            .lock()
            .await
            .read(&result["id"])
            .await
            .context(ReceiptUnavailable)?;
        Ok((
            receipt.status == "succeeded",
            serde_json::to_value(receipt)?,
        ))
    }

    async fn workspace_operation(&self, method: &str, params: Value) -> Result<Value> {
        self.workspace_operation_owned(method, params, None).await
    }
    async fn workspace_operation_owned(&self, method: &str, params: Value, owner: Option<&agent_runtime::Scope>) -> Result<Value> {
        match method {
            "agent.inbox" => {
                let review = owner.context("Inbox access requires a reviewed agent call")?.review_origin()?;
                self.list_handoffs(params, Some(&review.owner)).await
            }
            "agent.deliver_message" => self.deliver_reviewed_handoff(params, owner.context("Agent delivery requires an individual review")?).await,
            "agent.action_sequence" => {
                let review = owner.context("Sequence inspection requires a reviewed agent call")?.review_origin()?;
                let instance = self.connection_events(uuid::Uuid::parse_str(&review.owner.connection)?).await?;
                let events = instance.lock().await;
                Ok(json!({"connectionId":review.owner.connection,"threadId":review.owner.conversation,
                    "actionSequence":events.action_sequence(&review.owner.conversation, review.review_id)}))
            }
            "workspace.browse" | "workspace.search" | "workspace.grep" | "workspace.changes" | "workspace.diff" => {
                self.project_files(method, params).await
            }
            "workspace.create" => {
                ensure!(owner.is_none(), "Creating files requires direct user action");
                let path = field(&params, "path")?;
                let content = params.get("content").and_then(Value::as_str).unwrap_or("");
                let result = self.workspace.lock().await.create_file(path, content)?;
                self.events.emit_file_changed(path);
                Ok(result)
            }
            "workspace.mkdir" => {
                ensure!(owner.is_none(), "Creating directories requires direct user action");
                let path = field(&params, "path")?;
                let result = self.workspace.lock().await.create_dir(path)?;
                self.events.emit_file_changed(path);
                Ok(result)
            }
            "workspace.rename" => {
                ensure!(owner.is_none(), "Renaming paths requires direct user action");
                let from = field(&params, "from")?;
                let to = field(&params, "to")?;
                let result = self.workspace.lock().await.rename_path(from, to)?;
                self.events.emit_file_changed(from);
                self.events.emit_file_changed(to);
                Ok(result)
            }
            "workspace.delete" => {
                ensure!(owner.is_none(), "Deleting paths requires direct user action");
                let path = field(&params, "path")?;
                let result = self.workspace.lock().await.delete_path(path)?;
                self.events.emit_file_changed(path);
                Ok(result)
            }
            "workspace.git_stage" => {
                ensure!(owner.is_none(), "Git staging requires direct user action");
                let path = field(&params, "path")?;
                let root = self.workspace.lock().await.root.clone();
                let result = project_git::stage(&root, path).await?;
                self.events.emit_file_changed(path);
                Ok(result)
            }
            "workspace.git_unstage" => {
                ensure!(owner.is_none(), "Git unstaging requires direct user action");
                let path = field(&params, "path")?;
                let root = self.workspace.lock().await.root.clone();
                let result = project_git::unstage(&root, path).await?;
                self.events.emit_file_changed(path);
                Ok(result)
            }
            "workspace.git_commit" => {
                ensure!(owner.is_none(), "Git commit requires direct user action");
                let message = field(&params, "message")?;
                let root = self.workspace.lock().await.root.clone();
                let result = project_git::commit(&root, message).await?;
                self.events.emit(events::StudioEvent::Resync);
                Ok(result)
            }
            "document.read" => self
                .workspace
                .lock()
                .await
                .read_document(field(&params, "path")?),
            "document.write" => {
                let path = field(&params, "path")?;
                let result = self.workspace.lock().await.write_document(
                    path,
                    field(&params, "source")?,
                    expected_hash(&params)?,
                )?;
                self.events.emit_file_changed(path);
                Ok(result)
            }
            "workspace.list" => self.source_page(&params).await,
            "workspace.lint" => {
                let report = verum_lsp::lint_report::inspect(&self.config.verum, &self.config.workspace, None).await?;
                for document in &report.files {
                    ensure!(document.path.to_str().is_some_and(project_files::exposed)
                        && document.path.extension().is_some_and(|ext| ext == "vr"), "Lint reported a non-workspace source");
                }
                Ok(serde_json::to_value(report.as_ref())?)
            }
            "language.request" => self.language_request(&params).await,
            "diagnostic.explain" => explain_diagnostic(field(&params, "code")?),
            "diagnostic.list" => Ok(list_diagnostics()),
            "diagnostic.search" => search_diagnostics(field(&params, "query")?),
            "project.inspect" => self.project(&params).await,
            "evidence.packet" => self.evidence_packet(params).await,
            "workspace.read" => self.workspace.lock().await.read(field(&params, "path")?),
            "proposal.verify" => {
                let path = field(&params, "path")?;
                let after = field(&params, "source")?;
                ensure!(after.len() <= workspace::SOURCE_LIMIT, "Source exceeds editor limit");
                let explicit_before = params
                    .get("before")
                    .and_then(Value::as_str)
                    .map(str::to_owned);
                let (full_path, before) = {
                    let ws = self.workspace.lock().await;
                    let resolved = ws.path(path)?;
                    let prev = match explicit_before {
                        Some(text) => Some(text),
                        None => ws
                            .read(path)
                            .ok()
                            .and_then(|val| val["source"].as_str().map(str::to_owned)),
                    };
                    (resolved, prev)
                };
                let mut verdict = verify_gate::verify_proposal(before.as_deref(), after);
                if path.ends_with(".vr") {
                    let check_budget = std::time::Duration::from_secs(5);
                    if let Ok(after_snap) = self
                        .language
                        .check_snapshot(
                            full_path.clone(),
                            Text::from(after),
                            verum_common::source_mode::SourceMode::Source,
                            check_budget,
                        )
                        .await
                    {
                        let errors_after =
                            after_snap["error_count"].as_u64().unwrap_or(0) as usize;
                        let ok = after_snap["ok"].as_bool().unwrap_or(false);
                        let elapsed_ms = after_snap["elapsed_ms"].as_u64().unwrap_or(0);
                        let (errors_before, before_msgs) = if let Some(ref prev_src) = before {
                            match self
                                .language
                                .check_snapshot(
                                    full_path,
                                    Text::from(prev_src.as_str()),
                                    verum_common::source_mode::SourceMode::Source,
                                    check_budget,
                                )
                                .await
                            {
                                Ok(prev_snap) => {
                                    let count =
                                        prev_snap["error_count"].as_u64().unwrap_or(0) as usize;
                                    let msgs: verum_common::Set<Text> = prev_snap["diagnostics"]
                                        .as_array()
                                        .into_iter()
                                        .flatten()
                                        .filter_map(|d| d["message"].as_str().map(Text::from))
                                        .collect();
                                    (count, msgs)
                                }
                                Err(_) => (0, verum_common::Set::new()),
                            }
                        } else {
                            (0, verum_common::Set::new())
                        };
                        let mut new_diagnostics = List::new();
                        if let Some(diags) = after_snap["diagnostics"].as_array() {
                            for d in diags {
                                if d["severity"].as_u64() != Some(1) {
                                    continue;
                                }
                                let msg = d["message"].as_str().unwrap_or("");
                                if before_msgs.contains(&Text::from(msg)) {
                                    continue;
                                }
                                let line = d["range"]["start"]["line"].as_u64().unwrap_or(0) as u32
                                    + 1;
                                let column =
                                    d["range"]["start"]["character"].as_u64().unwrap_or(0) as u32
                                        + 1;
                                let code = d["code"]
                                    .as_str()
                                    .map(Text::from)
                                    .or_else(|| d["code"].as_i64().map(|n| Text::from(n.to_string())));
                                new_diagnostics.push(verify_gate::ProposalTypeDiagnostic {
                                    line,
                                    column,
                                    code,
                                    message: Text::from(msg),
                                });
                            }
                        }
                        verdict.type_check = Some(verify_gate::ProposalTypeCheckDelta {
                            ok,
                            errors_before,
                            errors_after,
                            elapsed_ms,
                            new_diagnostics,
                        });
                    }
                }
                Ok(serde_json::to_value(verdict)?)
            }
            "checkpoint.create" => {
                ensure!(owner.is_none(), "Creating manual checkpoints requires direct user action");
                let label = field(&params, "label")?;
                let paths: List<Text> = params["paths"]
                    .as_array()
                    .context("Expected paths array")?
                    .iter()
                    .map(|v| v.as_str().map(Text::from).context("Expected string path"))
                    .collect::<Result<_>>()?;
                let workspace = self.workspace.lock().await;
                let summary = checkpoints::create(&workspace, label, &paths)?;
                Ok(serde_json::to_value(summary)?)
            }
            "checkpoint.list" => {
                let root = self.workspace.lock().await.root.clone();
                let list = checkpoints::list(&root)?;
                Ok(serde_json::to_value(list)?)
            }
            "checkpoint.diff" => {
                let id = field(&params, "id")?;
                let workspace = self.workspace.lock().await;
                let diff = checkpoints::diff(&workspace, id)?;
                Ok(serde_json::to_value(diff)?)
            }
            "checkpoint.restore" => {
                ensure!(owner.is_none(), "Restoring checkpoints requires direct user action");
                let id = field(&params, "id")?;
                let workspace = self.workspace.lock().await;
                let summary = checkpoints::restore(&workspace, id)?;
                drop(workspace);
                self.events.emit(events::StudioEvent::Resync);
                Ok(serde_json::to_value(summary)?)
            }
            "workspace.write" => {
                let path = field(&params, "path")?;
                let workspace = self.workspace.lock().await;
                let write = || {
                    if owner.is_some() {
                        // Automatic pre-apply safety net before every approved agent edit.
                        let mut paths = List::new();
                        paths.push(Text::from(path));
                        let _ = checkpoints::create(
                            &workspace,
                            &format!("Before agent edit: {path}"),
                            &paths,
                        );
                    }
                    workspace.write(
                        path,
                        field(&params, "source")?,
                        expected_hash(&params)?,
                    )
                };
                let result = match owner {
                    Some(owner) => owner.admit(write),
                    None => write(),
                }?;
                self.events.emit_file_changed(path);
                Ok(result)
            }
            "workspace.apply_edits" => {
                ensure!(
                    owner.is_none(),
                    "Atomic multi-file edits require direct user action"
                );
                let edits: Vec<workspace::FileEditSpec> =
                    serde_json::from_value(params["edits"].clone())
                        .context("Expected non-empty `edits` array of { path, source, expected }")?;
                let label = params
                    .get("label")
                    .and_then(Value::as_str)
                    .unwrap_or("Before multi-file edit");
                let workspace = self.workspace.lock().await;
                let mut paths = List::new();
                for edit in &edits {
                    paths.push(edit.path.clone());
                }
                let _ = checkpoints::create(&workspace, label, &paths);
                let result = workspace.apply_edits(&edits)?;
                drop(workspace);
                for edit in &edits {
                    self.events.emit_file_changed(edit.path.as_str());
                }
                Ok(result)
            }
            "operation.plan" => Ok(serde_json::to_value(self.execution_plan(&params).await?)?),
            "operation.start" => {
                let is_test = params.get("kind").and_then(Value::as_str) == Some("test");
                let path = if is_test {
                    self.workspace.lock().await.root.clone()
                } else {
                    self.workspace.lock().await.path(field(&params, "path")?)?
                };
                let mut jobs = self.jobs.lock().await;
                let running = jobs
                    .list()
                    .await
                    .as_array()
                    .context("jobs")?
                    .iter()
                    .filter(|r| r["status"] == "running")
                    .count();
                ensure!(
                    running < 2,
                    "Two operations are already running; wait or cancel one"
                );
                let language = jobs::is_default_verum_executable(&self.config.verum)
                    .then(|| self.language.clone());
                match owner {
                    Some(owner) => jobs.start_owned_with_language(&params, path, owner, language),
                    None => jobs.start_with_language(&params, path, language),
                }
            }
            "operation.read" => {
                let id = &params["id"];
                ensure!(id.is_string(), "Expected operation ID");
                let receipt = self.jobs.lock().await.read(id).await.context("Unknown operation")?;
                if let Some(expected) = params.get("expected_source_hash") {
                    let expected = expected.as_str().context("Expected a SHA-256 source hash")?;
                    ensure!(expected.len() == 64 && expected.bytes().all(|b| b.is_ascii_hexdigit()), "Invalid SHA-256 source hash");
                    ensure!(receipt.plan.source_hash.eq_ignore_ascii_case(expected), "Receipt source hash does not match the expected source");
                }
                Ok(serde_json::to_value(receipt)?)
            }
            "operation.list" => Ok(self.jobs.lock().await.changes(&params["known"]).await),
            "operation.cancel" => self.jobs.lock().await.cancel(field(&params, "id")?).await,
            "debug.start" => {
                ensure!(owner.is_none(), "Interactive debugging requires direct user action");
                let path = field(&params, "path")?;
                let draft = params
                    .get("source")
                    .and_then(Value::as_str)
                    .map(Text::from);
                let (_, source) = self.workspace.lock().await.source_input(path, draft)?;
                let bps = params.get("breakpoints").and_then(Value::as_array).map(|arr| {
                    arr.iter()
                        .filter_map(|v| v.as_u64().and_then(|n| u32::try_from(n).ok()))
                        .collect::<List<u32>>()
                });
                let stop_on_entry = params
                    .get("stop_on_entry")
                    .and_then(Value::as_bool)
                    .unwrap_or(true);
                let snap = self
                    .debugger
                    .start(path, source.as_str(), bps, stop_on_entry)
                    .await?;
                self.events.emit_debug_updated(snap.status);
                Ok(serde_json::to_value(snap)?)
            }
            "debug.breakpoints" => {
                ensure!(owner.is_none(), "Setting breakpoints requires direct user action");
                let path = field(&params, "path")?;
                let _ = self.workspace.lock().await.path(path)?;
                let lines: List<u32> = params["lines"]
                    .as_array()
                    .context("Expected breakpoint lines array")?
                    .iter()
                    .filter_map(|v| v.as_u64().and_then(|n| u32::try_from(n).ok()))
                    .collect();
                let list = self.debugger.set_breakpoints(path, lines).await?;
                Ok(serde_json::to_value(list)?)
            }
            "debug.step" => {
                ensure!(owner.is_none(), "Debugger stepping requires direct user action");
                let action = debug::StepAction::parse(field(&params, "action")?)?;
                let frame_id = params.get("frame_id").and_then(Value::as_u64).unwrap_or(0) as usize;
                let snap = self.debugger.step(action, frame_id).await?;
                self.events.emit_debug_updated(snap.status);
                Ok(serde_json::to_value(snap)?)
            }
            "debug.state" => {
                let frame_id = params.get("frame_id").and_then(Value::as_u64).unwrap_or(0) as usize;
                let snap = self.debugger.snapshot(frame_id).await?;
                Ok(serde_json::to_value(snap)?)
            }
            "debug.evaluate" => {
                let expression = field(&params, "expression")?;
                let frame_id = params.get("frame_id").and_then(Value::as_u64).unwrap_or(0) as usize;
                let result = self.debugger.evaluate(expression, frame_id).await?;
                Ok(serde_json::to_value(result)?)
            }
            "debug.pause" => {
                ensure!(owner.is_none(), "Pausing the debugger requires direct user action");
                let frame_id = params.get("frame_id").and_then(Value::as_u64).unwrap_or(0) as usize;
                let snap = self.debugger.pause(frame_id).await?;
                self.events.emit_debug_updated(snap.status);
                Ok(serde_json::to_value(snap)?)
            }
            "debug.stop" => {
                ensure!(owner.is_none(), "Stopping the debugger requires direct user action");
                let snap = self.debugger.stop().await?;
                self.events.emit_debug_updated(snap.status);
                Ok(serde_json::to_value(snap)?)
            }
            "inspect.cbgr_heatmap" => {
                let path = field(&params, "path")?;
                let draft = params
                    .get("source")
                    .and_then(Value::as_str)
                    .map(Text::from);
                let (_, source) = self.workspace.lock().await.source_input(path, draft)?;
                let report = inspect::cbgr_heatmap(source.as_str());
                Ok(serde_json::to_value(report)?)
            }
            "inspect.proof_infoview" => {
                let path = field(&params, "path")?;
                let draft = params
                    .get("source")
                    .and_then(Value::as_str)
                    .map(Text::from);
                let (_, source) = self.workspace.lock().await.source_input(path, draft)?;
                let cursor_line = params
                    .get("line")
                    .and_then(Value::as_u64)
                    .and_then(|n| u32::try_from(n).ok());
                let source_hash = workspace::digest(source.as_bytes());
                let receipt_statuses = {
                    let jobs = self.jobs.lock().await;
                    let mut statuses = verum_common::Map::<Text, &'static str>::new();
                    for job in &jobs.jobs {
                        let r = job.receipt.lock().await;
                        if r.plan.kind == execution::OperationKind::Proof
                            && r.plan.source_hash.eq_ignore_ascii_case(source_hash.as_str())
                            && let Some(decl) = r.plan.declaration.as_ref()
                        {
                            let mapped = match r.status.as_str() {
                                "succeeded" => "verified",
                                "failed" => "rejected",
                                "inconclusive" | "unsupported" => "inconclusive",
                                _ => continue,
                            };
                            statuses.insert(decl.clone(), mapped);
                        }
                    }
                    statuses
                };
                let report =
                    inspect::proof_infoview_with_receipts(source.as_str(), cursor_line, &receipt_statuses);
                Ok(serde_json::to_value(report)?)
            }
            "proof.tactic_try" => {
                let path = field(&params, "path")?;
                let theorem = field(&params, "theorem")?;
                let draft = params
                    .get("source")
                    .map(|v| v.as_str().map(Text::from).context("Expected source text"))
                    .transpose()?;
                let (_, source) = self.workspace.lock().await.source_input(path, draft)?;
                let tactics: List<Text> = params
                    .get("tactics")
                    .and_then(Value::as_array)
                    .map(|arr| {
                        arr.iter()
                            .filter_map(Value::as_str)
                            .map(Text::from)
                            .collect()
                    })
                    .unwrap_or_else(|| {
                        params
                            .get("tactic")
                            .and_then(Value::as_str)
                            .map(|s| {
                                let mut list = List::new();
                                list.push(Text::from(s));
                                list
                            })
                            .unwrap_or_default()
                    });
                ensure!(!tactics.is_empty(), "Provide at least one tactic to try");
                let report = inspect::try_proof_tactics(source.as_str(), theorem, tactics.as_slice());
                Ok(serde_json::to_value(report)?)
            }
            _ => bail!("Unknown Studio method"),
        }
    }
    async fn language_request(&self, params: &Value) -> Result<Value> {
        let draft = params.get("source").map(|value| value.as_str().map(Text::from).context("Expected source text")).transpose()?;
        let (path, source) = self.workspace.lock().await.source_input(field(params, "path")?, draft)?;
        let method = params["method"].as_str().unwrap_or("analyze");
        let argument = match method {
            "textDocument/formatting" => params["options"].clone(),
            "textDocument/documentSymbol"
            | "textDocument/semanticTokens/full"
            | "textDocument/foldingRange"
            | "verum/getProfile" => Value::Null,
            "textDocument/inlayHint" => json!({
                "range": params["range"],
            }),
            "verum/validateRefinement" => json!({
                "position": params["position"],
                "mode": params.get("mode").cloned().unwrap_or(Value::Null),
            }),
            "verum/inferRefinement" => json!({
                "position": params["position"],
            }),
            "callHierarchy/incomingCalls"
            | "callHierarchy/outgoingCalls"
            | "typeHierarchy/supertypes"
            | "typeHierarchy/subtypes" => json!({
                "item": params["item"],
            }),
            "workspace/symbol" => json!({
                "query": params.get("query").and_then(Value::as_str).unwrap_or(""),
            }),
            "verum/promoteToChecked" => json!({
                "range": params["range"],
                "include_proof": params.get("include_proof").and_then(Value::as_bool).unwrap_or(false),
            }),
            "textDocument/codeAction" => {
                let context = if params.get("context").is_some_and(|v| !v.is_null()) {
                    params["context"].clone()
                } else {
                    json!({
                        "diagnostics": params.get("diagnostics").cloned().unwrap_or_else(|| json!([]))
                    })
                };
                json!({
                    "range": params["range"],
                    "context": context,
                })
            }
            "textDocument/references" => {
                let include_declaration = params
                    .get("includeDeclaration")
                    .or_else(|| params.get("context").and_then(|c| c.get("includeDeclaration")))
                    .and_then(Value::as_bool)
                    .unwrap_or(true);
                json!({
                    "position": params["position"],
                    "includeDeclaration": include_declaration,
                })
            }
            "textDocument/rename" => json!({
                "position": params["position"],
                "newName": params["newName"],
            }),
            _ => params["position"].clone(),
        };
        self.language
            .request_with_source_mode(
                path,
                source,
                method,
                argument,
                params.get("source_mode").map(|value| serde_json::from_value(value.clone())).transpose()?.unwrap_or_default(),
            )
            .await
    }
    async fn source_page(&self, params: &Value) -> Result<Value> {
        let root = self.config.workspace.clone();
        let after = params
            .get("after")
            .map(|_| field(params, "after").map(str::to_owned))
            .transpose()?;
        let limit = params
            .get("limit")
            .map(|value| {
                value
                    .as_u64()
                    .and_then(|n| usize::try_from(n).ok())
                    .context("Expected a positive source page limit")
            })
            .transpose()?
            .unwrap_or(workspace::Workspace::MAX_SOURCE_PAGE);
        tokio::task::spawn_blocking(move || {
            workspace::Workspace::open(&root)?.source_page(after.as_deref(), limit)
        })
        .await?
    }
    async fn project(&self, params: &Value) -> Result<Value> {
        let files = self.source_page(params).await?;
        let analysis = self
            .language
            .request(
                self.config.workspace.clone(),
                Text::new(),
                "project",
                Value::Null,
            )
            .await?;
        Ok(json!({"workspace":files,"analysis":analysis}))
    }
    async fn project_files(&self, method: &str, params: Value) -> Result<Value> {
        let root = self.workspace.lock().await.root.clone();
        match method {
            "workspace.changes" => Ok(serde_json::to_value(project_git::changes(&root).await)?),
            "workspace.diff" => Ok(
                json!({"path":field(&params,"path")?,"side":field(&params,"side")?,"patch":project_git::diff(&root, field(&params,"path")?, field(&params,"side")?).await?}),
            ),
            "workspace.grep" => {
                let query = field(&params, "query")?.to_owned();
                let case_sensitive = params
                    .get("caseSensitive")
                    .and_then(Value::as_bool)
                    .unwrap_or(false);
                let regex = params
                    .get("regex")
                    .and_then(Value::as_bool)
                    .unwrap_or(false);
                let whole_word = params
                    .get("wholeWord")
                    .and_then(Value::as_bool)
                    .unwrap_or(false);
                let path_prefix = params
                    .get("path")
                    .and_then(Value::as_str)
                    .map(Text::from);
                let max_matches = params
                    .get("max_matches")
                    .and_then(Value::as_u64)
                    .and_then(|n| usize::try_from(n).ok())
                    .unwrap_or(200);
                let options = project_files::GrepOptions {
                    case_sensitive,
                    regex,
                    whole_word,
                    path_prefix,
                    max_matches,
                };
                tokio::task::spawn_blocking(move || {
                    let workspace = workspace::Workspace::open(&root)?;
                    let result = workspace.grep_with_options(&query, &options)?;
                    Ok(serde_json::to_value(result)?)
                })
                .await?
            }
            _ => {
                let search = method == "workspace.search";
                tokio::task::spawn_blocking(move || {
                    let workspace = workspace::Workspace::open(&root)?;
                    let result = if search {
                        workspace.search_files(field(&params, "query")?)?
                    } else {
                        workspace.browse(
                            params
                                .get("path")
                                .map(|_| field(&params, "path"))
                                .transpose()?
                                .unwrap_or(""),
                        )?
                    };
                    Ok(serde_json::to_value(result)?)
                })
                .await?
            }
        }
    }
}
fn field<'a>(value: &'a Value, name: &str) -> Result<&'a str> {
    value[name]
        .as_str()
        .with_context(|| format!("Expected {name}"))
}

fn normalize_diagnostic_code(trimmed: &str) -> String {
    let upper = trimmed.to_ascii_uppercase();
    if matches!(upper.chars().next(), Some('E') | Some('W') | Some('M')) {
        upper
    } else {
        format!("E{upper}")
    }
}

fn diagnostic_summary_json(code: &str) -> Value {
    let explanation = verum_diagnostics::get_explanation(code);
    let registry_entry = verum_error::registry::lookup(code);
    let category = registry_entry.map(|entry| entry.category.label()).unwrap_or(
        if code.starts_with('M') {
            "meta"
        } else {
            "other"
        },
    );
    let (source, title) = if let Some(exp) = explanation {
        ("explanation", exp.title.as_str())
    } else if let Some(entry) = registry_entry {
        ("registry", entry.description)
    } else {
        ("unknown", "")
    };
    json!({
        "code": code,
        "category": category,
        "title": title,
        "source": source,
    })
}

/// Read-only structured lookup of a Verum diagnostic explanation by code.
///
/// Supports `'E'` (error), `'W'` (warning), and `'M'` (compile-time meta /
/// quote hygiene) prefixes as well as bare numeric codes. Checks
/// `verum_diagnostics::get_explanation` first, falls back to the
/// `verum_error::registry` one-line summary when no long-form explanation
/// exists, and returns a structured `{ not_found: true, ... }` payload for
/// unknown codes.
pub fn explain_diagnostic(raw_code: &str) -> Result<Value> {
    let trimmed = raw_code.trim();
    ensure!(!trimmed.is_empty(), "Expected diagnostic code");

    let normalized = normalize_diagnostic_code(trimmed);

    if let Some(explanation) = verum_diagnostics::get_explanation(&normalized) {
        let examples: List<Value> = explanation
            .examples
            .iter()
            .map(|ex| {
                json!({
                    "description": ex.description.as_str(),
                    "code": ex.code.as_str(),
                    "correct": ex.correct.as_ref().map(|c| c.as_str()),
                })
            })
            .collect();
        let solutions: List<Value> = explanation
            .solutions
            .iter()
            .map(|sol| {
                json!({
                    "title": sol.title.as_str(),
                    "description": sol.description.as_str(),
                    "code": sol.code.as_ref().map(|c| c.as_str()),
                })
            })
            .collect();
        let see_also: List<&str> = explanation.see_also.iter().map(|s| s.as_str()).collect();
        return Ok(json!({
            "not_found": false,
            "source": "explanation",
            "code": explanation.code.as_str(),
            "title": explanation.title.as_str(),
            "description": explanation.description.as_str(),
            "examples": examples,
            "solutions": solutions,
            "see_also": see_also,
        }));
    }

    if let Some(entry) = verum_error::registry::lookup(&normalized) {
        let category = entry.category.label();
        return Ok(json!({
            "not_found": false,
            "source": "registry",
            "category": category,
            "code": entry.code,
            "title": entry.description,
            "description": format!(
                "{} (category: {}). This diagnostic code currently has a registry summary only.",
                entry.description, category
            ),
            "examples": [],
            "solutions": [],
            "see_also": [],
        }));
    }

    Ok(json!({
        "not_found": true,
        "code": normalized,
        "title": "",
        "description": "",
        "examples": [],
        "solutions": [],
        "see_also": [],
    }))
}

/// List all known Verum diagnostic codes, unifying `verum_diagnostics`
/// long-form explanations and `verum_error::registry::REGISTRY`.
pub fn list_diagnostics() -> Value {
    let mut codes: Set<Text> = Set::new();
    for code in verum_diagnostics::list_error_codes() {
        codes.insert(code);
    }
    for registered in verum_error::registry::REGISTRY.keys() {
        codes.insert(Text::from(*registered));
    }

    let mut sorted: List<Text> = codes.into_iter().collect();
    sorted.sort();

    let diagnostics: List<Value> = sorted
        .iter()
        .map(|code| diagnostic_summary_json(code.as_str()))
        .collect();

    json!({
        "count": diagnostics.len(),
        "diagnostics": diagnostics,
    })
}

/// Search Verum diagnostic codes across BOTH `verum_diagnostics` explanations
/// and `verum_error::registry::REGISTRY` (matching code, title/description,
/// and category label, case-insensitively).
pub fn search_diagnostics(raw_query: &str) -> Result<Value> {
    let query = raw_query.trim();
    ensure!(!query.is_empty(), "Expected diagnostic search query");
    let query_lower = query.to_lowercase();

    let mut matched: Set<Text> = Set::new();
    for code in verum_diagnostics::search_errors(&query_lower) {
        matched.insert(code);
    }
    for code in verum_diagnostics::list_error_codes() {
        if code.as_str().to_lowercase().contains(&query_lower) {
            matched.insert(code);
        }
    }
    for entry in verum_error::registry::REGISTRY.values() {
        if entry.code.to_lowercase().contains(&query_lower)
            || entry.description.to_lowercase().contains(&query_lower)
            || entry.category.label().to_lowercase().contains(&query_lower)
        {
            matched.insert(Text::from(entry.code));
        }
    }

    let mut sorted: List<Text> = matched.into_iter().collect();
    sorted.sort_by(|a, b| {
        let a_exact = a.as_str().eq_ignore_ascii_case(&query_lower);
        let b_exact = b.as_str().eq_ignore_ascii_case(&query_lower);
        b_exact.cmp(&a_exact).then_with(|| a.as_str().cmp(b.as_str()))
    });

    let diagnostics: List<Value> = sorted
        .iter()
        .map(|code| diagnostic_summary_json(code.as_str()))
        .collect();

    Ok(json!({
        "query": query,
        "count": diagnostics.len(),
        "diagnostics": diagnostics,
    }))
}
fn expected_hash(value: &Value) -> Result<Option<&str>> {
    let expected = value.get("expected_hash").context("expected_hash is required (null only for a new file)")?;
    if expected.is_null() { Ok(None) }
    else { Ok(Some(expected.as_str().context("expected_hash must be a string or null")?)) }
}
