//! A workspace owns one serialized LSP client session on a dedicated worker.
//! UI and agent requests use the same synchronization and revision-bound results.
use anyhow::{Context, Result, bail, ensure};
use futures::{SinkExt, StreamExt};
use serde_json::{Value, json};
use std::path::PathBuf;
use std::sync::Arc;
use tokio::sync::{mpsc, oneshot};
use tower::{Service, ServiceExt};
use tower_lsp::{
    LspService,
    jsonrpc::{Request, Response},
    lsp_types::Url,
};
use verum_common::{Map, Text};
use verum_common::source_mode::SourceMode;
use verum_lsp::Backend;

pub(super) const DOCUMENT_QUERIES: &[&str] = &[
    "analyze",
    "textDocument/hover",
    "textDocument/definition",
    "textDocument/completion",
];

/// Additional read-only LSP navigation/refactoring requests supported by Studio's
/// embedded language session (return proposals/symbols/locations without disk writes).
pub(super) const STUDIO_LSP_METHODS: &[&str] = &[
    "textDocument/codeAction",
    "textDocument/documentSymbol",
    "textDocument/references",
    "textDocument/rename",
    "textDocument/signatureHelp",
    "textDocument/semanticTokens/full",
    "textDocument/inlayHint",
    "textDocument/foldingRange",
    "textDocument/implementation",
    "textDocument/typeDefinition",
    "textDocument/prepareCallHierarchy",
    "callHierarchy/incomingCalls",
    "callHierarchy/outgoingCalls",
    "textDocument/prepareTypeHierarchy",
    "typeHierarchy/supertypes",
    "typeHierarchy/subtypes",
    "workspace/symbol",
    "verum/getEscapeAnalysis",
    "verum/validateRefinement",
    "verum/inferRefinement",
    "verum/promoteToChecked",
    "verum/getProfile",
];

const LIBRARY_SOURCE: &str = "verum/stdlibSource";

pub(super) fn is_library_uri(raw: &str) -> bool {
    raw.split_once(':')
        .is_some_and(|(scheme, _)| scheme.eq_ignore_ascii_case("verum-stdlib"))
}

/// An SDK request cannot carry a workspace path, editable text or script mode.
enum DocumentInput {
    Workspace(PathBuf, Text, SourceMode),
    Library(Text),
}

struct Command {
    input: DocumentInput,
    control: verum_lsp::AnalysisControl,
    method: Text,
    argument: Value,
    reply: oneshot::Sender<Result<Value>>,
}
// Dropping a timed-out or disconnected caller also cancels synchronous work
// on the analysis thread. The session itself finishes synchronization so its
// document-version ledger cannot diverge from the language server.
struct CancelOnDrop(verum_lsp::AnalysisControl);
impl Drop for CancelOnDrop {
    fn drop(&mut self) {
        self.0.cancel();
    }
}

#[derive(Clone)]
pub struct Language {
    fast: mpsc::Sender<Command>,
    slow: mpsc::Sender<Command>,
}

fn is_fast_method(method: &str) -> bool {
    matches!(
        method,
        LIBRARY_SOURCE
            | "peek"
            | "textDocument/hover"
            | "textDocument/definition"
            | "textDocument/typeDefinition"
            | "textDocument/implementation"
            | "textDocument/completion"
            | "textDocument/signatureHelp"
            | "textDocument/semanticTokens/full"
            | "textDocument/foldingRange"
            | "textDocument/documentSymbol"
            | "textDocument/references"
            | "textDocument/codeAction"
            | "textDocument/prepareCallHierarchy"
            | "callHierarchy/incomingCalls"
            | "callHierarchy/outgoingCalls"
            | "textDocument/prepareTypeHierarchy"
            | "typeHierarchy/supertypes"
            | "typeHierarchy/subtypes"
            | "workspace/symbol"
    )
}

impl Language {
    pub fn start(root: PathBuf) -> Result<Self> {
        Self::start_with_library_and_events(root, None, None, None)
    }
    pub fn start_with_library(
        root: PathBuf,
        library: Option<std::sync::Arc<verum_lsp::library_metadata::LibraryMetadata>>,
        formatter: Option<PathBuf>,
    ) -> Result<Self> {
        Self::start_with_library_and_events(root, library, formatter, None)
    }
    pub fn start_with_library_and_events(
        root: PathBuf,
        library: Option<std::sync::Arc<verum_lsp::library_metadata::LibraryMetadata>>,
        formatter: Option<PathBuf>,
        events: Option<std::sync::Arc<crate::events::EventHub>>,
    ) -> Result<Self> {
        let (fast, mut fast_rx) = mpsc::channel::<Command>(32);
        let (slow, mut slow_rx) = mpsc::channel::<Command>(8);
        // Subscribe before starting the worker. Use the existing bounded
        // broadcast ring directly so a full second queue cannot lose edits.
        let mut events = events.map(|hub| hub.workspace_updates());
        let root_for_hub = root.clone();
        std::thread::Builder::new()
            .name("studio-language".into())
            .spawn(move || {
                let runtime = tokio::runtime::Builder::new_current_thread()
                    .enable_all()
                    .build();
                let Ok(runtime) = runtime else {
                    return;
                };
                runtime.block_on(async move {
                    let mut session = Session::new(root, library, formatter).await;
                    let handle_cmd = async |session: &mut Result<Session>, command: Command| {
                        if command.reply.is_closed() || command.control.is_cancelled() {
                            return;
                        }
                        let result = match session {
                            Ok(session) => {
                                session
                                    .service
                                    .inner()
                                    .set_analysis_control(Some(command.control.clone()));
                                let result = session.call(&command).await;
                                session.service.inner().set_analysis_control(None);
                                result
                            }
                            Err(error) => {
                                Err(anyhow::anyhow!("Language service unavailable: {error}"))
                            }
                        };
                        let _ = command.reply.send(result);
                    };
                    loop {
                        tokio::select! {
                            event = async {
                                match events.as_mut() {
                                    Some(updates) => updates.recv().await,
                                    None => std::future::pending().await,
                                }
                            } => {
                                use crate::events::StudioEvent;
                                let Ok(sess) = &mut session else {
                                    events = None;
                                    continue;
                                };
                                match event {
                                    Some(StudioEvent::FilesChanged { paths }) => {
                                        let paths: verum_common::List<PathBuf> = paths.iter()
                                            .map(|rel| root_for_hub.join(rel.as_str())).collect();
                                        sess.notify_watched_files(&paths).await;
                                    }
                                    Some(StudioEvent::Resync) => sess.service.inner().rescan_workspace().await,
                                    Some(_) => {}
                                    None => events = None,
                                }
                            }
                            command = fast_rx.recv() => {
                                let Some(command) = command else { break };
                                handle_cmd(&mut session, command).await;
                            }
                            Some(command) = slow_rx.recv() => {
                                handle_cmd(&mut session, command).await;
                            }
                            else => break,
                        }
                    }
                });
            })?;
        Ok(Self { fast, slow })
    }
    pub async fn request(
        &self,
        path: PathBuf,
        source: Text,
        method: &str,
        argument: Value,
    ) -> Result<Value> {
        self.request_with_source_mode(path, source, method, argument, SourceMode::Source).await
    }
    pub async fn request_with_source_mode(
        &self, path: PathBuf, source: Text, method: &str, argument: Value, source_mode: SourceMode,
    ) -> Result<Value> {
        ensure!(
            DOCUMENT_QUERIES.contains(&method)
                || STUDIO_LSP_METHODS.contains(&method)
                || matches!(method, "project" | "evidence" | "peek" | "textDocument/formatting"),
            "Unsupported language operation"
        );
        self.request_inner(
            DocumentInput::Workspace(path, source, source_mode),
            method,
            argument,
            verum_lsp::ANALYSIS_TIMEOUT,
        )
        .await
    }

    pub(super) async fn library_source(&self, uri: &str) -> Result<Value> {
        ensure!(is_library_uri(uri), "Expected a Verum standard library URI");
        self.request_inner(
            DocumentInput::Library(uri.into()),
            LIBRARY_SOURCE,
            Value::Null,
            verum_lsp::ANALYSIS_TIMEOUT,
        )
        .await
    }

    pub(super) async fn library_request(
        &self,
        uri: &str,
        method: &str,
        argument: Value,
    ) -> Result<Value> {
        ensure!(
            matches!(
                method,
                "textDocument/definition"
                    | "textDocument/typeDefinition"
                    | "textDocument/implementation"
                    | "textDocument/references"
                    | "textDocument/hover"
                    | "textDocument/documentSymbol"
                    | "textDocument/semanticTokens/full"
                    | "textDocument/foldingRange"
            ),
            "Unsupported operation on a read-only standard library source"
        );
        self.request_inner(
            DocumentInput::Library(uri.into()),
            method,
            argument,
            verum_lsp::ANALYSIS_TIMEOUT,
        )
        .await
    }

    /// Execute an in-process type/parse check against the warm embedded
    /// language service (`verum/checkSnapshot`, T5585). Never exposed through
    /// the public `language.request` allowlist; invoked by `Jobs` for
    /// `OperationKind::Check` and by semantic proposal verification.
    pub async fn check_snapshot(
        &self,
        path: PathBuf,
        source: Text,
        source_mode: SourceMode,
        timeout: std::time::Duration,
    ) -> Result<Value> {
        self.request_inner(
            DocumentInput::Workspace(path, source, source_mode),
            "check",
            Value::Null,
            timeout,
        )
        .await
    }

    async fn request_inner(
        &self,
        input: DocumentInput,
        method: &str,
        argument: Value,
        timeout: std::time::Duration,
    ) -> Result<Value> {
        if let DocumentInput::Workspace(path, source, _) = &input {
            ensure!(
                !path.to_str().is_some_and(is_library_uri),
                "Standard library sources cannot be workspace overlays"
            );
            ensure!(
                source.len() <= crate::workspace::SOURCE_LIMIT,
                "Source exceeds editor limit"
            );
        }
        let control =
            verum_lsp::AnalysisControl::with_deadline(std::time::Instant::now() + timeout);
        let _cancel_on_drop = CancelOnDrop(control.clone());
        let (reply, response) = oneshot::channel();
        let lane = if is_fast_method(method) {
            &self.fast
        } else {
            &self.slow
        };
        lane.try_send(Command {
            input,
            control,
            method: method.into(),
            argument,
            reply,
        })
        .map_err(|_| {
            anyhow::anyhow!(
                "Language service busy or unavailable; retry after the current analysis"
            )
        })?;
        tokio::time::timeout(timeout, response)
            .await
            .context("Language analysis timed out")?
            .context("Language worker stopped")?
    }
}

struct LibrarySource {
    uri: Url,
    text: Text,
    hash: Text,
}

fn checked_position(argument: &Value, source: &str) -> Result<tower_lsp::lsp_types::Position> {
    let position = serde_json::from_value(argument.clone()).context("Expected LSP position")?;
    ensure!(
        verum_common::span_utils::lsp::lsp_position_to_offset(position, source).is_some(),
        "Position outside source"
    );
    Ok(position)
}

struct Session {
    service: LspService<Backend>,
    documents: Map<Text, (Text, i32, SourceMode)>,
    // A source read does not open a document. Keep the most recent source
    // and the one active SDK AST independent of the editable buffer budget.
    last_library: Option<Arc<LibrarySource>>,
    active_library: Option<(Url, Text)>,
    sequence: i64,
    capabilities: Value,
}
impl Session {
    async fn new(
        root: PathBuf,
        library: Option<std::sync::Arc<verum_lsp::library_metadata::LibraryMetadata>>,
        formatter: Option<PathBuf>,
    ) -> Result<Self> {
        // The installed CLI supplies a native absolute path. Keep it out of
        // JSON, which cannot represent every OS path. Standalone embedders
        // may still explicitly request a client-configured formatter.
        let (runtime, formatter) = match formatter {
            Some(path) if path.is_absolute() => (
                Some(verum_lsp::lsp_config::PinnedRuntime::from_absolute(path)?),
                None,
            ),
            other => (None, other),
        };
        let (service, socket) = verum_lsp::service::service_with_runtime(library, runtime);
        tokio::spawn(async move {
            let (mut incoming, mut outgoing) = socket.split();
            while let Some(request) = incoming.next().await {
                if let Some(id) = request.id() {
                    // The embedded client does not grant workspace edits or execute commands.
                    let response = Response::from_parts(
                        id.clone(),
                        Err(tower_lsp::jsonrpc::Error::method_not_found()),
                    );
                    if outgoing.send(response).await.is_err() {
                        break;
                    }
                }
            }
        });
        let mut session = Self {
            service,
            documents: Map::new(),
            last_library: None,
            active_library: None,
            sequence: 0,
            capabilities: Value::Null,
        };
        let uri = Url::from_directory_path(root).map_err(|_| anyhow::anyhow!("Workspace URI"))?;
        session.capabilities = session.rpc("initialize", json!({
            "processId":std::process::id(), "rootUri":uri,
            "capabilities":{"general":{"positionEncodings":["utf-16"]},"textDocument":{"publishDiagnostics":{"versionSupport":true}}},
            "initializationOptions":{"verumStdlibSource":true,"lint":{"enabled":false},"fmt":{"enabled":true,"binary":formatter}}
        }), true).await?;
        session.rpc("initialized", json!({}), false).await?;
        Ok(session)
    }
    async fn rpc(&mut self, method: &str, params: Value, response: bool) -> Result<Value> {
        let mut request = Request::build(method.to_owned()).params(params);
        if response {
            self.sequence += 1;
            request = request.id(self.sequence);
        }
        let reply = self.service.ready().await?.call(request.finish()).await?;
        match reply {
            Some(reply) => reply
                .into_parts()
                .1
                .map_err(|error| anyhow::anyhow!("{error}")),
            None if !response => Ok(Value::Null),
            None => bail!("Language server omitted the response"),
        }
    }
    async fn open_document(&mut self, uri: &Url, source: &str, source_mode: SourceMode) -> Result<()> {
        self.rpc("textDocument/didOpen", json!({"textDocument":{"uri":uri,"languageId":source_mode.language_id(),"version":1,"text":source}}), false).await?;
        Ok(())
    }

    async fn notify_watched_files(&mut self, paths: &[PathBuf]) {
        let changes: Vec<Value> = paths
            .iter()
            .filter_map(|p| Url::from_file_path(p).ok())
            .map(|uri| json!({ "uri": uri, "type": 2 }))
            .collect();
        if !changes.is_empty() {
            let _ = self
                .rpc("workspace/didChangeWatchedFiles", json!({ "changes": changes }), false)
                .await;
        }
    }


    async fn read_library(&mut self, raw: &str) -> Result<Arc<LibrarySource>> {
        if let Some(document) = &self.last_library
            && document.uri.as_str() == raw
        {
            return Ok(Arc::clone(document));
        }

        // The SDK must see the exact wire spelling first. URL parsing alone
        // would silently normalize traversal segments before authorization.
        let reply = self.rpc(LIBRARY_SOURCE, json!({"uri":raw}), true).await?;
        ensure!(
            reply["uri"].as_str() == Some(raw) && reply["languageId"] == "verum",
            "Language server returned a different standard library source"
        );
        let uri = Url::parse(raw).context("Invalid standard library URI")?;
        ensure!(
            is_library_uri(raw) && uri.as_str() == raw,
            "Expected a canonical standard library URI"
        );
        let source = reply["text"]
            .as_str()
            .context("Missing standard library source text")?;
        ensure!(
            source.len() <= crate::workspace::SOURCE_LIMIT,
            "Source exceeds editor limit"
        );
        let document = Arc::new(LibrarySource {
            uri,
            text: source.into(),
            hash: crate::workspace::digest(source.as_bytes()),
        });
        self.last_library = Some(Arc::clone(&document));
        Ok(document)
    }

    /// Borrow an exact editor revision or temporarily open a closed source.
    /// Neither a preview nor an evidence read owns a persistent overlay.
    async fn scoped_read(&mut self, command: &Command, uri: &Url, hash: &Text, active: Option<(Text, i32, SourceMode)>) -> Result<Value> {
        let DocumentInput::Workspace(_, source, mode) = &command.input else {
            bail!("Expected a workspace source");
        };
        let source_mode = *mode;
        let (method, mut params) = match command.method.as_str() {
            "evidence" => {
                let expected = command.argument["expectedSourceHash"].as_str().context("Evidence requires a SHA-256 source hash")?;
                ensure!(expected.eq_ignore_ascii_case(hash.as_str()), "Evidence source hash differs from the requested revision");
                ("verum/documentEvidence", command.argument.clone())
            }
            "peek" => {
                let position = checked_position(&command.argument, source)?;
                ("textDocument/hover", json!({"position": position}))
            }
            _ => bail!("Unsupported scoped read"),
        };
        let transient = active.is_none();
        let version = if let Some((active_hash, version, mode)) = active {
            ensure!(active_hash == *hash && mode == source_mode, "Another source revision or mode is active in Studio; refresh analysis before requesting {}", command.method);
            version
        } else {
            self.open_document(uri, source, source_mode).await?;
            1
        };
        params["textDocument"] = json!({"uri":uri});
        if command.method == "evidence" {
            params["version"] = json!(version);
        }
        // Close even when the request fails or its caller has stopped waiting.
        let result = self.rpc(method, params, true).await;
        if transient {
            if let Err(error) = self.rpc("textDocument/didClose", json!({"textDocument":{"uri":uri}}), false).await {
                self.documents.insert(uri.as_str().into(), (hash.clone(), version, source_mode));
                return Err(error);
            }
        }
        command.control.check()?;
        if command.method == "evidence" {
            return result;
        }
        Ok(self.language_reply(hash, source_mode, version, result?))
    }

    fn language_reply(&self, hash: &Text, mode: SourceMode, version: i32, result: Value) -> Value {
        json!({"source_hash":hash,"source_mode":mode,"version":version,"result":result,"server":self.capabilities["serverInfo"]})
    }

    async fn deactivate_library(&mut self) -> Result<()> {
        if let Some((uri, _)) = &self.active_library {
            let params = json!({"textDocument":{"uri":uri}});
            self.rpc("textDocument/didClose", params, false).await?;
            self.active_library = None;
        }
        Ok(())
    }

    async fn activate_library(&mut self, source: &LibrarySource) -> Result<()> {
        if let Some((uri, hash)) = &self.active_library
            && *uri == source.uri
        {
            ensure!(*hash == source.hash, "Standard library source changed within an immutable SDK");
            return Ok(());
        }
        self.deactivate_library().await?;
        self.open_document(&source.uri, &source.text, SourceMode::Source).await?;
        self.active_library = Some((source.uri.clone(), source.hash.clone()));
        Ok(())
    }

    async fn sync_workspace(
        &mut self,
        uri: &Url,
        source: &str,
        source_mode: SourceMode,
        hash: &Text,
        mut previous: Option<(Text, i32, SourceMode)>,
    ) -> Result<i32> {
        let key = Text::from(uri.as_str());
        if previous.as_ref().is_some_and(|entry| entry.2 != source_mode) {
            self.rpc("textDocument/didClose", json!({"textDocument":{"uri":uri}}), false).await?;
            self.documents.remove(&key);
            previous = None;
        }
        if previous.is_none() && self.documents.len() >= 128 {
            // Bound retained source/AST memory; reopening reconstructs from exact source.
            let old = self.documents.keys().next().cloned();
            if let Some(old) = old {
                self.rpc(
                    "textDocument/didClose",
                    json!({"textDocument":{"uri":old}}),
                    false,
                )
                .await?;
                self.documents.remove(&old);
            }
        }
        let version = match previous {
            Some((old, version, _)) if old == *hash => version,
            Some((_, version, _)) => {
                let version = version
                    .checked_add(1)
                    .context("Document version exhausted")?;
                self.rpc("textDocument/didChange", json!({"textDocument":{"uri":uri,"version":version},"contentChanges":[{"text":source}]}), false).await?;
                version
            }
            None => {
                self.open_document(uri, source, source_mode).await?;
                1
            }
        };
        self.documents.insert(key, (hash.clone(), version, source_mode));
        Ok(version)
    }

    async fn call(&mut self, command: &Command) -> Result<Value> {
        command.control.check()?;
        if matches!(&command.input, DocumentInput::Workspace(..)) {
            // Workspace queries (including references and project snapshots)
            // must never inherit a virtual document from an earlier preview.
            self.deactivate_library().await?;
        }
        if command.method == "project" {
            let result = self.rpc("verum/projectSnapshot", json!({}), true).await?;
            command.control.check()?;
            return Ok(result);
        }
        let library;
        let (uri, source, source_mode, hash, version) = match &command.input {
            DocumentInput::Workspace(path, text, mode) => {
                let uri = Url::from_file_path(path).map_err(|_| anyhow::anyhow!("Source URI"))?;
                let hash = crate::workspace::digest(text.as_bytes());
                let previous = self.documents.get_borrowed(uri.as_str()).cloned();
                match command.method.as_str() {
                    "peek" | "evidence" => {
                        return self.scoped_read(command, &uri, &hash, previous).await;
                    }
                    "check" => {
                        let params = match previous {
                            Some((old_hash, version, old_mode)) if old_hash == hash && old_mode == *mode => {
                                json!({"textDocument": {"uri": uri}, "version": version})
                            }
                            _ => json!({"textDocument": {"uri": uri}, "source": text, "sourceMode": mode}),
                        };
                        let result = self.rpc("verum/checkSnapshot", params, true).await?;
                        command.control.check()?;
                        return Ok(result);
                    }
                    _ => {}
                }
                let version = self.sync_workspace(&uri, text, *mode, &hash, previous).await?;
                (uri, text.as_str(), *mode, hash, version)
            }
            DocumentInput::Library(raw) => {
                library = self.read_library(raw.as_str()).await?;
                command.control.check()?;
                if command.method == LIBRARY_SOURCE {
                    return Ok(json!({
                        "uri": library.uri, "text": library.text, "languageId": "verum"
                    }));
                }
                self.activate_library(&library).await?;
                (
                    library.uri.clone(),
                    library.text.as_str(),
                    SourceMode::Source,
                    library.hash.clone(),
                    1,
                )
            }
        };
        command.control.check()?;
        let result = if command.method == "analyze" {
            self.rpc(
                "verum/documentSnapshot",
                json!({"textDocument":{"uri":uri},"version":version}),
                true,
            )
            .await?
        } else if matches!(
            command.method.as_str(),
            "textDocument/documentSymbol"
                | "textDocument/semanticTokens/full"
                | "textDocument/foldingRange"
                | "verum/getProfile"
        ) {
            self.rpc(
                &command.method,
                json!({"textDocument":{"uri":uri}}),
                true,
            )
            .await?
        } else if command.method == "textDocument/inlayHint" {
            let range: tower_lsp::lsp_types::Range =
                serde_json::from_value(command.argument["range"].clone())
                    .context("Expected LSP range for inlayHint")?;
            ensure!(
                verum_common::span_utils::lsp::lsp_range_to_span(
                    range,
                    source,
                    verum_common::span::FileId::new(0),
                )
                .is_some(),
                "Range outside source"
            );
            self.rpc(
                "textDocument/inlayHint",
                json!({"textDocument":{"uri":uri},"range":range}),
                true,
            )
            .await?
        } else if command.method == "verum/validateRefinement" {
            let position: tower_lsp::lsp_types::Position =
                serde_json::from_value(command.argument["position"].clone())
                    .context("Expected LSP position for validateRefinement")?;
            ensure!(
                verum_common::span_utils::lsp::lsp_position_to_offset(position, source)
                    .is_some(),
                "Position outside source"
            );
            let mut rpc_params = json!({"text_document":{"uri":uri},"position":position});
            if let Some(mode) = command.argument.get("mode").filter(|v| !v.is_null()) {
                rpc_params["mode"] = mode.clone();
            }
            self.rpc("verum/validateRefinement", rpc_params, true).await?
        } else if command.method == "verum/inferRefinement" {
            let position: tower_lsp::lsp_types::Position =
                serde_json::from_value(command.argument["position"].clone())
                    .context("Expected LSP position for inferRefinement")?;
            ensure!(
                verum_common::span_utils::lsp::lsp_position_to_offset(position, source)
                    .is_some(),
                "Position outside source"
            );
            self.rpc(
                "verum/inferRefinement",
                json!({"text_document":{"uri":uri},"position":position}),
                true,
            )
            .await?
        } else if matches!(
            command.method.as_str(),
            "callHierarchy/incomingCalls"
                | "callHierarchy/outgoingCalls"
                | "typeHierarchy/supertypes"
                | "typeHierarchy/subtypes"
        ) {
            let item = command.argument["item"].clone();
            ensure!(item.is_object(), "Expected hierarchy item");
            self.rpc(&command.method, json!({"item": item}), true).await?
        } else if command.method == "workspace/symbol" {
            let query = command.argument["query"]
                .as_str()
                .unwrap_or("")
                .to_string();
            ensure!(query.len() <= 256, "Workspace symbol query exceeds limit");
            self.rpc("workspace/symbol", json!({"query": query}), true)
                .await?
        } else if command.method == "verum/promoteToChecked" {
            let range: tower_lsp::lsp_types::Range =
                serde_json::from_value(command.argument["range"].clone())
                    .context("Expected LSP range for promoteToChecked")?;
            ensure!(
                verum_common::span_utils::lsp::lsp_range_to_span(
                    range,
                    source,
                    verum_common::span::FileId::new(0),
                )
                .is_some(),
                "Range outside source"
            );
            let include_proof = command
                .argument
                .get("include_proof")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            self.rpc(
                "verum/promoteToChecked",
                json!({"text_document":{"uri":uri},"range":range,"include_proof":include_proof}),
                true,
            )
            .await?
        } else if command.method == "textDocument/codeAction" {
            let range: tower_lsp::lsp_types::Range =
                serde_json::from_value(command.argument["range"].clone())
                    .context("Expected LSP range for codeAction")?;
            ensure!(
                verum_common::span_utils::lsp::lsp_range_to_span(
                    range,
                    source,
                    verum_common::span::FileId::new(0),
                )
                .is_some(),
                "Range outside source"
            );
            let context: tower_lsp::lsp_types::CodeActionContext =
                if command.argument.get("context").is_some_and(|v| !v.is_null()) {
                    serde_json::from_value(command.argument["context"].clone())
                        .context("Expected LSP codeAction context")?
                } else {
                    tower_lsp::lsp_types::CodeActionContext::default()
                };
            self.rpc(
                "textDocument/codeAction",
                json!({"textDocument":{"uri":uri},"range":range,"context":context}),
                true,
            )
            .await?
        } else if command.method == "textDocument/references" {
            let position: tower_lsp::lsp_types::Position =
                serde_json::from_value(command.argument["position"].clone())
                    .context("Expected LSP position for references")?;
            ensure!(
                verum_common::span_utils::lsp::lsp_position_to_offset(position, source)
                    .is_some(),
                "Position outside source"
            );
            let include_declaration = command
                .argument
                .get("includeDeclaration")
                .and_then(Value::as_bool)
                .unwrap_or(true);
            self.rpc(
                "textDocument/references",
                json!({
                    "textDocument":{"uri":uri},
                    "position":position,
                    "context":{"includeDeclaration":include_declaration}
                }),
                true,
            )
            .await?
        } else if command.method == "textDocument/rename" {
            let position: tower_lsp::lsp_types::Position =
                serde_json::from_value(command.argument["position"].clone())
                    .context("Expected LSP position for rename")?;
            ensure!(
                verum_common::span_utils::lsp::lsp_position_to_offset(position, source)
                    .is_some(),
                "Position outside source"
            );
            let new_name = command.argument["newName"]
                .as_str()
                .context("Expected newName for rename")?;
            ensure!(
                !new_name.is_empty()
                    && new_name
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_alphabetic() || c == '_')
                    && new_name.chars().all(|c| c.is_alphanumeric() || c == '_'),
                "Expected valid Verum identifier for rename"
            );
            self.rpc(
                "textDocument/rename",
                json!({"textDocument":{"uri":uri},"position":position,"newName":new_name}),
                true,
            )
            .await?
        } else if command.method == "textDocument/formatting" {
            let options: tower_lsp::lsp_types::FormattingOptions =
                serde_json::from_value(command.argument.clone())
                    .context("Expected formatting options")?;
            ensure!(
                (1..=16).contains(&options.tab_size),
                "Tab size must be between 1 and 16"
            );
            self.rpc(
                &command.method,
                json!({"textDocument":{"uri":uri},"options":options}),
                true,
            )
            .await?
        } else {
            let position = checked_position(&command.argument, source)?;
            self.rpc(
                &command.method,
                json!({"textDocument":{"uri":uri},"position":position}),
                true,
            )
            .await?
        };
        command.control.check()?;
        Ok(self.language_reply(&hash, source_mode, version, result))
    }
}

#[cfg(test)]
#[path = "../tests/language/cancellation.rs"]
mod cancellation_tests;
