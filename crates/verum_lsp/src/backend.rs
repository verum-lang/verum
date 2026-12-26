//! LSP backend implementation
//!
//! This is the main LSP server backend that handles all LSP protocol messages.

use tower_lsp::jsonrpc::Result;
use tower_lsp::lsp_types::*;
use tower_lsp::{Client, LanguageServer};

use sha2::{Digest, Sha256};
use std::path::PathBuf;
use std::sync::Arc;
use verum_ast::FileId;
use verum_common::{List, Map, Set, Text};

use crate::cbgr_hints::CbgrHintProvider;
use crate::code_actions;
use crate::completion;
use crate::diagnostics;
use crate::document::{
    DiagnosticSnapshot, DocumentStore, SymbolKind as VerumSymbolKind, UpdateTimings,
};
use crate::formatting;
use crate::hover;
use crate::lint_diagnostics::{self, LintSettings};
use crate::lsp_config::SharedLspConfig;
use crate::references;
use crate::refinement_validation::{
    InferRefinementParams, PromoteToCheckedParams, RefinementValidator, ValidateRefinementParams,
};
use crate::rename;
use crate::selection_range;
use crate::semantic_tokens::{SemanticTokenProvider, TokenTimings, filter_tokens_by_range};
use crate::workspace_index::WorkspaceIndex;

struct TokenSnapshot {
    file_id: FileId,
    version: i32,
    tokens: SemanticTokens,
}

struct TokenUpdate {
    current: Arc<TokenSnapshot>,
    previous: Option<Arc<TokenSnapshot>>,
}

/// At most one undelivered revision. Range requests can arrive many times
/// before the next full/delta request, whose base still belongs to the client.
#[derive(Default)]
struct TokenCache {
    delivered: Option<Arc<TokenSnapshot>>,
    viewport: Option<Arc<TokenSnapshot>>,
}

enum TokenInput {
    Cached(TokenUpdate),
    Changed {
        file_id: FileId,
        version: i32,
        source: Box<str>,
        previous: Option<Arc<TokenSnapshot>>,
    },
}

// VERUM_LOG=verum_lsp::latency=trace isolates timings from source-bearing logs.
fn latency_start() -> Option<std::time::Instant> {
    tracing::enabled!(target: "verum_lsp::latency", tracing::Level::TRACE)
        .then(std::time::Instant::now)
}

/// A document notification can be waiting for the previous project analysis
/// before it ever acquires the publication gate. Track that interval as well.
/// No DashMap guard may be kept across an await.
#[derive(Default)]
struct PendingText {
    writers: usize,
    readers: Option<tokio::sync::watch::Sender<()>>,
}

struct TextWrite<'a> {
    pending: &'a dashmap::DashMap<Url, PendingText>,
    uri: &'a Url,
}

impl Drop for TextWrite<'_> {
    fn drop(&mut self) {
        // Removing the last sender releases readers on success, rejected
        // changes, and cancellation before acquiring the project gate.
        self.pending.remove_if_mut(self.uri, |_, entry| {
            entry.writers -= 1;
            entry.writers == 0
        });
    }
}

/// On-demand navigation still checks for disk changes when no edit is
/// queued. Queries that only need open buffers can reuse the last verdict.
enum ProjectRead {
    OpenDocuments,
    RefreshDisk,
}

/// Only an explicit navigation request should interrupt the typing window.
/// Clients issue completion, hover and diagnostic pulls while typing.
enum ReadIntent {
    Automatic,
    Navigation,
}

mod checks;
use checks::Checks;

/// The main LSP backend.
pub struct Backend {
    library: Option<Arc<crate::library_metadata::LibraryMetadata>>,
    virtual_sources: std::sync::OnceLock<bool>,
    pub(crate) project: Arc<parking_lot::Mutex<crate::project_context::ProjectContext>>,
    pub(crate) project_gate: Arc<tokio::sync::Mutex<()>>,
    checks: Arc<Checks>,
    workers: parking_lot::Mutex<Option<tokio::task::JoinSet<()>>>,
    /// The LSP client (for sending messages back)
    client: Client,
    /// Document store (tracks open documents)
    pub(crate) documents: Arc<DocumentStore>,
    pending_text: Arc<dashmap::DashMap<Url, PendingText>>,
    /// Refinement validator
    refinement_validator: RefinementValidator,
    /// CBGR hints provider
    cbgr_hints: CbgrHintProvider,
    /// Semantic token provider
    semantic_provider: SemanticTokenProvider,
    /// Workspace-wide symbol index for cross-file navigation
    workspace_index: WorkspaceIndex,
    /// Cache for semantic token deltas
    semantic_token_cache: dashmap::DashMap<Url, TokenCache>,
    /// Shared, thread-safe view of the client's `initializationOptions`.
    /// Populated in `initialize` and read from every component that needs
    /// a configurable knob (refinement cache size, SMT timeout, etc.).
    config: Arc<SharedLspConfig>,
}

impl Drop for Backend {
    fn drop(&mut self) {
        self.stop_checks();
    }
}

impl Backend {
    fn source_library(&self) -> Option<&crate::library_metadata::LibraryMetadata> {
        self.virtual_sources
            .get()
            .copied()
            .unwrap_or_default()
            .then_some(())?;
        self.library.as_deref().filter(|lib| lib.sources.is_some())
    }

    fn source_text(&self, uri: &str) -> Option<&'static str> {
        self.source_library()?.sources.as_ref()?.text(uri)
    }

    pub(crate) async fn handle_stdlib_source(
        &self,
        params: serde_json::Value,
    ) -> Result<serde_json::Value> {
        let uri = params["uri"]
            .as_str()
            .ok_or_else(|| tower_lsp::jsonrpc::Error::invalid_params("Expected SDK source URI"))?;
        let text = self.source_text(uri).ok_or_else(|| {
            tower_lsp::jsonrpc::Error::invalid_params("Source unavailable in this SDK")
        })?;
        Ok(serde_json::json!({"uri":uri,"text":text,"languageId":"verum"}))
    }

    fn definition_at(
        &self,
        doc: &crate::DocumentState,
        uri: &Url,
        position: Position,
    ) -> Option<GotoDefinitionResponse> {
        use crate::goto_definition::{LocalResolution, resolve_definition};
        match resolve_definition(doc, position, uri) {
            LocalResolution::Found(result) => Some(result),
            LocalResolution::Unresolved => {
                let offset =
                    crate::position_utils::lsp_position_to_offset(position, &doc.text)? as u32;
                let link = doc
                    .api_docs()?
                    .links
                    .iter()
                    .find(|link| link.span.start <= offset && offset < link.span.end)?;
                let range = crate::position_utils::ast_span_to_range(&link.target, &doc.text);
                Some(GotoDefinitionResponse::Scalar(Location::new(
                    uri.clone(),
                    range,
                )))
            }
            LocalResolution::Qualified {
                module,
                name,
                types_only,
            } => self
                .source_library()?
                .export_location(&module, &name, types_only)
                .map(GotoDefinitionResponse::Scalar),
            LocalResolution::Member {
                owner,
                name,
                instance,
                call,
            } => {
                if !instance
                    && let Some(target) = self.source_library().and_then(|sdk| {
                        let path = crate::project_context::script_module_path(doc, owner.as_str());
                        sdk.export_location(path.as_ref().unwrap_or(&owner), &name, false)
                    })
                {
                    return Some(GotoDefinitionResponse::Scalar(target));
                }
                let mut target = crate::library_source::external(
                    self.source_library(),
                    doc,
                    uri,
                    None,
                    &owner,
                    true,
                )?;
                let member = |index: &crate::library_source::SourceIndex, source: &str| {
                    crate::goto_definition::member_in_source(
                        &index.module,
                        source,
                        target.range,
                        &name,
                        instance,
                        call,
                    )
                };
                target.range = if target.uri.scheme() == crate::library_source::SCHEME {
                    let sources = self.source_library()?.sources.as_ref()?;
                    let raw = target.uri.as_str();
                    member(sources.index(raw)?.as_ref(), sources.text(raw)?)?
                } else {
                    let source = doc
                        .diagnostic_sources
                        .values()
                        .find(|s| s.uri == target.uri)?;
                    member(source.index()?, &source.text)?
                };
                Some(GotoDefinitionResponse::Scalar(target))
            }
            LocalResolution::External { name, types_only } => crate::library_source::external(
                self.source_library(),
                doc,
                uri,
                Some(position),
                &name,
                types_only,
            )
            .map(GotoDefinitionResponse::Scalar),
        }
    }

    /// Create a new backend
    pub fn new(client: Client) -> Self {
        Self::with_library(client, None)
    }

    pub fn with_library(
        client: Client,
        library: Option<Arc<crate::library_metadata::LibraryMetadata>>,
    ) -> Self {
        Self::with_config(client, library, SharedLspConfig::new())
    }

    pub(crate) fn with_config(
        client: Client,
        library: Option<Arc<crate::library_metadata::LibraryMetadata>>,
        config: SharedLspConfig,
    ) -> Self {
        let config = Arc::new(config);
        let project = Arc::new(parking_lot::Mutex::new(
            crate::project_context::ProjectContext::with_library(library.clone()),
        ));
        let project_gate = Arc::new(tokio::sync::Mutex::new(()));
        let documents = Arc::new(DocumentStore::new());
        let pending_text = Arc::new(dashmap::DashMap::new());
        let checks = Arc::new(Checks::new(
            client.clone(),
            config.clone(),
            project.clone(),
            project_gate.clone(),
            documents.clone(),
            pending_text.clone(),
        ));
        Self {
            library,
            virtual_sources: Default::default(),
            project,
            project_gate,
            checks,
            workers: Default::default(),
            client,
            documents,
            pending_text,
            refinement_validator: RefinementValidator::new(),
            cbgr_hints: CbgrHintProvider::new(),
            semantic_provider: SemanticTokenProvider::new(),
            workspace_index: WorkspaceIndex::new(),
            semantic_token_cache: dashmap::DashMap::new(),
            config,
        }
    }

    /// Shared config accessor — used by test harnesses and outside callers.
    pub fn config(&self) -> &Arc<SharedLspConfig> {
        &self.config
    }

    /// Check whether semantic token delta cache holds an entry for `uri`.
    pub fn has_cached_semantic_tokens(&self, uri: &Url) -> bool {
        self.semantic_token_cache
            .get(uri)
            .is_some_and(|cache| cache.delivered.is_some())
    }

    async fn current_token_update(&self, uri: &Url) -> Result<Option<TokenUpdate>> {
        let started = latency_start();
        self.wait_for_text(uri).await?;
        let ready = started.map(|_| std::time::Instant::now());
        let mut timings = ready.map(TokenTimings::new);
        let update = self.semantic_update(uri, timings.as_mut())?;
        if let (Some(start), Some(ready), Some(update), Some(t)) =
            (started, ready, &update, timings)
        {
            tracing::trace!(
                target: "verum_lsp::latency",
                file_id = update.current.file_id.raw(),
                version = update.current.version,
                text_wait_us = (ready - start).as_micros() as u64,
                semantic_us = ready.elapsed().as_micros() as u64,
                snapshot_us = t.snapshot_us,
                parse_us = t.parse_us,
                classify_us = t.classify_us,
                release_us = t.release_us,
                publish_us = t.publish_us,
                cached = update.previous.as_ref().is_some_and(|p| Arc::ptr_eq(p, &update.current)),
                "semantic tokens"
            );
        }
        Ok(update)
    }

    /// Neither a document nor a cache shard may stay locked during parsing,
    /// range filtering, or the subsequent wire diff.
    fn token_input(&self, uri: &Url) -> Option<TokenInput> {
        self.documents.with_document(uri, |doc| {
            // A reopened document can reuse a version, never its FileId.
            let mut previous = None;
            if let Some(cache) = self.semantic_token_cache.get(uri) {
                previous = cache
                    .delivered
                    .as_ref()
                    .filter(|s| s.file_id == doc.file_id)
                    .cloned();
                if let Some(current) = previous
                    .iter()
                    .chain(cache.viewport.iter())
                    .find(|s| s.file_id == doc.file_id && s.version == doc.version)
                    .cloned()
                {
                    return TokenInput::Cached(TokenUpdate { current, previous });
                }
            }
            TokenInput::Changed {
                file_id: doc.file_id,
                version: doc.version,
                source: doc.text.as_str().into(),
                previous,
            }
        })
    }

    fn prepare_tokens(
        &self,
        input: TokenInput,
        timings: Option<&mut TokenTimings>,
    ) -> Result<TokenUpdate> {
        let (file_id, version, source, previous) = match input {
            TokenInput::Cached(update) => return Ok(update),
            TokenInput::Changed {
                file_id,
                version,
                source,
                previous,
            } => (file_id, version, source, previous),
        };
        let SemanticTokensResult::Tokens(mut tokens) = self
            .semantic_provider
            .compute_tokens(&source, file_id, None, timings)
        else {
            return Err(tower_lsp::jsonrpc::Error::internal_error());
        };
        tokens.result_id = Some(format!("{}:{}", file_id.raw(), version));
        let current = Arc::new(TokenSnapshot {
            file_id,
            version,
            tokens,
        });
        Ok(TokenUpdate { current, previous })
    }

    fn semantic_update(
        &self,
        uri: &Url,
        mut timings: Option<&mut TokenTimings>,
    ) -> Result<Option<TokenUpdate>> {
        let Some(input) = self.token_input(uri) else {
            return Ok(None);
        };
        if let Some(t) = timings.as_mut() {
            t.snapshot_us = t.lap_us();
        }
        let update = self.prepare_tokens(input, timings.as_deref_mut())?;
        let current = &update.current;
        // Publish under the same document read guard as the revision check.
        // A racing close must either evict this entry afterwards or make this
        // check fail. No reader of the token map is held across insert.
        let published = self.documents.with_document(uri, |doc| {
            if doc.file_id != current.file_id || doc.version != current.version {
                return false;
            }
            if !update
                .previous
                .as_ref()
                .is_some_and(|base| Arc::ptr_eq(base, current))
            {
                self.semantic_token_cache.insert(
                    uri.clone(),
                    TokenCache {
                        delivered: Some(Arc::clone(current)),
                        viewport: None,
                    },
                );
            }
            true
        });
        if published != Some(true) {
            return Err(tower_lsp::jsonrpc::Error::content_modified());
        }
        if let Some(t) = timings {
            t.publish_us = t.lap_us();
        }
        Ok(Some(update))
    }

    fn token_range(&self, uri: &Url, range: Range, input: TokenInput) -> Result<SemanticTokens> {
        if range.start >= range.end {
            let revision = match input {
                TokenInput::Cached(update) => (update.current.file_id, update.current.version),
                TokenInput::Changed {
                    file_id, version, ..
                } => (file_id, version),
            };
            if self
                .documents
                .with_document(uri, |doc| (doc.file_id, doc.version))
                != Some(revision)
            {
                return Err(tower_lsp::jsonrpc::Error::content_modified());
            }
            return Ok(SemanticTokens {
                result_id: None,
                data: Default::default(),
            });
        }
        let cold = matches!(input, TokenInput::Changed { .. });
        let current = self.prepare_tokens(input, None)?.current;
        let data = filter_tokens_by_range(&current.tokens.data, &range);
        let valid =
            self.documents.with_document(uri, |doc| {
                if doc.file_id != current.file_id || doc.version != current.version {
                    return false;
                }
                if cold {
                    let mut cache = self.semantic_token_cache.entry(uri.clone()).or_default();
                    // A concurrent full request may already have delivered this
                    // revision while this range was being computed.
                    if !cache.delivered.as_ref().is_some_and(|base| {
                        base.file_id == doc.file_id && base.version == doc.version
                    }) {
                        cache.viewport = Some(current);
                    }
                }
                true
            });
        if valid != Some(true) {
            return Err(tower_lsp::jsonrpc::Error::content_modified());
        }
        Ok(SemanticTokens {
            result_id: None,
            data,
        })
    }

    /// Number of disk reads performed by `ProjectContext` across refreshes.
    pub fn project_disk_read_count(&self) -> u64 {
        self.project.lock().disk_read_count()
    }

    /// Number of project refreshes performed by `ProjectContext`.
    pub fn project_refresh_count(&self) -> u64 {
        self.project.lock().refresh_count()
    }

    /// Number of documents with pending text notifications.
    pub fn pending_text_document_count(&self) -> usize {
        self.pending_text.len()
    }

    /// Number of currently open documents tracked in `DocumentStore`.
    pub fn open_document_count(&self) -> usize {
        self.documents.document_count()
    }

    /// Configure maximum `.vr` files scanned by `ProjectContext` before entering
    /// sticky oversized-workspace protection.
    pub fn set_project_source_limit(&self, limit: usize) {
        self.project.lock().set_source_limit(limit);
    }

    /// Hosts serialize a request's document synchronization and analysis under
    /// one control. Clearing it restores the shared per-refresh budget.
    pub fn set_analysis_control(&self, control: Option<crate::AnalysisControl>) {
        self.project.lock().set_analysis_control(control);
    }

    pub(crate) fn uri_in_active_project(&self, uri: &Url) -> bool {
        let guard = self.project.lock();
        let Some(root) = guard.root() else {
            return false;
        };
        let Ok(path) = uri.to_file_path() else {
            return false;
        };
        if path.starts_with(root) {
            return true;
        }
        path.canonicalize()
            .ok()
            .zip(root.canonicalize().ok())
            .is_some_and(|(p, r)| p.starts_with(r))
    }

    pub(crate) fn refresh_project(&self) {
        self.checks.refresh_project();
    }

    /// Recover an embedded client after its file watcher loses changes.
    /// Keep open editor overlays authoritative while forgetting disk state.
    pub async fn rescan_workspace(&self) {
        let guard = self.project_gate.clone().lock_owned().await;
        self.project.lock().invalidate_disk_cache();
        self.refresh_project();
        self.running_checks()
            .publish_project_diagnostics(guard)
            .await;
    }

    /// Start lazily, as embedders can construct the backend outside a runtime.
    /// The session owns both tasks, which hold no reference back to the backend.
    fn running_checks(&self) -> &Checks {
        self.workers
            .lock()
            .get_or_insert_with(|| self.checks.start());
        &self.checks
    }

    fn stop_checks(&self) {
        self.workers.lock().take();
        if let Some(control) = self.checks.interactive_check.lock().take() {
            control.cancel();
        }
    }

    /// Refresh project analysis while preserving the warm `ProjectContext`
    /// cache and open-document diagnostics when a request is cancelled by its
    /// `AnalysisControl` deadline or caller drop (T5585).
    pub(crate) fn refresh_project_checked(
        &self,
    ) -> std::result::Result<(), tower_lsp::jsonrpc::Error> {
        let result = self.project.lock().refresh(&self.documents);
        if let Err(error) = result {
            if error
                .downcast_ref::<verum_types::TypeError>()
                .is_some_and(|e| matches!(e, verum_types::TypeError::AnalysisCancelled))
            {
                return Err(tower_lsp::jsonrpc::Error::request_cancelled());
            }
            self.checks.invalidate_project_documents(&error);
        }
        Ok(())
    }

    fn queue_text_write<'a>(&'a self, uri: &'a Url) -> TextWrite<'a> {
        let mut pending = self.pending_text.entry(uri.clone()).or_default();
        pending.writers += 1;
        if let Some(readers) = &pending.readers {
            // A new edit supersedes a waiting request. Do not keep a reader
            // waiting indefinitely while the user continues typing.
            readers.send_replace(());
        }
        // Register before interrupting. A worker just acquiring the project
        // gate must either see this writer or have installed its control.
        drop(pending);
        if let Some(check) = self.checks.interactive_check.lock().take() {
            check.cancel();
        }
        TextWrite {
            pending: &self.pending_text,
            uri,
        }
    }

    async fn wait_for_text(&self, uri: &Url) -> Result<()> {
        let reader = self.pending_text.get_mut(uri).map(|mut pending| {
            pending
                .readers
                .get_or_insert_with(|| tokio::sync::watch::channel(()).0)
                .subscribe()
        });
        if let Some(mut changes) = reader
            && changes.changed().await.is_ok()
        {
            return Err(tower_lsp::jsonrpc::Error::content_modified());
        }
        Ok(())
    }

    /// A reparse invalidates imported bindings and inferred types. Readers
    /// that need them may join a scheduled check, but must not keep the
    /// project locked or return positions from a later revision while waiting.
    async fn analysed_revision(&self, uri: &Url) -> Result<tokio::sync::MutexGuard<'_, ()>> {
        self.read_revision(uri, ProjectRead::OpenDocuments, ReadIntent::Automatic)
            .await
    }

    async fn read_revision(
        &self,
        uri: &Url,
        mode: ProjectRead,
        intent: ReadIntent,
    ) -> Result<tokio::sync::MutexGuard<'_, ()>> {
        let mut guard = self.project_gate.lock().await;
        if uri.scheme() == crate::library_source::SCHEME {
            return Ok(guard);
        }
        if matches!(intent, ReadIntent::Navigation) {
            self.checks.expedite_edit(&guard);
        }
        let mut wave = self.checks.diagnostic_generation.subscribe();
        if wave.borrow_and_update().is_none() {
            if matches!(mode, ProjectRead::RefreshDisk) {
                self.refresh_project();
            }
            return Ok(guard);
        }
        let identity = || {
            self.documents
                .with_document(uri, |d| (d.file_id, d.version))
        };
        let revision = identity();
        // Multiple readers share the worker's verdict. A keystroke in a
        // sibling document must not trigger a synchronous check per reader.
        let deadline = tokio::time::Instant::now() + crate::ANALYSIS_TIMEOUT;
        loop {
            drop(guard);
            if !matches!(
                tokio::time::timeout_at(deadline, wave.changed()).await,
                Ok(Ok(()))
            ) {
                return Err(tower_lsp::jsonrpc::Error::request_cancelled());
            }
            guard = self.project_gate.lock().await;
            if identity() != revision {
                return Err(tower_lsp::jsonrpc::Error::content_modified());
            }
            if wave.borrow_and_update().is_none() {
                return Ok(guard);
            }
        }
    }

    /// Index a document in the workspace index
    fn index_document_in_workspace(&self, uri: &Url) {
        self.documents.with_document(uri, |doc| {
            if let Some(module) = &doc.module {
                self.workspace_index.index_document(uri, module, &doc.text);
            } else {
                self.workspace_index.clear_document(uri);
            }
        });
    }

    /// Run an async block wrapped in `$/progress` begin/report/end
    /// notifications so the client can show a spinner.
    ///
    /// The `token` must be unique per concurrent operation. If the client
    /// hasn't negotiated `window.workDoneProgress` the notifications are
    /// silently dropped by tower-lsp.
    async fn with_progress<F, Fut, R>(&self, title: &str, token: &str, work: F) -> R
    where
        F: FnOnce() -> Fut,
        Fut: std::future::Future<Output = R>,
    {
        let token = NumberOrString::String(token.to_string());

        // Begin
        self.client
            .send_notification::<tower_lsp::lsp_types::notification::Progress>(ProgressParams {
                token: token.clone(),
                value: ProgressParamsValue::WorkDone(WorkDoneProgress::Begin(
                    WorkDoneProgressBegin {
                        title: title.to_string(),
                        cancellable: Some(false),
                        message: None,
                        percentage: None,
                    },
                )),
            })
            .await;

        let result = work().await;

        // End
        self.client
            .send_notification::<tower_lsp::lsp_types::notification::Progress>(ProgressParams {
                token,
                value: ProgressParamsValue::WorkDone(WorkDoneProgress::End(WorkDoneProgressEnd {
                    message: None,
                })),
            })
            .await;

        result
    }

    fn classify_watched_path(
        path: &std::path::Path,
        project_root: Option<&std::path::Path>,
    ) -> Option<bool> {
        let rel = project_root
            .and_then(|root| {
                path.strip_prefix(root).ok().or_else(|| {
                    path.canonicalize()
                        .ok()
                        .zip(root.canonicalize().ok())
                        .and_then(|(p, r)| p.strip_prefix(r).ok().map(std::path::Path::to_path_buf))
                        .as_deref()
                        .map(|_| std::path::Path::new(""))
                })
            })
            .filter(|p| !p.as_os_str().is_empty());
        let check_path: std::borrow::Cow<'_, std::path::Path> = if let Some(r) = rel {
            std::borrow::Cow::Borrowed(r)
        } else if let Some(root) = project_root {
            if let (Ok(cp), Ok(cr)) = (path.canonicalize(), root.canonicalize()) {
                if let Ok(stripped) = cp.strip_prefix(&cr) {
                    std::borrow::Cow::Owned(stripped.to_path_buf())
                } else {
                    std::borrow::Cow::Borrowed(path)
                }
            } else {
                std::borrow::Cow::Borrowed(path)
            }
        } else {
            std::borrow::Cow::Borrowed(path)
        };
        for comp in check_path.components() {
            let std::path::Component::Normal(part) = comp else {
                continue;
            };
            let s = part.to_string_lossy();
            if s.starts_with('.')
                || matches!(s.as_ref(), "target" | "node_modules" | "build" | "dist")
            {
                return None;
            }
        }
        let file_name = path.file_name().and_then(|n| n.to_str())?;
        if matches!(file_name, "Verum.toml" | "verum.toml") {
            return Some(true);
        }
        if path.extension().and_then(|e| e.to_str()) == Some("vr") {
            return Some(false);
        }
        None
    }
}

#[tower_lsp::async_trait]
impl LanguageServer for Backend {
    async fn initialize(&self, params: InitializeParams) -> Result<InitializeResult> {
        let opted_in = params
            .initialization_options
            .as_ref()
            .and_then(|opts| opts["verumStdlibSource"].as_bool())
            .unwrap_or(false);
        let _ = self.virtual_sources.set(opted_in);
        // Initialize workspace index from workspace root
        if let Some(root_uri) = params.root_uri.as_ref() {
            if let Ok(root_path) = root_uri.to_file_path() {
                self.workspace_index.initialize(&root_path);
                self.project
                    .lock()
                    .configure(root_path, params.initialization_options.as_ref());
            }
        } else if let Some(root_path_str) = {
            #[allow(deprecated)]
            params.root_path.as_ref()
        } {
            let root_path = std::path::PathBuf::from(root_path_str);
            self.workspace_index.initialize(&root_path);
            self.project
                .lock()
                .configure(root_path, params.initialization_options.as_ref());
        }

        // Merge every `initializationOptions` key the client sends into the
        // shared config. Individual components then read the relevant knob
        // lazily — see `refinement_validator.rs` and `cbgr_hints.rs`.
        if let Some(opts) = params.initialization_options.as_ref() {
            self.config.apply_json(opts);
        }
        let cfg = self.config.snapshot();

        // Apply immediately-propagated knobs to stateful components.
        // Master switch — CBGR inlay hints visible in the editor.
        self.cbgr_hints
            .set_enabled(cfg.cbgr_show_optimization_hints);
        // Verbosity gate — when on, hint tooltips include the
        // per-tier reason text (escape kind, dominator status,
        // etc.) instead of just the timing summary. Wires the
        // previously-inert `cbgr_enable_profiling` LspConfig flag
        // so users that opt into profiling see why the analyzer
        // chose each tier, not just the cost.
        self.cbgr_hints
            .set_detailed_hints(cfg.cbgr_enable_profiling);
        self.refinement_validator.apply_config(&cfg);

        tracing::info!(
            "Verum LSP init: refinement={}, mode={}, engine={}, cache={}@{}s, cbgr_hints={}",
            cfg.enable_refinement_validation,
            cfg.validation_mode.as_str(),
            cfg.verification_engine.as_str(),
            cfg.cache_max_entries,
            cfg.cache_ttl.as_secs(),
            cfg.cbgr_show_optimization_hints,
        );

        Ok(InitializeResult {
            server_info: Some(ServerInfo {
                name: "verum-lsp".to_string(),
                version: Some(env!("CARGO_PKG_VERSION").to_string()),
            }),
            capabilities: ServerCapabilities {
                text_document_sync: Some(TextDocumentSyncCapability::Options(
                    TextDocumentSyncOptions {
                        open_close: Some(true),
                        change: Some(TextDocumentSyncKind::INCREMENTAL),
                        will_save: None,
                        will_save_wait_until: None,
                        save: Some(TextDocumentSyncSaveOptions::SaveOptions(SaveOptions {
                            include_text: Some(false),
                        })),
                    },
                )),
                completion_provider: Some(CompletionOptions {
                    resolve_provider: Some(true),
                    trigger_characters: Some(vec![
                        ".".to_string(),
                        ":".to_string(),
                        " ".to_string(),
                        "@".to_string(), // Trigger attribute completion
                    ]),
                    all_commit_characters: None,
                    work_done_progress_options: WorkDoneProgressOptions::default(),
                    completion_item: None,
                }),
                hover_provider: Some(HoverProviderCapability::Simple(true)),
                definition_provider: Some(OneOf::Left(true)),
                references_provider: Some(OneOf::Left(true)),
                rename_provider: Some(OneOf::Right(RenameOptions {
                    prepare_provider: Some(true),
                    work_done_progress_options: WorkDoneProgressOptions::default(),
                })),
                document_formatting_provider: Some(OneOf::Left(true)),
                document_range_formatting_provider: Some(OneOf::Left(true)),
                document_on_type_formatting_provider: Some(DocumentOnTypeFormattingOptions {
                    first_trigger_character: "}".to_string(),
                    more_trigger_character: Some(vec![
                        ";".to_string(),
                        "\n".to_string(),
                        ">".to_string(), // for |> pipeline alignment
                    ]),
                }),
                code_action_provider: Some(CodeActionProviderCapability::Options(
                    CodeActionOptions {
                        code_action_kinds: Some(vec![
                            CodeActionKind::QUICKFIX,
                            CodeActionKind::REFACTOR,
                            CodeActionKind::REFACTOR_EXTRACT,
                        ]),
                        work_done_progress_options: WorkDoneProgressOptions::default(),
                        resolve_provider: Some(false),
                    },
                )),
                // Inlay hints for CBGR cost annotations and type inference
                inlay_hint_provider: Some(OneOf::Right(InlayHintServerCapabilities::Options(
                    InlayHintOptions {
                        work_done_progress_options: WorkDoneProgressOptions::default(),
                        resolve_provider: Some(false),
                    },
                ))),
                // Document symbols for outline view
                document_symbol_provider: Some(OneOf::Left(true)),
                // Workspace symbols for global search
                workspace_symbol_provider: Some(OneOf::Left(true)),
                // Signature help for function parameters
                signature_help_provider: Some(SignatureHelpOptions {
                    trigger_characters: Some(vec!["(".to_string(), ",".to_string()]),
                    retrigger_characters: Some(vec![",".to_string()]),
                    work_done_progress_options: WorkDoneProgressOptions::default(),
                }),
                // Semantic tokens for Verum-specific syntax highlighting (with delta support)
                semantic_tokens_provider: Some(
                    SemanticTokensServerCapabilities::SemanticTokensOptions(
                        SemanticTokensOptions {
                            work_done_progress_options: WorkDoneProgressOptions::default(),
                            legend: SemanticTokenProvider::legend(),
                            range: Some(true),
                            full: Some(SemanticTokensFullOptions::Delta { delta: Some(true) }),
                        },
                    ),
                ),
                // Folding ranges for code folding
                folding_range_provider: Some(FoldingRangeProviderCapability::Simple(true)),
                // Call hierarchy for navigating call chains
                call_hierarchy_provider: Some(CallHierarchyServerCapability::Simple(true)),
                // Go to type definition
                type_definition_provider: Some(TypeDefinitionProviderCapability::Simple(true)),
                // Go to implementation
                implementation_provider: Some(ImplementationProviderCapability::Simple(true)),
                // Go to declaration
                declaration_provider: Some(DeclarationCapability::Simple(true)),
                // Document highlight (same-symbol highlighting)
                document_highlight_provider: Some(OneOf::Left(true)),
                // Code lens
                code_lens_provider: Some(CodeLensOptions {
                    resolve_provider: Some(true),
                }),
                // Selection ranges
                selection_range_provider: Some(SelectionRangeProviderCapability::Simple(true)),
                // Linked editing
                linked_editing_range_provider: Some(LinkedEditingRangeServerCapabilities::Simple(
                    true,
                )),
                // Document links for mount statements
                document_link_provider: Some(DocumentLinkOptions {
                    resolve_provider: Some(false),
                    work_done_progress_options: WorkDoneProgressOptions::default(),
                }),
                // Workspace capabilities
                workspace: Some(WorkspaceServerCapabilities {
                    workspace_folders: Some(WorkspaceFoldersServerCapabilities {
                        supported: Some(true),
                        change_notifications: Some(OneOf::Left(true)),
                    }),
                    file_operations: None,
                }),
                // Inline values for debugging
                inline_value_provider: Some(OneOf::Left(true)),
                // Diagnostic pull model
                diagnostic_provider: Some(DiagnosticServerCapabilities::Options(
                    DiagnosticOptions {
                        identifier: Some("verum".to_string()),
                        inter_file_dependencies: true,
                        workspace_diagnostics: false,
                        work_done_progress_options: WorkDoneProgressOptions::default(),
                    },
                )),
                experimental: self
                    .source_library()
                    .map(|_| serde_json::json!({"verumStdlibSource":true})),
                // NOTE: no execute_command_provider.
                // `verum.runFile` / `verum.runTest` / `verum.verifyFunction` are
                // code-lens command ids handled entirely by the VS Code client
                // (see vscode-extension/src/extension.ts). Declaring them here
                // would make vscode-languageclient's ExecuteCommandFeature try
                // to register the same command ids a second time at init time,
                // which throws "command 'verum.runFile' already exists" and
                // crashes the LSP client into a restart loop.
                ..ServerCapabilities::default()
            },
        })
    }

    async fn initialized(&self, _params: InitializedParams) {
        tracing::info!("Verum LSP server initialized");

        // Scan workspace under a progress spinner so large projects
        // show feedback in the editor status bar.
        if !self.workspace_index.is_initialized()
            && let Ok(cwd) = std::env::current_dir()
        {
            let idx = &self.workspace_index;
            self.with_progress("Indexing Verum workspace", "verum/index", || async {
                idx.initialize(&cwd);
            })
            .await;
        }

        self.client
            .log_message(MessageType::INFO, "Verum LSP server initialized")
            .await;
    }

    async fn shutdown(&self) -> Result<()> {
        tracing::info!("Shutting down Verum LSP server");
        self.stop_checks();
        Ok(())
    }

    async fn did_open(&self, params: DidOpenTextDocumentParams) {
        let write = self.queue_text_write(&params.text_document.uri);
        let project = self.project_gate.clone().lock_owned().await;
        if params.text_document.uri.scheme() == crate::library_source::SCHEME {
            if let Some(text) = self.source_text(params.text_document.uri.as_str()) {
                self.documents.open_with_source_mode_deferred(
                    params.text_document.uri.clone(),
                    text.to_owned(),
                    params.text_document.version,
                    verum_common::source_mode::SourceMode::Source,
                );
            }
            return;
        }
        tracing::debug!("Document opened: {}", params.text_document.uri);
        let in_project = self.uri_in_active_project(&params.text_document.uri);
        let source_mode = verum_common::source_mode::SourceMode::from_language_id(
            &params.text_document.language_id,
        );
        if in_project {
            self.documents.open_with_source_mode_deferred(
                params.text_document.uri.clone(),
                params.text_document.text,
                params.text_document.version,
                source_mode,
            );
        } else {
            self.documents.open_with_source_mode(
                params.text_document.uri.clone(),
                params.text_document.text,
                params.text_document.version,
                source_mode,
            );
        }

        // Index document in workspace index
        self.index_document_in_workspace(&params.text_document.uri);
        drop(write);
        self.refresh_project();
        self.running_checks()
            .publish_project_diagnostics(project)
            .await;
    }

    async fn did_change(&self, params: DidChangeTextDocumentParams) {
        if params.text_document.uri.scheme() == crate::library_source::SCHEME {
            return;
        }
        let started = latency_start();
        let write = self.queue_text_write(&params.text_document.uri);
        let project = self.project_gate.clone().lock_owned().await;
        let mut timings = started.map(|_| UpdateTimings::new(std::time::Instant::now()));
        tracing::debug!("Document changed: {}", params.text_document.uri);
        let in_project = self.uri_in_active_project(&params.text_document.uri);
        let apply_result = self.documents.try_apply_changes_with_check(
            &params.text_document.uri,
            params.content_changes,
            params.text_document.version,
            !in_project,
            timings.as_mut(),
        );
        if let Err(error) = apply_result {
            tracing::warn!(%error, uri = %params.text_document.uri, "Refused document change");
            return;
        }

        // Re-index document in workspace index
        let indexing = started.map(|_| std::time::Instant::now());
        self.index_document_in_workspace(&params.text_document.uri);
        drop(write);

        if let (Some(start), Some(t), Some(indexing)) = (started, timings, indexing) {
            let ready = std::time::Instant::now();
            tracing::trace!(
                target: "verum_lsp::latency",
                version = params.text_document.version,
                queue_us = (t.acquired - start).as_micros() as u64,
                update_us = (ready - t.acquired).as_micros() as u64,
                apply_us = t.apply_us,
                retire_us = t.retire_us,
                document_parse_us = t.document_parse_us,
                symbols_us = t.symbols_us,
                typecheck_us = t.typecheck_us,
                diagnostics_us = t.diagnostics_us,
                index_us = (ready - indexing).as_micros() as u64,
                parsed = t.parsed,
                "document change"
            );
        }

        if in_project {
            self.running_checks().schedule_edit(project);
        } else {
            self.refresh_project();
            self.running_checks()
                .publish_project_diagnostics(project)
                .await;
        }
    }

    async fn did_save(&self, params: DidSaveTextDocumentParams) {
        if params.text_document.uri.scheme() == crate::library_source::SCHEME {
            return;
        }
        let project = self.project_gate.clone().lock_owned().await;
        tracing::debug!("Document saved: {}", params.text_document.uri);

        if let Ok(path) = params.text_document.uri.to_file_path() {
            self.project.lock().invalidate_disk_path(&path);
        }

        // Re-index on save
        self.index_document_in_workspace(&params.text_document.uri);

        self.refresh_project();
        self.running_checks()
            .publish_project_diagnostics(project)
            .await;
    }

    async fn did_close(&self, params: DidCloseTextDocumentParams) {
        let uri = params.text_document.uri;
        let write = self.queue_text_write(&uri);
        let project = self.project_gate.clone().lock_owned().await;
        if uri.scheme() == crate::library_source::SCHEME {
            self.documents.close(&uri);
            self.semantic_token_cache.remove(&uri);
            return;
        }
        tracing::debug!("Document closed: {}", uri);
        let version = self.documents.with_document(&uri, |doc| doc.version);
        self.documents.close(&uri);
        self.semantic_token_cache.remove(&uri);
        drop(write);
        if let Ok(path) = uri.to_file_path() {
            self.project.lock().invalidate_disk_path(&path);
        }
        self.workspace_index.clear_document(&uri);

        // Clear diagnostics
        self.client
            .publish_diagnostics(uri.clone(), vec![], version)
            .await;
        self.refresh_project();
        self.running_checks()
            .publish_project_diagnostics(project)
            .await;
    }

    async fn completion(&self, params: CompletionParams) -> Result<Option<CompletionResponse>> {
        let uri = params.text_document_position.text_document.uri;
        let _guard = self
            .read_revision(&uri, ProjectRead::RefreshDisk, ReadIntent::Automatic)
            .await?;
        let position = params.text_document_position.position;

        tracing::debug!("Completion requested at {}:{}", uri, position.line);

        let completions = self
            .documents
            .with_document(&uri, |doc| completion::complete_at_position(doc, position))
            .unwrap_or_default();

        if completions.is_empty() {
            Ok(None)
        } else {
            // Stamp the document URI into every item that carries a resolve payload
            // so the resolve handler can look up the symbol table.
            let uri_str = uri.to_string();
            let items: Vec<CompletionItem> = completions
                .into_iter()
                .map(|mut item| {
                    if let Some(data) = item.data.as_ref() {
                        if data.get("name").is_some() && data.get("uri").is_none() {
                            let name = data["name"].as_str().unwrap_or("").to_string();
                            item.data = Some(serde_json::json!({
                                "uri": uri_str,
                                "name": name,
                            }));
                        }
                    }
                    item
                })
                .collect();
            Ok(Some(CompletionResponse::Array(items)))
        }
    }

    async fn hover(&self, params: HoverParams) -> Result<Option<Hover>> {
        let uri = params.text_document_position_params.text_document.uri;
        let _guard = self
            .read_revision(&uri, ProjectRead::RefreshDisk, ReadIntent::Automatic)
            .await?;
        let position = params.text_document_position_params.position;

        tracing::debug!("Hover requested at {}:{}", uri, position.line);

        let cbgr = &self.cbgr_hints;
        Ok(self
            .documents
            .with_document(&uri, |doc| {
                let ordinary = hover::hover_at_position(doc, Some(cbgr), position);
                let Some(GotoDefinitionResponse::Scalar(target)) =
                    self.definition_at(doc, &uri, position)
                else {
                    return ordinary;
                };
                if target.uri == uri {
                    let compatible = doc
                        .word_at_position(position)
                        .and_then(|name| doc.get_symbol(&name))
                        .is_none_or(|symbol| hover::describes_target(doc, symbol, target.range));
                    let context = if compatible { ordinary.clone() } else { None };
                    return hover::documented(context, doc.api_docs(), &doc.text, target.range)
                        .or(ordinary);
                }
                // A flat same-name symbol in the consumer can describe a
                // different declaration. The defining source is authoritative.
                if let Some(source) = doc
                    .diagnostic_sources
                    .values()
                    .find(|s| s.uri == target.uri)
                {
                    return hover::documented(
                        None,
                        source
                            .index()
                            .map(|index| index.documentation(&source.text)),
                        &source.text,
                        target.range,
                    )
                    .or(ordinary);
                }
                if let Some(sources) = self.source_library().and_then(|lib| lib.sources.as_ref())
                    && let Some(text) = sources.text(target.uri.as_str())
                {
                    return hover::documented(
                        None,
                        sources
                            .index(target.uri.as_str())
                            .as_ref()
                            .map(|index| index.documentation(text)),
                        text,
                        target.range,
                    )
                    .or(ordinary);
                }
                ordinary
            })
            .flatten())
    }

    async fn goto_definition(
        &self,
        params: GotoDefinitionParams,
    ) -> Result<Option<GotoDefinitionResponse>> {
        let uri = params.text_document_position_params.text_document.uri;
        let _guard = self
            .read_revision(&uri, ProjectRead::RefreshDisk, ReadIntent::Navigation)
            .await?;
        let position = params.text_document_position_params.position;

        tracing::debug!("Go to definition requested at {}:{}", uri, position.line);
        Ok(self
            .documents
            .with_document(&uri, |doc| self.definition_at(doc, &uri, position))
            .flatten())
    }

    async fn references(&self, params: ReferenceParams) -> Result<Option<Vec<Location>>> {
        let uri = params.text_document_position.text_document.uri;
        let _guard = self
            .read_revision(&uri, ProjectRead::RefreshDisk, ReadIntent::Navigation)
            .await?;
        let position = params.text_document_position.position;
        let include_declaration = params.context.include_declaration;

        tracing::debug!("Find references requested at {}:{}", uri, position.line);

        // Resolve names and collect uses in one project revision.
        let locations = crate::workspace_index::find_references_cross_file(
            &self.documents,
            &self.workspace_index,
            &uri,
            position,
            include_declaration,
        );

        if locations.is_empty() {
            Ok(None)
        } else {
            Ok(Some(locations))
        }
    }

    async fn prepare_rename(
        &self,
        params: TextDocumentPositionParams,
    ) -> Result<Option<PrepareRenameResponse>> {
        let uri = params.text_document.uri;
        if uri.scheme() == crate::library_source::SCHEME {
            return Ok(None);
        }
        let position = params.position;

        tracing::debug!("Prepare rename requested at {}:{}", uri, position.line);

        Ok(self
            .documents
            .with_document(&uri, |doc| rename::prepare_rename(doc, position))
            .flatten())
    }

    async fn rename(&self, params: RenameParams) -> Result<Option<WorkspaceEdit>> {
        let uri = params.text_document_position.text_document.uri;
        if uri.scheme() == crate::library_source::SCHEME {
            return Ok(None);
        }
        let _guard = self
            .read_revision(&uri, ProjectRead::RefreshDisk, ReadIntent::Navigation)
            .await?;
        let position = params.text_document_position.position;
        let new_name = params.new_name;

        tracing::debug!(
            "Rename requested at {}:{} to {}",
            uri,
            position.line,
            new_name
        );

        // Resolve names and collect uses in one project revision.
        Ok(crate::workspace_index::rename_in_project(
            &self.documents,
            &self.workspace_index,
            &uri,
            position,
            new_name,
            Some(&mut self.project.lock()),
        ))
    }

    async fn completion_resolve(&self, mut item: CompletionItem) -> Result<CompletionItem> {
        tracing::debug!("Completion resolve requested for: {}", item.label);

        // If the item has data with uri+name, look up full docs
        if let Some(data) = &item.data {
            if let (Some(uri_str), Some(name)) = (
                data.get("uri").and_then(|v| v.as_str()),
                data.get("name").and_then(|v| v.as_str()),
            ) {
                if let Ok(uri) = Url::parse(uri_str) {
                    let _project = self.analysed_revision(&uri).await?;
                    self.documents.with_document(&uri, |doc| {
                        if let Some(symbol) = doc.get_symbol(name) {
                            if let Some(docs) = &symbol.docs {
                                item.documentation =
                                    Some(Documentation::MarkupContent(MarkupContent {
                                        kind: MarkupKind::Markdown,
                                        value: docs.clone(),
                                    }));
                            }
                            if let Some(ty) = &symbol.ty {
                                item.detail = Some(ty.to_string());
                            }
                        }
                    });
                }
            }
        }

        Ok(item)
    }

    async fn code_lens_resolve(&self, mut lens: CodeLens) -> Result<CodeLens> {
        tracing::debug!("Code lens resolve requested");

        // If the lens has data with uri+name, compute reference count
        if let Some(data) = &lens.data {
            if let (Some(uri_str), Some(name)) = (
                data.get("uri").and_then(|v| v.as_str()),
                data.get("name").and_then(|v| v.as_str()),
            ) {
                if let Ok(uri) = Url::parse(uri_str) {
                    let ref_count = self
                        .documents
                        .with_document(&uri, |doc| count_references_excluding_def(doc, name, &uri))
                        .unwrap_or(0);

                    lens.command = Some(Command {
                        title: format!(
                            "{} reference{}",
                            ref_count,
                            if ref_count == 1 { "" } else { "s" }
                        ),
                        command: "editor.action.findReferences".to_string(),
                        arguments: Some(vec![
                            serde_json::json!(uri_str),
                            serde_json::json!({
                                "lineNumber": lens.range.start.line,
                                "column": lens.range.start.character
                            }),
                        ]),
                    });
                }
            }
        }

        Ok(lens)
    }

    async fn semantic_tokens_full_delta(
        &self,
        params: SemanticTokensDeltaParams,
    ) -> Result<Option<SemanticTokensFullDeltaResult>> {
        let Some(update) = self.current_token_update(&params.text_document.uri).await? else {
            return Ok(None);
        };
        let current = &update.current.tokens;
        let Some(previous) = update.previous.filter(|snapshot| {
            snapshot.tokens.result_id.as_deref() == Some(params.previous_result_id.as_str())
        }) else {
            return Ok(Some(SemanticTokensFullDeltaResult::Tokens(current.clone())));
        };
        let edits = if Arc::ptr_eq(&previous, &update.current) {
            Vec::new()
        } else {
            compute_semantic_token_edits(&previous.tokens.data, &current.data)
        };
        Ok(Some(SemanticTokensFullDeltaResult::TokensDelta(
            SemanticTokensDelta {
                result_id: current.result_id.clone(),
                edits,
            },
        )))
    }

    async fn formatting(&self, params: DocumentFormattingParams) -> Result<Option<Vec<TextEdit>>> {
        let uri = params.text_document.uri;
        if uri.scheme() == crate::library_source::SCHEME {
            return Ok(None);
        }

        tracing::debug!("Format document requested: {}", uri);

        // One canonical formatter. Failure is an error with no edits, never a
        // switch to a second implementation with different source semantics.
        let Some(text) = self.documents.with_document(&uri, |doc| doc.text.clone()) else {
            return Ok(None);
        };
        let filename = uri.to_file_path().ok().map(|p| p.display().to_string());
        let formatted =
            crate::cli_format::format_via_cli(&text, &self.config.fmt_settings(), filename.as_deref())
                .await
                .map_err(|cause| {
                    let mut error = tower_lsp::jsonrpc::Error::internal_error();
                    error.message = format!("Formatting failed: {cause:#}").into();
                    error
                })?;
        let Some(formatted) = formatted else {
            return Ok(None);
        };
        let edits = crate::cli_format::diff_to_text_edits(&text, &formatted);
        Ok((!edits.is_empty()).then(|| edits.into_iter().collect()))
    }

    async fn range_formatting(
        &self,
        params: DocumentRangeFormattingParams,
    ) -> Result<Option<Vec<TextEdit>>> {
        let uri = params.text_document.uri;
        if uri.scheme() == crate::library_source::SCHEME {
            return Ok(None);
        }
        let range = params.range;

        tracing::debug!("Format range requested: {}", uri);

        let edits = self
            .documents
            .with_document(&uri, |doc| formatting::format_range(&doc.text, range))
            .unwrap_or_default();

        if edits.is_empty() {
            Ok(None)
        } else {
            Ok(Some(edits.into_iter().collect()))
        }
    }

    async fn on_type_formatting(
        &self,
        params: DocumentOnTypeFormattingParams,
    ) -> Result<Option<Vec<TextEdit>>> {
        let uri = params.text_document_position.text_document.uri;
        if uri.scheme() == crate::library_source::SCHEME {
            return Ok(None);
        }
        let position = params.text_document_position.position;
        let ch = params.ch.chars().next().unwrap_or(' ');

        tracing::debug!("Format on type requested: {} at {}", ch, uri);

        let edits = self
            .documents
            .with_document(&uri, |doc| {
                formatting::format_on_type(&doc.text, position, ch)
            })
            .unwrap_or_default();

        if edits.is_empty() {
            Ok(None)
        } else {
            Ok(Some(edits.into_iter().collect()))
        }
    }

    async fn code_action(&self, params: CodeActionParams) -> Result<Option<CodeActionResponse>> {
        let uri = params.text_document.uri;
        if uri.scheme() == crate::library_source::SCHEME {
            return Ok(None);
        }
        let range = params.range;
        let context = params.context;

        tracing::debug!("Code actions requested: {}", uri);
        let _project = self.analysed_revision(&uri).await?;

        let actions = self
            .documents
            .with_document(&uri, |doc| {
                let mut actions = code_actions::code_actions(doc, range, context, &uri);
                let cbgr_actions = self
                    .cbgr_hints
                    .provide_code_actions_for_doc(doc, &uri, range);
                actions.extend(cbgr_actions);
                actions
            })
            .unwrap_or_default();

        if actions.is_empty() {
            Ok(None)
        } else {
            Ok(Some(actions.into_iter().collect()))
        }
    }

    async fn inlay_hint(&self, params: InlayHintParams) -> Result<Option<Vec<InlayHint>>> {
        let uri = params.text_document.uri;
        let range = params.range;

        tracing::debug!("Inlay hints requested for: {}", uri);

        let hints = self
            .documents
            .with_document(&uri, |doc| self.cbgr_hints.provide_hints(doc, range))
            .unwrap_or_default();

        if hints.is_empty() {
            Ok(None)
        } else {
            Ok(Some(hints.into_iter().collect()))
        }
    }

    async fn document_symbol(
        &self,
        params: DocumentSymbolParams,
    ) -> Result<Option<DocumentSymbolResponse>> {
        let uri = params.text_document.uri;

        tracing::debug!("Document symbols requested for: {}", uri);

        let symbols = self
            .documents
            .with_document(&uri, |doc| {
                let mut result = Vec::new();

                for (name, info) in &doc.symbols {
                    let kind = match info.kind {
                        VerumSymbolKind::Function => SymbolKind::FUNCTION,
                        VerumSymbolKind::Type => SymbolKind::CLASS,
                        VerumSymbolKind::Variable => SymbolKind::VARIABLE,
                        VerumSymbolKind::Parameter => SymbolKind::VARIABLE,
                        VerumSymbolKind::Field => SymbolKind::FIELD,
                        VerumSymbolKind::Variant => SymbolKind::ENUM_MEMBER,
                        VerumSymbolKind::Protocol => SymbolKind::INTERFACE,
                        VerumSymbolKind::Module => SymbolKind::MODULE,
                        VerumSymbolKind::Constant => SymbolKind::CONSTANT,
                    };

                    // Convert span to range using position_utils
                    let range = crate::position_utils::ast_span_to_range(&info.def_span, &doc.text);

                    #[allow(deprecated)]
                    result.push(SymbolInformation {
                        name: name.clone(),
                        kind,
                        tags: None,
                        deprecated: None,
                        location: Location {
                            uri: uri.clone(),
                            range,
                        },
                        container_name: None,
                    });
                }

                result
            })
            .unwrap_or_default();

        if symbols.is_empty() {
            Ok(None)
        } else {
            Ok(Some(DocumentSymbolResponse::Flat(symbols)))
        }
    }

    async fn symbol(
        &self,
        params: WorkspaceSymbolParams,
    ) -> Result<Option<Vec<SymbolInformation>>> {
        let query = params.query.to_lowercase();

        tracing::debug!("Workspace symbols requested: '{}'", query);

        // Search open workspace documents, excluding immutable SDK views.
        let all_symbols = self.documents.flat_collect_workspace(|uri, doc| {
            let mut symbols = Vec::new();

            // Search through all symbols in this document
            for (name, symbol) in doc.symbols.iter() {
                // Filter by query (case-insensitive substring match)
                if !query.is_empty() && !name.to_lowercase().contains(&query) {
                    continue;
                }

                // Convert to LSP symbol kind
                use crate::document::SymbolKind as DocSymbolKind;
                let kind = match symbol.kind {
                    DocSymbolKind::Function => SymbolKind::FUNCTION,
                    DocSymbolKind::Type => SymbolKind::STRUCT,
                    DocSymbolKind::Variable => SymbolKind::VARIABLE,
                    DocSymbolKind::Parameter => SymbolKind::VARIABLE,
                    DocSymbolKind::Field => SymbolKind::FIELD,
                    DocSymbolKind::Variant => SymbolKind::ENUM_MEMBER,
                    DocSymbolKind::Protocol => SymbolKind::INTERFACE,
                    DocSymbolKind::Module => SymbolKind::MODULE,
                    DocSymbolKind::Constant => SymbolKind::CONSTANT,
                };

                // Calculate range from span using position_utils
                let range = crate::position_utils::ast_span_to_range(&symbol.def_span, &doc.text);

                #[allow(deprecated)]
                symbols.push(SymbolInformation {
                    name: name.clone(),
                    kind,
                    tags: None,
                    deprecated: None,
                    location: Location {
                        uri: uri.clone(),
                        range,
                    },
                    container_name: None,
                });
            }

            symbols
        });

        tracing::debug!(
            "Found {} workspace symbols matching '{}'",
            all_symbols.len(),
            query
        );

        if all_symbols.is_empty() {
            Ok(None)
        } else {
            Ok(Some(all_symbols))
        }
    }

    async fn signature_help(&self, params: SignatureHelpParams) -> Result<Option<SignatureHelp>> {
        let uri = params.text_document_position_params.text_document.uri;
        let position = params.text_document_position_params.position;

        tracing::debug!("Signature help requested at {}:{}", uri, position.line);
        let _project = self.analysed_revision(&uri).await?;

        let help = self
            .documents
            .with_document(&uri, |doc| {
                crate::signature_help::signature_help(doc, position)
            })
            .flatten();

        Ok(help)
    }

    async fn semantic_tokens_full(
        &self,
        params: SemanticTokensParams,
    ) -> Result<Option<SemanticTokensResult>> {
        let uri = params.text_document.uri;
        tracing::debug!("Semantic tokens requested for: {}", uri);

        Ok(self
            .current_token_update(&uri)
            .await?
            .map(|update| SemanticTokensResult::Tokens(update.current.tokens.clone())))
    }

    async fn semantic_tokens_range(
        &self,
        params: SemanticTokensRangeParams,
    ) -> Result<Option<SemanticTokensRangeResult>> {
        let uri = params.text_document.uri;
        let range = params.range;
        tracing::debug!(
            "Semantic tokens range: {} ({}..{})",
            uri,
            range.start.line,
            range.end.line
        );

        // A range request must never displace the full stream used as a
        // delta base. Reuse that stream only when the revision still matches.
        self.wait_for_text(&uri).await?;
        self.token_input(&uri)
            .map(|input| {
                self.token_range(&uri, range, input)
                    .map(SemanticTokensRangeResult::Tokens)
            })
            .transpose()
    }

    async fn folding_range(&self, params: FoldingRangeParams) -> Result<Option<Vec<FoldingRange>>> {
        let uri = params.text_document.uri;

        tracing::debug!("Folding ranges requested for: {}", uri);

        let ranges = self
            .documents
            .with_document(&uri, |doc| {
                let Some(module) = &doc.module else {
                    return None;
                };

                let mut result = Vec::new();

                // Add folding ranges for functions, impl blocks, types, protocols, and modules
                let push_span_fold = |result: &mut Vec<FoldingRange>, span: verum_ast::Span| {
                    let (start_line, _) = verum_common::span_utils::offset_to_line_col(
                        span.start as usize,
                        &doc.text,
                    );
                    let (end_line, _) =
                        verum_common::span_utils::offset_to_line_col(span.end as usize, &doc.text);
                    if end_line > start_line {
                        result.push(FoldingRange {
                            start_line: start_line as u32,
                            start_character: None,
                            end_line: end_line as u32,
                            end_character: None,
                            kind: Some(FoldingRangeKind::Region),
                            collapsed_text: None,
                        });
                    }
                };
                for item in module.items.iter() {
                    match &item.kind {
                        verum_ast::ItemKind::Function(func) => {
                            if let Some(verum_ast::decl::FunctionBody::Block(block)) = &func.body {
                                push_span_fold(&mut result, block.span);
                            }
                        }
                        verum_ast::ItemKind::Impl(impl_decl) => {
                            push_span_fold(&mut result, item.span);
                            for impl_item in &impl_decl.items {
                                if let verum_ast::decl::ImplItemKind::Function(func) =
                                    &impl_item.kind
                                    && let Some(verum_ast::decl::FunctionBody::Block(block)) =
                                        &func.body
                                {
                                    push_span_fold(&mut result, block.span);
                                }
                            }
                        }
                        verum_ast::ItemKind::Type(_)
                        | verum_ast::ItemKind::Protocol(_)
                        | verum_ast::ItemKind::Context(_)
                        | verum_ast::ItemKind::Module(_) => {
                            push_span_fold(&mut result, item.span);
                        }
                        _ => {}
                    }
                }

                if result.is_empty() {
                    None
                } else {
                    Some(result)
                }
            })
            .flatten();

        Ok(ranges)
    }

    async fn prepare_call_hierarchy(
        &self,
        params: CallHierarchyPrepareParams,
    ) -> Result<Option<Vec<CallHierarchyItem>>> {
        let uri = params.text_document_position_params.text_document.uri;
        let position = params.text_document_position_params.position;

        tracing::debug!("Call hierarchy prepare at {}:{}", uri, position.line);

        let items = self
            .documents
            .with_document(&uri, |doc| {
                let word = doc.word_at_position(position)?;
                let symbol = doc.symbols.get(&word)?;

                if symbol.kind != VerumSymbolKind::Function {
                    return None;
                }

                let range = crate::position_utils::ast_span_to_range(&symbol.def_span, &doc.text);

                Some(vec![CallHierarchyItem {
                    name: word,
                    kind: SymbolKind::FUNCTION,
                    tags: None,
                    detail: symbol.docs.clone(),
                    uri: uri.clone(),
                    range,
                    selection_range: range,
                    data: None,
                }])
            })
            .flatten();

        Ok(items)
    }

    async fn incoming_calls(
        &self,
        params: CallHierarchyIncomingCallsParams,
    ) -> Result<Option<Vec<CallHierarchyIncomingCall>>> {
        let uri = &params.item.uri;
        let name = &params.item.name;

        tracing::debug!("Incoming calls for: {} in {}", name, uri);

        // Find all functions that call this function
        let calls = self
            .documents
            .with_document(uri, |doc| {
                let Some(module) = &doc.module else {
                    return None;
                };

                let mut result = Vec::new();

                for item in module.items.iter() {
                    if let verum_ast::ItemKind::Function(func) = &item.kind {
                        let caller_name = func.name.as_str();
                        if caller_name == name {
                            continue; // Skip self
                        }

                        // Check if this function calls the target
                        if let Some(body) = &func.body
                            && let verum_ast::decl::FunctionBody::Block(block) = body
                        {
                            let calls_target = contains_call_to(&block.stmts, name);
                            if calls_target {
                                let range =
                                    crate::position_utils::ast_span_to_range(&func.span, &doc.text);
                                result.push(CallHierarchyIncomingCall {
                                    from: CallHierarchyItem {
                                        name: caller_name.to_string(),
                                        kind: SymbolKind::FUNCTION,
                                        tags: None,
                                        detail: None,
                                        uri: uri.clone(),
                                        range,
                                        selection_range: range,
                                        data: None,
                                    },
                                    from_ranges: vec![range],
                                });
                            }
                        }
                    }
                }

                if result.is_empty() {
                    None
                } else {
                    Some(result)
                }
            })
            .flatten();

        Ok(calls)
    }

    async fn outgoing_calls(
        &self,
        params: CallHierarchyOutgoingCallsParams,
    ) -> Result<Option<Vec<CallHierarchyOutgoingCall>>> {
        let uri = &params.item.uri;
        let name = &params.item.name;

        tracing::debug!("Outgoing calls from: {} in {}", name, uri);

        // Find all functions called by this function
        let calls = self
            .documents
            .with_document(uri, |doc| {
                let Some(module) = &doc.module else {
                    return None;
                };

                let mut result = Vec::new();

                for item in module.items.iter() {
                    if let verum_ast::ItemKind::Function(func) = &item.kind {
                        if func.name.as_str() != name {
                            continue;
                        }

                        if let Some(body) = &func.body
                            && let verum_ast::decl::FunctionBody::Block(block) = body
                        {
                            // Find all function calls in this block
                            let called = find_called_functions(&block.stmts);

                            for called_name in called {
                                if let Some(symbol) = doc.symbols.get(&called_name)
                                    && symbol.kind == VerumSymbolKind::Function
                                {
                                    let range = crate::position_utils::ast_span_to_range(
                                        &symbol.def_span,
                                        &doc.text,
                                    );
                                    result.push(CallHierarchyOutgoingCall {
                                        to: CallHierarchyItem {
                                            name: called_name,
                                            kind: SymbolKind::FUNCTION,
                                            tags: None,
                                            detail: symbol.docs.clone(),
                                            uri: uri.clone(),
                                            range,
                                            selection_range: range,
                                            data: None,
                                        },
                                        from_ranges: vec![range],
                                    });
                                }
                            }
                        }
                        break;
                    }
                }

                if result.is_empty() {
                    None
                } else {
                    Some(result)
                }
            })
            .flatten();

        Ok(calls)
    }

    // ==================== New LSP Capabilities ====================

    async fn goto_type_definition(
        &self,
        params: GotoDefinitionParams,
    ) -> Result<Option<GotoDefinitionResponse>> {
        let uri = params.text_document_position_params.text_document.uri;
        let position = params.text_document_position_params.position;

        tracing::debug!("Go to type definition at {}:{}", uri, position.line);
        let _guard = self
            .read_revision(&uri, ProjectRead::OpenDocuments, ReadIntent::Navigation)
            .await?;

        Ok(self
            .documents
            .with_document(&uri, |doc| {
                let word = doc.word_at_position(position)?;
                let offset = doc.position_to_offset(position) as usize;
                let ty = doc
                    .resolve_binding_type_at(&word, offset)
                    .or_else(|| doc.symbols.get(&word)?.ty.clone());
                let type_name = ty.as_ref().and_then(extract_type_name).unwrap_or(word);
                let Some(type_symbol) = doc.symbols.get(&type_name) else {
                    return crate::library_source::external(
                        self.source_library(),
                        doc,
                        &uri,
                        None,
                        &type_name,
                        true,
                    )
                    .map(GotoDefinitionResponse::Scalar);
                };
                if matches!(
                    type_symbol.kind,
                    VerumSymbolKind::Type | VerumSymbolKind::Protocol
                ) {
                    let range =
                        crate::position_utils::ast_span_to_range(&type_symbol.def_span, &doc.text);
                    Some(GotoDefinitionResponse::Scalar(Location {
                        uri: uri.clone(),
                        range,
                    }))
                } else {
                    None
                }
            })
            .flatten())
    }

    async fn goto_implementation(
        &self,
        params: GotoDefinitionParams,
    ) -> Result<Option<GotoDefinitionResponse>> {
        let uri = params.text_document_position_params.text_document.uri;
        let position = params.text_document_position_params.position;

        tracing::debug!("Go to implementation at {}:{}", uri, position.line);

        Ok(self
            .documents
            .with_document(&uri, |doc| {
                let word = doc.word_at_position(position)?;
                let module = doc.module.as_ref()?;
                let mut locations = Vec::new();
                for item in module.items.iter() {
                    if let verum_ast::ItemKind::Impl(impl_block) = &item.kind {
                        if impl_matches_type(&impl_block.kind, &word) {
                            let range =
                                crate::position_utils::ast_span_to_range(&item.span, &doc.text);
                            locations.push(Location {
                                uri: uri.clone(),
                                range,
                            });
                        }
                    }
                }
                if locations.is_empty() {
                    None
                } else if locations.len() == 1 {
                    Some(GotoDefinitionResponse::Scalar(locations.remove(0)))
                } else {
                    Some(GotoDefinitionResponse::Array(locations))
                }
            })
            .flatten())
    }

    async fn goto_declaration(
        &self,
        params: GotoDefinitionParams,
    ) -> Result<Option<GotoDefinitionResponse>> {
        self.goto_definition(params).await
    }

    async fn document_highlight(
        &self,
        params: DocumentHighlightParams,
    ) -> Result<Option<Vec<DocumentHighlight>>> {
        let uri = params.text_document_position_params.text_document.uri;
        let position = params.text_document_position_params.position;

        tracing::debug!("Document highlight at {}:{}", uri, position.line);

        let highlights = self
            .documents
            .with_document(&uri, |doc| {
                let word = doc.word_at_position(position)?;
                let module = doc.module.as_ref()?;
                let refs = references::find_ast_references(module, &word, &uri, &doc.text);
                if refs.is_empty() {
                    return None;
                }
                let result: Vec<DocumentHighlight> =
                    refs.into_iter()
                        .map(|r| DocumentHighlight {
                            range: r.location.range,
                            kind: Some(match r.kind {
                                references::ReferenceKind::Definition
                                | references::ReferenceKind::Write => DocumentHighlightKind::WRITE,
                                references::ReferenceKind::Read
                                | references::ReferenceKind::Call => DocumentHighlightKind::READ,
                            }),
                        })
                        .collect();
                if result.is_empty() {
                    None
                } else {
                    Some(result)
                }
            })
            .flatten();

        Ok(highlights)
    }

    async fn code_lens(&self, params: CodeLensParams) -> Result<Option<Vec<CodeLens>>> {
        let uri = params.text_document.uri;
        if uri.scheme() == crate::library_source::SCHEME {
            return Ok(None);
        }
        tracing::debug!("Code lens requested for: {}", uri);

        let lenses = self
            .documents
            .with_document(&uri, |doc| {
                let module = doc.module.as_ref()?;
                let mut result = Vec::new();

                for item in module.items.iter() {
                    match &item.kind {
                        verum_ast::ItemKind::Function(func) => {
                            let range = crate::position_utils::ast_span_to_range(&func.name.span, &doc.text);
                            let name = func.name.as_str();

                            // Count actual references (excluding definition)
                            let ref_count = count_references_excluding_def(doc, name, &uri);
                            result.push(CodeLens {
                                range,
                                command: Some(Command {
                                    title: format!("{} reference{}", ref_count, if ref_count == 1 { "" } else { "s" }),
                                    command: "editor.action.findReferences".to_string(),
                                    arguments: Some(vec![
                                        serde_json::json!(uri.to_string()),
                                        serde_json::json!({"lineNumber": range.start.line, "column": range.start.character}),
                                    ]),
                                }),
                                data: None,
                            });

                            if name == "main" {
                                result.push(CodeLens {
                                    range,
                                    command: Some(Command {
                                        title: "\u{25b6} Run".to_string(),
                                        command: "verum.runFile".to_string(),
                                        arguments: Some(vec![serde_json::json!(uri.to_string())]),
                                    }),
                                    data: None,
                                });
                            }

                            for attr in func.attributes.iter() {
                                if attr.name.as_str() == "test" {
                                    result.push(CodeLens {
                                        range,
                                        command: Some(Command {
                                            title: "\u{25b6} Run Test".to_string(),
                                            command: "verum.runTest".to_string(),
                                            arguments: Some(vec![serde_json::json!(uri.to_string()), serde_json::json!(name)]),
                                        }),
                                        data: None,
                                    });
                                    break;
                                }
                            }

                            if !func.requires.is_empty() || !func.ensures.is_empty() {
                                let n = func.requires.len() + func.ensures.len();
                                result.push(CodeLens {
                                    range,
                                    command: Some(Command {
                                        title: format!("\u{26a1} Verify ({} contract{})", n, if n == 1 { "" } else { "s" }),
                                        command: "verum.verifyFunction".to_string(),
                                        arguments: Some(vec![serde_json::json!(uri.to_string()), serde_json::json!(name)]),
                                    }),
                                    data: None,
                                });
                            }
                        }
                        verum_ast::ItemKind::Type(type_decl) => {
                            let range = crate::position_utils::ast_span_to_range(&type_decl.name.span, &doc.text);
                            let type_name = type_decl.name.as_str();
                            let impl_count = module.items.iter()
                                .filter(|i| matches!(&i.kind, verum_ast::ItemKind::Impl(ib) if impl_matches_type(&ib.kind, type_name)))
                                .count();
                            if impl_count > 0 {
                                result.push(CodeLens {
                                    range,
                                    command: Some(Command {
                                        title: format!("{} implementation{}", impl_count, if impl_count == 1 { "" } else { "s" }),
                                        command: "editor.action.goToImplementation".to_string(),
                                        arguments: Some(vec![
                                            serde_json::json!(uri.to_string()),
                                            serde_json::json!({"lineNumber": range.start.line, "column": range.start.character}),
                                        ]),
                                    }),
                                    data: None,
                                });
                            }
                        }
                        _ => {}
                    }
                }
                if result.is_empty() { None } else { Some(result) }
            })
            .flatten();

        Ok(lenses)
    }

    async fn selection_range(
        &self,
        params: SelectionRangeParams,
    ) -> Result<Option<Vec<SelectionRange>>> {
        let uri = params.text_document.uri;
        let positions = params.positions;
        tracing::debug!("Selection range requested for: {}", uri);

        let ranges = self
            .documents
            .with_document(&uri, |doc| {
                let result = selection_range::compute_selection_ranges(doc, &positions);
                if result.is_empty() {
                    None
                } else {
                    Some(result)
                }
            })
            .flatten();

        Ok(ranges)
    }

    async fn linked_editing_range(
        &self,
        params: LinkedEditingRangeParams,
    ) -> Result<Option<LinkedEditingRanges>> {
        let uri = params.text_document_position_params.text_document.uri;
        let position = params.text_document_position_params.position;
        tracing::debug!("Linked editing range at {}:{}", uri, position.line);

        Ok(self
            .documents
            .with_document(&uri, |doc| {
                let word = doc.word_at_position(position)?;
                let symbol = doc.symbols.get(&word)?;
                if !matches!(
                    symbol.kind,
                    VerumSymbolKind::Type | VerumSymbolKind::Protocol | VerumSymbolKind::Variant
                ) {
                    return None;
                }
                let module = doc.module.as_ref()?;
                let refs = references::find_ast_references(module, &word, &uri, &doc.text);
                let ranges: Vec<Range> = refs.into_iter().map(|r| r.location.range).collect();
                if ranges.len() <= 1 {
                    None
                } else {
                    Some(LinkedEditingRanges {
                        ranges,
                        word_pattern: Some(r"[a-zA-Z_]\w*".to_string()),
                    })
                }
            })
            .flatten())
    }

    async fn document_link(&self, params: DocumentLinkParams) -> Result<Option<Vec<DocumentLink>>> {
        let uri = params.text_document.uri;
        tracing::debug!("Document links requested for: {}", uri);
        let _project = self.analysed_revision(&uri).await?;

        let workspace_root = self.project.lock().root().map(|p| p.to_path_buf());
        let links = self
            .documents
            .with_document(&uri, |doc| {
                crate::document_link::document_links(doc, &uri, workspace_root.as_deref())
            })
            .flatten();

        Ok(links)
    }

    async fn did_change_configuration(&self, params: DidChangeConfigurationParams) {
        tracing::info!("Configuration changed — applying and revalidating open documents");

        // `params.settings` is the raw JSON blob the client sent. VS Code
        // sends an object shaped like `{"verum": { "lsp": {...}, "cbgr": {...} }}`
        // on `workspace/configuration` pulls and a similar shape here on
        // push. Flatten both levels into the same key/value pairs the
        // `initializationOptions` parser recognises, so the config runtime
        // and the initial load agree.
        let mut flat = serde_json::Map::new();

        fn collect(
            prefix: &str,
            value: &serde_json::Value,
            out: &mut serde_json::Map<String, serde_json::Value>,
        ) {
            if let Some(obj) = value.as_object() {
                for (k, v) in obj {
                    if v.is_object() {
                        // Recurse into nested groups like `verum.lsp.*`.
                        collect(k, v, out);
                    } else {
                        // Terminal key — preserve under both the raw name
                        // (`enableRefinementValidation`) and the
                        // `group.key` variant VS Code sometimes sends.
                        out.insert(k.clone(), v.clone());
                        if !prefix.is_empty() {
                            out.insert(format!("{prefix}.{k}"), v.clone());
                        }
                    }
                }
            }
        }
        collect("", &params.settings, &mut flat);

        // Map VS Code's "verum.lsp.enableRefinementValidation" etc. to the
        // short keys our LspConfig::apply_json expects.
        for (from, to) in [
            (
                "lsp.enableRefinementValidation",
                "enableRefinementValidation",
            ),
            ("lsp.validationMode", "validationMode"),
            ("lsp.verificationEngine", "verificationEngine"),
            ("lsp.verificationTimeout", "verificationTimeout"),
            ("lsp.smtTimeout", "smtTimeout"),
            ("lsp.showCounterexamples", "showCounterexamples"),
            ("lsp.maxCounterexampleTraces", "maxCounterexampleTraces"),
            ("lsp.cacheValidationResults", "cacheValidationResults"),
            ("lsp.cacheTtlSeconds", "cacheTtlSeconds"),
            ("lsp.cacheMaxEntries", "cacheMaxEntries"),
            ("lint.enabled", "lintEnabled"),
            ("lint.profile", "lintProfile"),
            ("lint.binary", "lintBinary"),
            ("cbgr.enableProfiling", "cbgrEnableProfiling"),
            ("cbgr.showOptimizationHints", "cbgrShowOptimizationHints"),
            (
                "verification.showCostWarnings",
                "verificationShowCostWarnings",
            ),
            (
                "verification.slowThresholdMs",
                "verificationSlowThresholdMs",
            ),
        ] {
            if let Some(v) = flat.get(from).cloned() {
                flat.entry(to.to_string()).or_insert(v);
            }
        }

        let merged = serde_json::Value::Object(flat);
        let project = self.project_gate.clone().lock_owned().await;
        self.config.apply_json(&merged);
        let cfg = self.config.snapshot();
        self.cbgr_hints
            .set_enabled(cfg.cbgr_show_optimization_hints);
        self.cbgr_hints
            .set_detailed_hints(cfg.cbgr_enable_profiling);
        self.refinement_validator.apply_config(&cfg);

        // A configuration change can preempt the pending edit's check.
        if self.checks.diagnostic_generation.borrow().is_some() {
            self.refresh_project();
        }
        self.running_checks()
            .publish_project_diagnostics(project)
            .await;
    }

    async fn did_change_watched_files(&self, params: DidChangeWatchedFilesParams) {
        tracing::debug!("Watched files changed: {} changes", params.changes.len());
        // Queue behind an active check without blocking the transport on
        // its synchronous project mutex. The next edit can still cancel it.
        let guard = self.project_gate.clone().lock_owned().await;
        let project_root = self.project.lock().root().map(std::path::Path::to_path_buf);
        let mut manifest_changed = false;
        let mut topology_changed = false;
        let mut changed_vr_paths: List<std::path::PathBuf> = List::new();
        for event in &params.changes {
            let Ok(path) = event.uri.to_file_path() else {
                continue;
            };
            let Some(is_manifest) = Self::classify_watched_path(&path, project_root.as_deref())
            else {
                continue;
            };
            if is_manifest {
                manifest_changed = true;
            } else {
                if matches!(event.typ, FileChangeType::CREATED | FileChangeType::DELETED) {
                    topology_changed = true;
                }
                changed_vr_paths.push(path);
            }
        }
        // Ignore unrelated churn (.git, target/, build artifacts, docs, etc.)
        // without disk I/O or lint subprocesses (T0752).
        if !manifest_changed && changed_vr_paths.is_empty() {
            return;
        }
        {
            let mut project = self.project.lock();
            if manifest_changed {
                project.invalidate_disk_cache();
            } else {
                if topology_changed {
                    project.clear_failed_layout();
                }
                for path in &changed_vr_paths {
                    project.invalidate_disk_path(path);
                }
            }
        }
        self.refresh_project();
        self.running_checks()
            .publish_project_diagnostics(guard)
            .await;
    }

    // No `execute_command` handler: code-lens commands are dispatched entirely
    // by the client. See the note on `execute_command_provider` above.

    // ==================== Type Hierarchy ====================

    async fn prepare_type_hierarchy(
        &self,
        params: TypeHierarchyPrepareParams,
    ) -> Result<Option<Vec<TypeHierarchyItem>>> {
        let uri = params.text_document_position_params.text_document.uri;
        let position = params.text_document_position_params.position;
        tracing::debug!("Type hierarchy prepare at {}:{}", uri, position.line);

        Ok(self
            .documents
            .with_document(&uri, |doc| {
                crate::type_hierarchy::prepare_type_hierarchy(doc, position, &uri)
            })
            .flatten())
    }

    async fn supertypes(
        &self,
        params: TypeHierarchySupertypesParams,
    ) -> Result<Option<Vec<TypeHierarchyItem>>> {
        let uri = &params.item.uri;
        tracing::debug!("Supertypes for: {} in {}", params.item.name, uri);

        Ok(self
            .documents
            .with_document(uri, |doc| {
                let result = crate::type_hierarchy::supertypes(doc, &params.item, uri);
                if result.is_empty() {
                    None
                } else {
                    Some(result)
                }
            })
            .flatten())
    }

    async fn subtypes(
        &self,
        params: TypeHierarchySubtypesParams,
    ) -> Result<Option<Vec<TypeHierarchyItem>>> {
        let uri = &params.item.uri;
        tracing::debug!("Subtypes for: {} in {}", params.item.name, uri);

        Ok(self
            .documents
            .with_document(uri, |doc| {
                let result = crate::type_hierarchy::subtypes(doc, &params.item, uri);
                if result.is_empty() {
                    None
                } else {
                    Some(result)
                }
            })
            .flatten())
    }

    // ==================== Inline Values ====================

    async fn inline_value(&self, params: InlineValueParams) -> Result<Option<Vec<InlineValue>>> {
        let uri = params.text_document.uri;
        let range = params.range;
        tracing::debug!("Inline values requested for: {}", uri);

        let values = self
            .documents
            .with_document(&uri, |doc| {
                crate::inline_values::compute_inline_values(doc, range)
            })
            .unwrap_or_default();

        if values.is_empty() {
            Ok(None)
        } else {
            Ok(Some(values))
        }
    }

    // ==================== Diagnostic Pull Model ====================

    async fn diagnostic(
        &self,
        params: DocumentDiagnosticParams,
    ) -> Result<DocumentDiagnosticReportResult> {
        let uri = params.text_document.uri;
        let _guard = self
            .read_revision(&uri, ProjectRead::RefreshDisk, ReadIntent::Automatic)
            .await?;
        tracing::debug!("Diagnostic pull requested for: {}", uri);

        let mut related = List::new();
        let mut diagnostics = Vec::new();
        for owner in self.checks.refresh_dependency_diagnostics() {
            // A full related report replaces the client's previous report.
            // Include that document's own errors, not just imported errors.
            let items = if let Some(snapshot) = self.documents.diagnostic_snapshot(&owner) {
                self.checks.compiler_findings(&owner, &snapshot)
            } else if let Ok(path) = owner.to_file_path()
                && let Ok(text) = tokio::fs::read_to_string(path).await
            {
                self.checks.dependency_findings(&owner, &text)
            } else {
                Vec::new()
            };
            if owner == uri {
                diagnostics = items;
            } else {
                related.push((
                    owner,
                    DocumentDiagnosticReportKind::Full(FullDocumentDiagnosticReport {
                        result_id: None,
                        items,
                    }),
                ));
            }
        }

        Ok(DocumentDiagnosticReportResult::Report(
            DocumentDiagnosticReport::Full(RelatedFullDocumentDiagnosticReport {
                related_documents: (!related.is_empty()).then(|| related.into_iter().collect()),
                full_document_diagnostic_report: FullDocumentDiagnosticReport {
                    result_id: None,
                    items: diagnostics,
                },
            }),
        ))
    }
}

/// Compute semantic token edits (diff) between old and new token data
fn compute_semantic_token_edits(
    old_data: &[SemanticToken],
    new_data: &[SemanticToken],
) -> Vec<SemanticTokensEdit> {
    // Simple diff: find first difference and last difference
    let min_len = old_data.len().min(new_data.len());

    let mut first_diff = min_len;
    for i in 0..min_len {
        if old_data[i] != new_data[i] {
            first_diff = i;
            break;
        }
    }

    // If no differences in the overlap and lengths are equal, no edits needed
    if first_diff == min_len && old_data.len() == new_data.len() {
        return Vec::new();
    }

    // Find last matching suffix
    let mut old_suffix = old_data.len();
    let mut new_suffix = new_data.len();
    while old_suffix > first_diff && new_suffix > first_diff {
        if old_data[old_suffix - 1] == new_data[new_suffix - 1] {
            old_suffix -= 1;
            new_suffix -= 1;
        } else {
            break;
        }
    }

    // Create a single edit replacing the changed region
    let start = (first_diff * 5) as u32; // Each SemanticToken is 5 u32s in the wire format
    let delete_count = ((old_suffix - first_diff) * 5) as u32;
    let insert_data: Vec<SemanticToken> = new_data[first_diff..new_suffix].to_vec();

    vec![SemanticTokensEdit {
        start,
        delete_count,
        data: if insert_data.is_empty() {
            None
        } else {
            Some(insert_data)
        },
    }]
}

/// Check if a list of statements contains a call to a specific function
fn contains_call_to(stmts: &[verum_ast::Stmt], target: &str) -> bool {
    for stmt in stmts.iter() {
        if let verum_ast::StmtKind::Expr { expr, .. } = &stmt.kind
            && expr_calls_function(expr, target)
        {
            return true;
        }
    }
    false
}

/// Check if an expression calls a specific function
fn expr_calls_function(expr: &verum_ast::Expr, target: &str) -> bool {
    match &expr.kind {
        verum_ast::ExprKind::Call { func, args, .. } => {
            if let verum_ast::ExprKind::Path(path) = &func.kind
                && let Some(verum_ast::ty::PathSegment::Name(ident)) = path.segments.first()
                && ident.as_str() == target
            {
                return true;
            }
            // Check args recursively
            for arg in args {
                if expr_calls_function(arg, target) {
                    return true;
                }
            }
            false
        }
        verum_ast::ExprKind::Block(block) => contains_call_to(&block.stmts, target),
        verum_ast::ExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            contains_call_to(&then_branch.stmts, target)
                || else_branch
                    .as_ref()
                    .is_some_and(|e| expr_calls_function(e, target))
        }
        _ => false,
    }
}

/// Find all functions called in a list of statements
fn find_called_functions(stmts: &[verum_ast::Stmt]) -> Vec<String> {
    let mut result = Vec::new();
    for stmt in stmts.iter() {
        if let verum_ast::StmtKind::Expr { expr, .. } = &stmt.kind {
            collect_called_functions(expr, &mut result);
        }
    }
    result
}

/// Collect all function names called in an expression
fn collect_called_functions(expr: &verum_ast::Expr, result: &mut Vec<String>) {
    match &expr.kind {
        verum_ast::ExprKind::Call { func, args, .. } => {
            if let verum_ast::ExprKind::Path(path) = &func.kind
                && let Some(verum_ast::ty::PathSegment::Name(ident)) = path.segments.first()
            {
                result.push(ident.as_str().to_string());
            }
            for arg in args {
                collect_called_functions(arg, result);
            }
        }
        verum_ast::ExprKind::Block(block) => {
            for name in find_called_functions(&block.stmts) {
                result.push(name);
            }
        }
        _ => {}
    }
}

// ==================== Type Name Extraction Helpers ====================

/// Extract the base type name from a resolved verum_types::Type.
///
/// Properly handles Named { path, .. }, Generic { name, .. }, and primitive types
/// without relying on Debug formatting.
fn extract_type_name(ty: &verum_types::Type) -> Option<String> {
    match ty {
        verum_types::Type::Named { path, .. } => {
            // Path segments: extract the last Name segment
            for seg in path.segments.iter().rev() {
                if let verum_ast::ty::PathSegment::Name(ident) = seg {
                    return Some(ident.as_str().to_string());
                }
            }
            None
        }
        verum_types::Type::Generic { name, .. } => Some(name.to_string()),
        verum_types::Type::Bool => Some("Bool".to_string()),
        verum_types::Type::Int => Some("Int".to_string()),
        verum_types::Type::Float => Some("Float".to_string()),
        verum_types::Type::Char => Some("Char".to_string()),
        verum_types::Type::Unit => Some("Unit".to_string()),
        _ => None,
    }
}

/// Extract the type name from an AST TypeKind.
///
/// Used for impl block matching where we have AST types, not resolved types.
fn extract_ast_type_name(kind: &verum_ast::TypeKind) -> Option<String> {
    match kind {
        verum_ast::TypeKind::Path(path) => {
            for seg in path.segments.iter().rev() {
                if let verum_ast::ty::PathSegment::Name(ident) = seg {
                    return Some(ident.as_str().to_string());
                }
            }
            None
        }
        verum_ast::TypeKind::Bool => Some("Bool".to_string()),
        verum_ast::TypeKind::Int => Some("Int".to_string()),
        verum_ast::TypeKind::Float => Some("Float".to_string()),
        verum_ast::TypeKind::Char => Some("Char".to_string()),
        verum_ast::TypeKind::Text => Some("Text".to_string()),
        verum_ast::TypeKind::Unit => Some("Unit".to_string()),
        _ => None,
    }
}

/// Extract the type name from a Path (used for protocol names in ImplKind::Protocol).
fn extract_path_name(path: &verum_ast::ty::Path) -> Option<String> {
    for seg in path.segments.iter().rev() {
        if let verum_ast::ty::PathSegment::Name(ident) = seg {
            return Some(ident.as_str().to_string());
        }
    }
    None
}

/// Check if an impl block matches a given type name using proper AST extraction.
fn impl_matches_type(kind: &verum_ast::decl::ImplKind, type_name: &str) -> bool {
    match kind {
        verum_ast::decl::ImplKind::Inherent(ty) => {
            extract_ast_type_name(&ty.kind).as_deref() == Some(type_name)
        }
        verum_ast::decl::ImplKind::Protocol {
            for_type, protocol, ..
        } => {
            extract_ast_type_name(&for_type.kind).as_deref() == Some(type_name)
                || extract_path_name(protocol).as_deref() == Some(type_name)
        }
    }
}

/// Count references to a symbol, excluding its definition.
///
/// Used by code lens to show "N references" above declarations.
fn count_references_excluding_def(
    doc: &crate::document::DocumentState,
    name: &str,
    uri: &Url,
) -> usize {
    let refs = references::find_references_by_name(doc, name, uri);
    refs.into_iter()
        .filter(|r| r.kind != references::ReferenceKind::Definition)
        .count()
}

/// Convert line/col to byte offset in source text.
fn line_col_to_offset(text: &str, line: usize, col: usize) -> usize {
    let mut offset = 0;
    for (i, l) in text.lines().enumerate() {
        if i == line {
            return offset + col.min(l.len());
        }
        offset += l.len() + 1;
    }
    offset
}

/// Find the word range at a given byte offset, returning an LSP Range.
fn word_range_at_offset(text: &str, offset: usize) -> Option<Range> {
    if offset >= text.len() {
        return None;
    }
    let bytes = text.as_bytes();
    if !bytes[offset].is_ascii_alphanumeric() && bytes[offset] != b'_' {
        return None;
    }
    let mut start = offset;
    while start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_') {
        start -= 1;
    }
    let mut end = offset;
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end += 1;
    }
    if start == end {
        return None;
    }
    // Convert to line/col
    let mut line = 0u32;
    let mut col = 0u32;
    let mut start_pos = None;
    let mut end_pos = None;
    for (i, ch) in text.char_indices() {
        if i == start {
            start_pos = Some(Position {
                line,
                character: col,
            });
        }
        if i == end {
            end_pos = Some(Position {
                line,
                character: col,
            });
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 0;
        } else {
            col += 1;
        }
    }
    if end == text.len() && end_pos.is_none() {
        end_pos = Some(Position {
            line,
            character: col,
        });
    }
    Some(Range {
        start: start_pos?,
        end: end_pos?,
    })
}

/// Check if a position falls within a range.
fn contains_position(range: &Range, position: &Position) -> bool {
    if position.line < range.start.line || position.line > range.end.line {
        return false;
    }
    if position.line == range.start.line && position.character < range.start.character {
        return false;
    }
    if position.line == range.end.line && position.character > range.end.character {
        return false;
    }
    true
}

// ==================== Custom LSP Methods ====================

impl Backend {
    fn refinement_snapshot(&self, uri: &Url) -> Result<DiagnosticSnapshot> {
        self.documents
            .diagnostic_snapshot(uri)
            .ok_or_else(|| tower_lsp::jsonrpc::Error::invalid_params("Document is not open"))
    }

    fn refinement_response<T: serde::Serialize>(
        &self,
        uri: &Url,
        snapshot: &DiagnosticSnapshot,
        result: std::result::Result<T, String>,
    ) -> Result<serde_json::Value> {
        if !self.documents.is_current_snapshot(uri, snapshot) {
            return Err(tower_lsp::jsonrpc::Error::content_modified());
        }
        let result = result.map_err(tower_lsp::jsonrpc::Error::invalid_params)?;
        serde_json::to_value(result).map_err(|_| tower_lsp::jsonrpc::Error::internal_error())
    }

    /// Handle verum/validateRefinement custom request
    pub async fn handle_validate_refinement(
        &self,
        params: ValidateRefinementParams,
    ) -> Result<serde_json::Value> {
        tracing::debug!(
            "Validate refinement requested at {}:{}",
            params.text_document.uri,
            params.position.line
        );

        let uri = params.text_document.uri.clone();
        let snapshot = self.refinement_snapshot(&uri)?;
        let result = self
            .refinement_validator
            .validate_source(params, &snapshot.text)
            .await;
        self.refinement_response(&uri, &snapshot, result)
    }

    /// Handle verum/promoteToChecked custom request
    pub async fn handle_promote_to_checked(
        &self,
        params: PromoteToCheckedParams,
    ) -> Result<serde_json::Value> {
        tracing::debug!(
            "Promote to checked requested at {}",
            params.text_document.uri
        );

        let uri = params.text_document.uri.clone();
        let snapshot = self.refinement_snapshot(&uri)?;
        let result = self
            .refinement_validator
            .promote_source(params, &snapshot.text)
            .await;
        self.refinement_response(&uri, &snapshot, result)
    }

    /// Handle verum/inferRefinement custom request
    pub async fn handle_infer_refinement(
        &self,
        params: InferRefinementParams,
    ) -> Result<serde_json::Value> {
        tracing::debug!("Infer refinement requested for symbol: {}", params.symbol);

        let uri = params.text_document.uri.clone();
        let snapshot = self.refinement_snapshot(&uri)?;
        let result = self
            .refinement_validator
            .infer_source(params, &snapshot.text)
            .await;
        self.refinement_response(&uri, &snapshot, result)
    }

    /// Handle `verum/getEscapeAnalysis` — detailed CBGR escape-analysis report
    /// for the reference sigil at a given position.
    ///
    /// Request shape: `{ textDocument: { uri }, position: { line, character } }`.
    /// Response: `{ markdown, range, sigil, tier, escape, promotable }` or
    /// `{ markdown: "(no reference at this position)" }` if the cursor is
    /// not on a reference sigil.
    pub async fn handle_get_escape_analysis(
        &self,
        params: serde_json::Value,
    ) -> Result<serde_json::Value> {
        let uri_str = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(|u| u.as_str())
            .ok_or_else(|| tower_lsp::jsonrpc::Error::invalid_params("missing textDocument.uri"))?;
        let line = params
            .get("position")
            .and_then(|p| p.get("line"))
            .and_then(|v| v.as_u64())
            .ok_or_else(|| tower_lsp::jsonrpc::Error::invalid_params("missing position.line"))?;
        let character = params
            .get("position")
            .and_then(|p| p.get("character"))
            .and_then(|v| v.as_u64())
            .ok_or_else(|| {
                tower_lsp::jsonrpc::Error::invalid_params("missing position.character")
            })?;

        let uri = Url::parse(uri_str)
            .map_err(|e| tower_lsp::jsonrpc::Error::invalid_params(e.to_string()))?;
        let pos = Position::new(line as u32, character as u32);

        let analysis = self
            .documents
            .with_document(&uri, |doc| self.cbgr_hints.analyze_at_position(doc, pos))
            .flatten();

        let body = match analysis {
            Some(a) => serde_json::json!({
                "markdown": self.cbgr_hints.format_hover_markdown(&a),
                "range": {
                    "start": { "line": a.range.start.line, "character": a.range.start.character },
                    "end":   { "line": a.range.end.line,   "character": a.range.end.character },
                },
                "sigil": a.sigil,
                "tier": a.tier_label(),
                "derefCostNs": a.tier.overhead_ns(),
                "promotable": a.is_promotable(),
            }),
            None => serde_json::json!({
                "markdown": "_No CBGR reference under cursor._\n\nPlace the cursor on a `&`, `&mut`, `&checked`, or `&unsafe` sigil and try again.",
            }),
        };

        Ok(body)
    }

    /// Handle verum/getProfile custom request for profiling data
    pub async fn handle_get_profile(&self, params: serde_json::Value) -> Result<serde_json::Value> {
        // The per-dereference design target stays fixed if the estimate changes.
        // The exported percentage can exceed 100 when a cost exceeds that target.
        const CBGR_BASELINE_NS: u64 = 15;

        let uri_str = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(|u| u.as_str())
            .unwrap_or("");

        tracing::debug!("Profile requested for: {}", uri_str);

        let uri = match Url::parse(uri_str) {
            Ok(u) => u,
            Err(_) => {
                return Ok(serde_json::json!({
                    "error": "Invalid URI"
                }));
            }
        };

        // Collect real profile data from document analysis
        // Every figure in the payload below is either read from a clock
        // that ran, or read from analysis that ran, or reported as zero
        // because the LSP does not perform that phase at all. Nothing is
        // inferred from document size or from a function's NAME (T1137).
        let profile_data = self.documents.with_document(&uri, |doc| {
            let mut hot_spots = Vec::new();
            let mut total_cbgr_overhead_ns = 0u64;

            // Analyze symbols for profiling data
            for (name, info) in &doc.symbols {
                if info.kind == VerumSymbolKind::Function {
                    let (start_line, _) = verum_common::span_utils::offset_to_line_col(
                        info.def_span.start as usize,
                        &doc.text,
                    );

                    // A function CBGR analysis did not reach contributes
                    // nothing. Defaulting it to tier 0 at the canonical
                    // 15ns would list an unanalysed function as a hot
                    // spot carrying a cost nobody measured (T1137).
                    let Some(cbgr_cost) = info.cbgr_cost.as_ref() else {
                        continue;
                    };
                    let tier = cbgr_cost.tier;
                    let deref_cost_ns = cbgr_cost.deref_cost_ns;

                    // Add to hot spots if it has CBGR overhead
                    if tier == 0 && deref_cost_ns > 0 {
                        total_cbgr_overhead_ns += deref_cost_ns;
                        hot_spots.push(serde_json::json!({
                            "functionName": name,
                            "file": uri_str.replace("file://", ""),
                            "line": start_line + 1,
                            "location": format!("{}:{}:0", uri_str.replace("file://", ""), start_line + 1),
                            "type": "CBGR",
                            "time": deref_cost_ns as f64 / 1000.0,
                            "impactPercent": 100.0 * deref_cost_ns as f64 / CBGR_BASELINE_NS as f64
                        }));
                    }
                }
            }

            // Measured on the clock during the document's last reparse.
            let parse_time = doc.last_parse_us;
            let type_check_time = doc.last_type_check_us;

            // The LSP performs neither verification nor codegen. Zero is
            // the honest report; a formula over symbol count would be a
            // number the user could not act on.
            let verification_time = 0u64;
            let codegen_time = 0u64;

            let total = parse_time + type_check_time + verification_time + codegen_time;

            // Generate recommendations based on analysis
            let mut recommendations = Vec::new();

            for (name, info) in &doc.symbols {
                if let Some(cbgr_cost) = &info.cbgr_cost
                    && cbgr_cost.tier == 0 {
                        recommendations.push(serde_json::json!({
                            "title": format!("Convert {}() to use &checked references", name),
                            "description": "Consider using &checked if escape analysis proves safety. The profile estimates the cost of each managed dereference.",
                            "type": "cbgr",
                            "priority": "medium",
                            "impact": format!("Estimated managed check cost of {} ns per dereference", cbgr_cost.deref_cost_ns),
                            "autoFixable": false,
                            "codeChange": {
                                "before": format!("fn {}(data: &T) -> Result", name),
                                "after": format!("fn {}(data: &checked T) -> Result", name)
                            }
                        }));
                    }
            }

            serde_json::json!({
                "compilationMetrics": {
                    "total": total,
                    "parsing": parse_time,
                    "typeChecking": type_check_time,
                    "projectChecks": doc.project_check_count,
                    "verification": verification_time,
                    "codegen": codegen_time,
                    "unit": "microseconds"
                },
                // The LSP never executes the program, so no runtime
                // figure can be measured here. cbgrOverhead is the one
                // real quantity: the summed per-dereference cost that
                // CBGR analysis assigned to tier-0 functions, in ns.
                "runtimeMetrics": {
                    "total": 0,
                    "businessLogic": 0,
                    "cbgrOverhead": total_cbgr_overhead_ns,
                    "cbgrBaselineNs": CBGR_BASELINE_NS,
                    "measured": false
                },
                "hotSpots": hot_spots,
                "recommendations": recommendations
            })
        });

        Ok(profile_data.unwrap_or_else(|| {
            serde_json::json!({
                "error": "Document not found",
                "compilationMetrics": {
                    "total": 0,
                    "parsing": 0,
                    "typeChecking": 0,
                    "verification": 0,
                    "codegen": 0,
                    "unit": "microseconds"
                },
                "runtimeMetrics": {
                    "total": 0,
                    "businessLogic": 0,
                    "cbgrOverhead": 0,
                    "cbgrBaselineNs": CBGR_BASELINE_NS,
                    "measured": false
                },
                "hotSpots": [],
                "recommendations": []
            })
        }))
    }
}

#[cfg(test)]
#[path = "../tests/backend_versioned_publication/mod.rs"]
mod versioned_publication_tests;
