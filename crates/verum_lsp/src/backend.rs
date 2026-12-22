//! LSP backend implementation
//!
//! This is the main LSP server backend that handles all LSP protocol messages.

use tower_lsp::jsonrpc::Result;
use tower_lsp::lsp_types::*;
use tower_lsp::{Client, LanguageServer};

use std::path::PathBuf;
use std::sync::Arc;
use sha2::{Digest, Sha256};
use verum_ast::FileId;
use verum_common::{List, Map, Set, Text};

use crate::cbgr_hints::CbgrHintProvider;
use crate::code_actions;
use crate::completion;
use crate::diagnostics;
use crate::document::{DiagnosticSnapshot, DocumentStore, SymbolKind as VerumSymbolKind};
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
use crate::semantic_tokens::{SemanticTokenProvider, filter_tokens_by_range};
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

/// Retain only revision identity while waiting for the workspace process.
/// Keeping every open buffer and its diagnostics here would duplicate them
/// across the running inspection and the newest pending one.
struct LintRevision {
    uri: Url,
    file_id: FileId,
    version: i32,
    analysis_revision: Option<Text>,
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

/// The main LSP backend.
pub struct Backend {
    pub(crate) project: Arc<parking_lot::Mutex<crate::project_context::ProjectContext>>,
    pub(crate) project_gate: Arc<tokio::sync::Mutex<()>>,
    interactive_check: parking_lot::Mutex<Option<crate::AnalysisControl>>,
    /// The LSP client (for sending messages back)
    client: Client,
    /// Document store (tracks open documents)
    pub(crate) documents: Arc<DocumentStore>,
    /// Orders mutation/close and diagnostic publication for each URI. Entries
    /// survive close so a late analysis cannot race a reopened document.
    document_gates: dashmap::DashMap<Url, Arc<tokio::sync::Mutex<()>>>,
    pending_text: dashmap::DashMap<Url, PendingText>,
    /// A single running inspection and at most one generation still waiting
    /// for it. New publications retire waiters, including on close/configure.
    lint_gate: tokio::sync::Mutex<()>,
    /// Every generation invalidates the previous inspection. During typing,
    /// the value bounds how long a burst may defer project diagnostics.
    diagnostic_generation: tokio::sync::watch::Sender<Option<tokio::time::Instant>>,
    /// Dependency findings owned by the current project generation, including
    /// closed files. Replacing the generation also clears retired findings.
    dependency_diagnostics: parking_lot::Mutex<(Text, Map<Url, List<diagnostics::DependencyDiagnostic>>)>,
    /// Refinement validator
    refinement_validator: RefinementValidator,
    /// CBGR hints provider
    cbgr_hints: CbgrHintProvider,
    /// Semantic token provider
    semantic_provider: SemanticTokenProvider,
    /// Workspace-wide symbol index for cross-file navigation
    workspace_index: WorkspaceIndex,
    /// Cache for semantic token deltas
    semantic_token_cache: dashmap::DashMap<Url, Arc<TokenSnapshot>>,
    /// Shared, thread-safe view of the client's `initializationOptions`.
    /// Populated in `initialize` and read from every component that needs
    /// a configurable knob (refinement cache size, SMT timeout, etc.).
    config: Arc<SharedLspConfig>,
}

impl Backend {
    /// Create a new backend
    pub fn new(client: Client) -> Self {
        Self::with_library(client, None)
    }

    pub fn with_library(
        client: Client,
        library: Option<Arc<crate::library_metadata::LibraryMetadata>>,
    ) -> Self {
        let config = Arc::new(SharedLspConfig::new());
        Self {
            project: Arc::new(parking_lot::Mutex::new(
                crate::project_context::ProjectContext::with_library(library),
            )),
            project_gate: Arc::new(tokio::sync::Mutex::new(())),
            interactive_check: Default::default(),
            client,
            documents: Arc::new(DocumentStore::new()),
            document_gates: dashmap::DashMap::new(),
            pending_text: dashmap::DashMap::new(),
            lint_gate: tokio::sync::Mutex::new(()),
            diagnostic_generation: tokio::sync::watch::channel(None).0,
            dependency_diagnostics: Default::default(),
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
        self.semantic_token_cache.contains_key(uri)
    }

    /// Read only the incarnation that owns this open document. A new open
    /// starts a new FileId even if the editor restarts its version counter.
    fn token_base(&self, uri: &Url, file_id: FileId) -> Option<Arc<TokenSnapshot>> {
        self.semantic_token_cache
            .get(uri)
            .filter(|entry| entry.file_id == file_id)
            .map(|entry| Arc::clone(entry.value()))
    }

    /// Keep at most one stream per open document. Neither the document nor a
    /// cache shard stays locked during parsing or the subsequent wire diff.
    fn semantic_update(&self, uri: &Url) -> Result<Option<TokenUpdate>> {
        let snapshot = self.documents.with_document(uri, |doc| {
            let base = self.token_base(uri, doc.file_id);
            let source = (!base.as_ref().is_some_and(|b| b.version == doc.version))
                .then(|| doc.text.clone());
            (doc.file_id, doc.version, source, base)
        });
        let Some((file_id, version, source, base)) = snapshot else {
            return Ok(None);
        };
        let Some(source) = source else {
            return Ok(base.map(|current| TokenUpdate {
                previous: Some(Arc::clone(&current)),
                current,
            }));
        };

        let SemanticTokensResult::Tokens(mut tokens) =
            self.semantic_provider.compute(&source, file_id)
        else {
            return Err(tower_lsp::jsonrpc::Error::internal_error());
        };
        tokens.result_id = Some(format!("{}:{}", file_id.raw(), version));
        let current = Arc::new(TokenSnapshot { file_id, version, tokens });

        // Publish under the same document read guard as the revision check.
        // A racing close must either evict this entry afterwards or make this
        // check fail. No reader of the token map is held across insert.
        let published = self.documents.with_document(uri, |doc| {
            if doc.file_id != file_id || doc.version != version {
                return false;
            }
            self.semantic_token_cache.insert(uri.clone(), Arc::clone(&current));
            true
        });
        if published != Some(true) {
            return Err(tower_lsp::jsonrpc::Error::content_modified());
        }
        Ok(Some(TokenUpdate { current, previous: base }))
    }

    /// Number of disk reads performed by `ProjectContext` across refreshes.
    pub fn project_disk_read_count(&self) -> u64 {
        self.project.lock().disk_read_count()
    }

    /// Number of project refreshes performed by `ProjectContext`.
    pub fn project_refresh_count(&self) -> u64 {
        self.project.lock().refresh_count()
    }

    /// Number of retained per-document synchronization gates.
    pub fn document_gate_count(&self) -> usize {
        self.document_gates.len()
    }

    /// Number of currently open documents tracked in `DocumentStore`.
    pub fn open_document_count(&self) -> usize {
        self.documents.document_uris().len()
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
        let result = self.project.lock().refresh(&self.documents);
        if let Err(error) = result {
            self.invalidate_project_documents(&error);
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
            self.invalidate_project_documents(&error);
        }
        Ok(())
    }

    fn invalidate_project_documents(&self, error: &anyhow::Error) {
        self.project.lock().invalidate(&error.to_string());
        let uris = self
            .documents
            .flat_collect_from_documents(|uri, _| vec![uri.clone()]);
        for uri in uris {
            self.documents.with_document_mut(&uri, |doc| {
                doc.analysis_revision = None;
                doc.library_metadata = None;
                doc.project_bindings.clear();
                doc.mount_resolutions.clear();
                doc.type_info.clear();
                doc.expr_types.clear();
                doc.local_bindings.clear();
                for symbol in doc.symbols.values_mut() {
                    symbol.ty = None;
                }
                doc.diagnostics =
                    verum_common::List::from_iter([verum_diagnostics::DiagnosticBuilder::new(
                        verum_diagnostics::Severity::Error,
                    )
                    .message(format!("Project analysis unavailable: {error}"))
                    .build()]);
            });
        }
    }

    /// Rebuild the dependency projection under the project gate. Return old
    /// owners as well, so repairing/removing an import clears its diagnostics.
    fn refresh_dependency_diagnostics(&self) -> Set<Url> {
        let revision: Text = self.project.lock().revision().into();
        let foreign = self.documents.flat_collect_from_documents(|uri, doc| {
            if doc.analysis_revision.as_deref() != Some(revision.as_str()) { return Vec::new(); }
            diagnostics::project_diagnostics(&doc.diagnostics, &doc.text, uri, &doc.diagnostic_sources).1.into()
        });
        let mut next: Map<Url, List<diagnostics::DependencyDiagnostic>> = Map::new();
        for diagnostic in foreign {
            next.entry(diagnostic.uri.clone()).or_default().push(diagnostic);
        }
        let mut uris: Set<_> = self
            .documents
            .flat_collect_from_documents(|uri, _| vec![uri.clone()]).into_iter().collect();
        {
            let mut published = self.dependency_diagnostics.lock();
            uris.extend(published.1.keys().cloned());
            uris.extend(next.keys().cloned());
            *published = (revision, next);
        }
        uris
    }

    /// Parse each revision immediately. Only the newest edit starts a check
    /// after a quiet interval, bounded even if the queue never goes idle.
    async fn check_after_edit(&self, mut guard: tokio::sync::OwnedMutexGuard<()>) {
        use tokio::time::{Duration, Instant, sleep_until};
        let now = Instant::now();
        let limit = self.diagnostic_generation.borrow().unwrap_or(now + Duration::from_secs(1));
        self.diagnostic_generation.send_replace(Some(limit));
        let mut pending = self.diagnostic_generation.subscribe();
        if now < limit {
            drop(guard);
            tokio::select! {
                biased;
                _ = pending.changed() => return,
                _ = sleep_until(limit.min(now + Duration::from_millis(250))) => {}
            }
            guard = self.project_gate.clone().lock_owned().await;
            if pending.has_changed().unwrap_or(true) {
                return;
            }
        }

        // tower-lsp polls requests on the transport task. Keep that task
        // responsive to incoming writes even during type checking. Transfer
        // the gate to the job so dropping a handler cannot race a mutation.
        let project = Arc::clone(&self.project);
        let documents = Arc::clone(&self.documents);
        let control = crate::AnalysisControl::with_deadline(
            std::time::Instant::now() + crate::ANALYSIS_TIMEOUT,
        );
        *self.interactive_check.lock() = Some(control.clone());
        let (guard, result) = tokio::task::spawn_blocking(move || {
            let result = project.lock().refresh_for_edit(&documents, control);
            (guard, result)
        })
        .await
        .expect("interactive checker panicked");

        let interrupted = self.interactive_check.lock().take().is_none();
        if interrupted {
            // Give the waiting writer priority and a fresh scheduling window.
            // If it was dropped or refused, the previous edit still needs a
            // verdict. A cancelled analysis never publishes partial findings.
            self.diagnostic_generation.send_replace(Some(Instant::now() + Duration::from_secs(1)));
            let pending = self.diagnostic_generation.subscribe();
            drop(guard);
            let guard = self.project_gate.clone().lock_owned().await;
            if !pending.has_changed().unwrap_or(true) {
                self.refresh_project();
                self.publish_project_diagnostics(guard).await;
            }
            return;
        }
        if let Err(error) = result {
            self.invalidate_project_documents(&error);
        }
        self.publish_project_diagnostics(guard).await;
    }

    /// Serialize publication with mutations, but never keep the project gate
    /// during disk lint. All compiler findings must reach the client first.
    async fn publish_project_diagnostics(&self, project: tokio::sync::OwnedMutexGuard<()>) {
        self.diagnostic_generation.send_replace(None);
        let settings = self.lint_settings();
        let mut pending = List::new();
        for uri in self.refresh_dependency_diagnostics() {
            if let Some(snapshot) = self.documents.diagnostic_snapshot(&uri) {
                let findings = self.compiler_findings(&uri, &snapshot);
                if self.publish_snapshot(&uri, &snapshot, findings).await && settings.enabled {
                    pending.push(LintRevision {
                        uri,
                        file_id: snapshot.file_id,
                        version: snapshot.version,
                        analysis_revision: snapshot.analysis_revision,
                    });
                }
            } else {
                let text = match uri.to_file_path() {
                    Ok(path) => tokio::fs::read_to_string(path).await.ok(),
                    Err(_) => None,
                };
                let diagnostics = text
                    .as_deref()
                    .map(|text| self.dependency_findings(&uri, text))
                    .unwrap_or_default();
                self.client
                    .publish_diagnostics(uri, diagnostics, None)
                    .await;
            }
        }
        if pending.is_empty() {
            return;
        }
        let mut generation = self.diagnostic_generation.subscribe();
        drop(project);

        // Do not accumulate LSP requests behind a slow child. Let the current
        // scan finish instead of killing and relaunching it on each keystroke.
        let _inspection = tokio::select! {
            biased;
            _ = generation.changed() => return,
            permit = self.lint_gate.lock() => permit,
        };
        self.publish_saved_lint(pending, settings, generation).await;
    }

    fn dependency_findings(&self, uri: &Url, text: &str) -> Vec<Diagnostic> {
        let published = self.dependency_diagnostics.lock();
        if published.0.as_str() != self.project.lock().revision() { return Vec::new(); }
        let hash = hex::encode(Sha256::digest(text.as_bytes()));
        let mut findings: Vec<_> = published.1.get(uri).into_iter().flatten()
            .filter(|finding| finding.source_hash.as_str() == hash)
            .map(|finding| finding.diagnostic.clone()).collect();
        findings.sort_by(|a, b| a.range.start.cmp(&b.range.start)
            .then_with(|| a.range.end.cmp(&b.range.end)).then_with(|| a.message.cmp(&b.message)));
        findings.dedup();
        findings
    }

    fn compiler_findings(&self, uri: &Url, snapshot: &DiagnosticSnapshot) -> Vec<Diagnostic> {
        let mut findings: Vec<_> = diagnostics::project_diagnostics(
            &snapshot.diagnostics, &snapshot.text, uri, &snapshot.sources,
        ).0.into();
        for diagnostic in self.dependency_findings(uri, &snapshot.text) {
            if !findings.contains(&diagnostic) { findings.push(diagnostic); }
        }
        findings
    }

    fn document_gate(&self, uri: &Url) -> Arc<tokio::sync::Mutex<()>> {
        Arc::clone(self.document_gates.entry(uri.clone()).or_default().value())
    }

    fn queue_text_write<'a>(&'a self, uri: &'a Url) -> TextWrite<'a> {
        if let Some(check) = self.interactive_check.lock().take() {
            check.cancel();
        }
        let mut pending = self.pending_text.entry(uri.clone()).or_default();
        pending.writers += 1;
        if let Some(readers) = &pending.readers {
            // A new edit supersedes a waiting request. Do not keep a reader
            // waiting indefinitely while the user continues typing.
            readers.send_replace(());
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
        let guard = self.project_gate.lock().await;
        let mut wave = self.diagnostic_generation.subscribe();
        let Some(deadline) = *wave.borrow_and_update() else {
            return Ok(guard);
        };
        let identity = || self.documents.with_document(uri, |d| (d.file_id, d.version));
        let revision = identity();
        drop(guard);
        // A dropped didChange future cannot leave a reader suspended forever.
        let _ = tokio::time::timeout_at(deadline, wave.changed()).await;
        let guard = self.project_gate.lock().await;
        if identity() != revision {
            return Err(tower_lsp::jsonrpc::Error::content_modified());
        }
        if self.diagnostic_generation.borrow().is_some() {
            self.refresh_project();
        }
        Ok(guard)
    }

    async fn publish_snapshot(
        &self,
        uri: &Url,
        snapshot: &DiagnosticSnapshot,
        diagnostics: Vec<Diagnostic>,
    ) -> bool {
        let gate = self.document_gate(uri);
        let _guard = gate.lock().await;
        if !self.documents.is_current_snapshot(uri, snapshot) {
            return false;
        }
        self.client
            .publish_diagnostics(uri.clone(), diagnostics, Some(snapshot.version))
            .await;
        true
    }

    async fn snapshot_matches_disk(uri: &Url, snapshot: &DiagnosticSnapshot) -> bool {
        let Ok(path) = uri.to_file_path() else {
            return false;
        };
        tokio::fs::read_to_string(path)
            .await
            .is_ok_and(|text| text == snapshot.text)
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

    /// Each invocation of `verum lint --inspect` covers a whole root. Group by
    /// the nearest manifest, including separate nested workspaces, and retain
    /// no report across publication generations.
    async fn publish_saved_lint(
        &self,
        pending: List<LintRevision>,
        settings: LintSettings,
        generation: tokio::sync::watch::Receiver<Option<tokio::time::Instant>>,
    ) {
        let obsolete = || generation.has_changed().unwrap_or(true);
        let mut roots: Map<PathBuf, List<(PathBuf, LintRevision)>> = Map::new();
        for revision in pending {
            if obsolete() {
                return;
            }
            let Ok(path) = revision.uri.to_file_path() else {
                continue;
            };
            let Some(root) = lint_diagnostics::workspace_root(&path) else {
                continue;
            };
            let Ok(saved) = tokio::fs::read_to_string(&path).await else {
                continue;
            };
            if self.documents.with_document(&revision.uri, |doc| doc.text == saved) == Some(true)
                && let Ok(relative) = path.strip_prefix(root)
            {
                roots
                    .entry(root.to_owned())
                    .or_default()
                    .push((relative.to_owned(), revision));
            }
        }
        for (root, documents) in roots {
            if obsolete() {
                return;
            }
            let report = match settings.inspect(&root).await {
                Ok(report) => report,
                Err(error) => {
                    if !obsolete() {
                        self.client
                            .log_message(
                                MessageType::WARNING,
                                format!("Workspace lint unavailable: {error}"),
                            )
                            .await;
                    }
                    continue;
                }
            };
            if obsolete() {
                return;
            }
            let files: Map<_, _> = report.files.iter().map(|doc| (&doc.path, doc)).collect();
            for (relative, revision) in documents {
                if obsolete() {
                    return;
                }
                let Some(doc) = files.get_borrowed(&relative) else {
                    continue;
                };
                if doc.findings.is_empty() {
                    continue;
                }
                let uri = revision.uri;
                let Some(snapshot) = self.documents.diagnostic_snapshot(&uri) else {
                    continue;
                };
                if snapshot.version != revision.version
                    || snapshot.file_id != revision.file_id
                    || snapshot.analysis_revision != revision.analysis_revision
                {
                    continue;
                }
                let findings = lint_diagnostics::findings(doc, &snapshot.text);
                if findings.is_empty() || !Self::snapshot_matches_disk(&uri, &snapshot).await {
                    continue;
                }
                // No child or filesystem work under this lock. Check both the
                // wave (settings, dependencies) and the editor's incarnation.
                let _project = self.project_gate.lock().await;
                if obsolete() || self.lint_settings() != settings {
                    return;
                }
                if self.documents.is_current_snapshot(&uri, &snapshot) {
                    let mut diagnostics = self.compiler_findings(&uri, &snapshot);
                    diagnostics
                        .extend(findings.iter().map(crate::lint_report::Finding::diagnostic));
                    self.publish_snapshot(&uri, &snapshot, diagnostics).await;
                }
            }
        }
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

    /// Resolve the active lint settings from the shared LSP config.
    fn lint_settings(&self) -> LintSettings {
        let cfg = self.config.snapshot();
        LintSettings {
            enabled: cfg.lint_enabled,
            profile: cfg.lint_profile.clone(),
            binary: cfg.lint_binary.clone(),
        }
    }

    /// Resolve the active formatter settings from the shared LSP
    /// config. Used by the `textDocument/formatting` handler to
    /// route through `verum fmt --stdin`.
    fn fmt_settings(&self) -> crate::cli_format::FmtSettings {
        let cfg = self.config.snapshot();
        crate::cli_format::FmtSettings {
            enabled: cfg.fmt_enabled,
            binary: cfg.fmt_binary.clone(),
        }
    }
}

#[tower_lsp::async_trait]
impl LanguageServer for Backend {
    async fn initialize(&self, params: InitializeParams) -> Result<InitializeResult> {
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
        Ok(())
    }

    async fn did_open(&self, params: DidOpenTextDocumentParams) {
        let write = self.queue_text_write(&params.text_document.uri);
        let project = self.project_gate.clone().lock_owned().await;
        tracing::debug!("Document opened: {}", params.text_document.uri);
        let in_project = self.uri_in_active_project(&params.text_document.uri);
        let gate = self.document_gate(&params.text_document.uri);
        let guard = gate.lock().await;
        let source_mode =
            verum_common::source_mode::SourceMode::from_language_id(&params.text_document.language_id);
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
        drop(guard);
        drop(write);
        self.refresh_project();
        self.publish_project_diagnostics(project).await;
    }

    async fn did_change(&self, params: DidChangeTextDocumentParams) {
        let write = self.queue_text_write(&params.text_document.uri);
        let project = self.project_gate.clone().lock_owned().await;
        tracing::debug!("Document changed: {}", params.text_document.uri);
        let in_project = self.uri_in_active_project(&params.text_document.uri);
        let gate = self.document_gate(&params.text_document.uri);
        let guard = gate.lock().await;
        let apply_result = if in_project {
            self.documents.try_apply_changes_deferred(
                &params.text_document.uri,
                params.content_changes,
                params.text_document.version,
            )
        } else {
            self.documents.try_apply_changes(
                &params.text_document.uri,
                params.content_changes,
                params.text_document.version,
            )
        };
        if let Err(error) = apply_result {
            tracing::warn!(%error, uri = %params.text_document.uri, "Refused document change");
            return;
        }

        // Re-index document in workspace index
        self.index_document_in_workspace(&params.text_document.uri);
        drop(guard);
        drop(write);

        if in_project {
            self.check_after_edit(project).await;
        } else {
            self.refresh_project();
            self.publish_project_diagnostics(project).await;
        }
    }

    async fn did_save(&self, params: DidSaveTextDocumentParams) {
        let project = self.project_gate.clone().lock_owned().await;
        tracing::debug!("Document saved: {}", params.text_document.uri);

        if let Ok(path) = params.text_document.uri.to_file_path() {
            self.project.lock().invalidate_disk_path(&path);
        }

        // Re-index on save
        self.index_document_in_workspace(&params.text_document.uri);

        self.refresh_project();
        self.publish_project_diagnostics(project).await;
    }

    async fn did_close(&self, params: DidCloseTextDocumentParams) {
        let uri = params.text_document.uri;
        let write = self.queue_text_write(&uri);
        let project = self.project_gate.clone().lock_owned().await;
        tracing::debug!("Document closed: {}", uri);
        {
            let gate = self.document_gate(&uri);
            let _guard = gate.lock().await;
            let version = self
                .documents
                .with_document(&uri, |doc| doc.version);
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
        }
        // Evict idle per-URI gate once no other task holds a handle (T0752).
        self.document_gates
            .remove_if(&uri, |_, gate| Arc::strong_count(gate) == 1);
        self.refresh_project();
        self.publish_project_diagnostics(project).await;
    }

    async fn completion(&self, params: CompletionParams) -> Result<Option<CompletionResponse>> {
        let _guard = self.project_gate.lock().await;
        self.refresh_project();
        let uri = params.text_document_position.text_document.uri;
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
        let _guard = self.project_gate.lock().await;
        self.refresh_project();
        let uri = params.text_document_position_params.text_document.uri;
        let position = params.text_document_position_params.position;

        tracing::debug!("Hover requested at {}:{}", uri, position.line);

        let cbgr = &self.cbgr_hints;
        Ok(self
            .documents
            .with_document(&uri, |doc| {
                hover::hover_at_position(doc, Some(cbgr), position)
            })
            .flatten())
    }

    async fn goto_definition(
        &self,
        params: GotoDefinitionParams,
    ) -> Result<Option<GotoDefinitionResponse>> {
        let uri = params.text_document_position_params.text_document.uri;
        let position = params.text_document_position_params.position;

        tracing::debug!("Go to definition requested at {}:{}", uri, position.line);
        let _guard = self.project_gate.lock().await;
        self.refresh_project();
        Ok(self
            .documents
            .with_document(&uri, |doc| {
                crate::goto_definition::goto_definition(doc, position, &uri).or_else(|| {
                    let word = doc.word_at_position(position)?;
                    doc.project_bindings
                        .iter()
                        .find(|binding| binding.name == word.as_str())
                        .and_then(|binding| binding.definition.clone())
                        .map(GotoDefinitionResponse::Scalar)
                })
            })
            .flatten())
    }

    async fn references(&self, params: ReferenceParams) -> Result<Option<Vec<Location>>> {
        let uri = params.text_document_position.text_document.uri;
        let position = params.text_document_position.position;
        let include_declaration = params.context.include_declaration;

        tracing::debug!("Find references requested at {}:{}", uri, position.line);

        // Resolve names and collect uses in one project revision.
        let _guard = self.project_gate.lock().await;
        self.refresh_project();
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
        let position = params.position;

        tracing::debug!("Prepare rename requested at {}:{}", uri, position.line);

        Ok(self
            .documents
            .with_document(&uri, |doc| rename::prepare_rename(doc, position))
            .flatten())
    }

    async fn rename(&self, params: RenameParams) -> Result<Option<WorkspaceEdit>> {
        let uri = params.text_document_position.text_document.uri;
        let position = params.text_document_position.position;
        let new_name = params.new_name;

        tracing::debug!(
            "Rename requested at {}:{} to {}",
            uri,
            position.line,
            new_name
        );

        // Resolve names and collect uses in one project revision.
        let _guard = self.project_gate.lock().await;
        self.refresh_project();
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
        self.wait_for_text(&params.text_document.uri).await?;
        let Some(update) = self.semantic_update(&params.text_document.uri)? else {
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

        tracing::debug!("Format document requested: {}", uri);

        // One canonical formatter. Failure is an error with no edits, never a
        // switch to a second implementation with different source semantics.
        let Some(text) = self.documents.with_document(&uri, |doc| doc.text.clone()) else {
            return Ok(None);
        };
        let filename = uri.to_file_path().ok().map(|p| p.display().to_string());
        let formatted =
            crate::cli_format::format_via_cli(&text, &self.fmt_settings(), filename.as_deref())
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

        // Search across all open documents using the new iteration API
        let all_symbols = self.documents.flat_collect_from_documents(|uri, doc| {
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
            .with_document(&uri, |doc| crate::signature_help::signature_help(doc, position))
            .flatten();

        Ok(help)
    }

    async fn semantic_tokens_full(
        &self,
        params: SemanticTokensParams,
    ) -> Result<Option<SemanticTokensResult>> {
        let uri = params.text_document.uri;
        tracing::debug!("Semantic tokens requested for: {}", uri);

        self.wait_for_text(&uri).await?;
        Ok(self
            .semantic_update(&uri)?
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
        let tokens = self
            .documents
            .with_document(&uri, |doc| {
                if let Some(snapshot) = self
                    .token_base(&uri, doc.file_id)
                    .filter(|snapshot| snapshot.version == doc.version)
                {
                    return Some(SemanticTokens {
                        result_id: None,
                        data: filter_tokens_by_range(&snapshot.tokens.data, &range),
                    });
                }
                match self.semantic_provider.compute_range(&doc.text, doc.file_id, range) {
                    SemanticTokensResult::Tokens(tokens) => Some(tokens),
                    _ => None,
                }
            })
            .flatten();
        Ok(tokens.map(SemanticTokensRangeResult::Tokens))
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
                    let (end_line, _) = verum_common::span_utils::offset_to_line_col(
                        span.end as usize,
                        &doc.text,
                    );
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
        let _project = self.analysed_revision(&uri).await?;

        Ok(self
            .documents
            .with_document(&uri, |doc| {
                let word = doc.word_at_position(position)?;
                let symbol = doc.symbols.get(&word)?;
                let ty = symbol.ty.as_ref()?;
                let type_name = extract_type_name(ty)?;
                let type_symbol = doc.symbols.get(&type_name)?;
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
        if self.diagnostic_generation.borrow().is_some() {
            self.refresh_project();
        }
        self.publish_project_diagnostics(project).await;
    }

    async fn did_change_watched_files(&self, params: DidChangeWatchedFilesParams) {
        tracing::debug!("Watched files changed: {} changes", params.changes.len());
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
        // with zero locks, zero disk I/O, and zero lint subprocesses (T0752).
        if !manifest_changed && changed_vr_paths.is_empty() {
            return;
        }
        let guard = self.project_gate.clone().lock_owned().await;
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
        self.publish_project_diagnostics(guard).await;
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
        tracing::debug!("Diagnostic pull requested for: {}", uri);
        let _guard = self.project_gate.lock().await;
        self.refresh_project();

        let mut related = List::new();
        let mut diagnostics = Vec::new();
        for owner in self.refresh_dependency_diagnostics() {
            // A full related report replaces the client's previous report.
            // Include that document's own errors, not just imported errors.
            let items = if let Some(snapshot) = self.documents.diagnostic_snapshot(&owner) {
                self.compiler_findings(&owner, &snapshot)
            } else if let Ok(path) = owner.to_file_path()
                && let Ok(text) = tokio::fs::read_to_string(path).await {
                self.dependency_findings(&owner, &text)
            } else { Vec::new() };
            if owner == uri {
                diagnostics = items;
            } else {
                related.push((owner, DocumentDiagnosticReportKind::Full(
                    FullDocumentDiagnosticReport { result_id: None, items },
                )));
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
