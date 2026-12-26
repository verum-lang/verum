//! Session-scoped work queues. A delayed check and a disk inspection must
//! never occupy JSON-RPC request slots. Both queues retain only the newest input.
use super::*;
use tokio::sync::{OwnedMutexGuard, watch};
use tokio::time::{Duration, Instant};

/// Retain only revision identity while waiting for the workspace process.
/// Keeping every open buffer and its diagnostics here would duplicate them
/// across the running inspection and the newest pending one.
struct LintRevision {
    uri: Url,
    file_id: FileId,
    version: i32,
    analysis_revision: Option<Text>,
}

#[derive(Clone, Copy)]
pub(super) enum EditWindow {
    Waiting { limit: Instant, due: Instant },
    Running,
}

struct LintJob {
    pending: List<LintRevision>,
    settings: LintSettings,
    generation: watch::Receiver<Option<EditWindow>>,
}

// A queued job owns the gate only until a writer cancels it. Once the
// worker takes the gate, only that worker may release it.
pub(super) struct InteractiveCheck {
    pub(super) control: crate::AnalysisControl,
    pub(super) queued: parking_lot::Mutex<Option<OwnedMutexGuard<()>>>,
}

impl InteractiveCheck {
    pub(super) fn cancel(&self) {
        self.control.cancel();
        self.queued.lock().take();
    }
}

pub(super) struct Checks {
    project: Arc<parking_lot::Mutex<crate::project_context::ProjectContext>>,
    project_gate: Arc<tokio::sync::Mutex<()>>,
    documents: Arc<DocumentStore>,
    pending_text: Arc<dashmap::DashMap<Url, PendingText>>,
    client: Client,
    config: Arc<SharedLspConfig>,
    pub(super) interactive_check: parking_lot::Mutex<Option<Arc<InteractiveCheck>>>,
    next_lint: parking_lot::Mutex<Option<LintJob>>,
    lint_ready: tokio::sync::Notify,
    /// Every generation invalidates the previous inspection. During typing,
    /// the value bounds how long a burst may defer project diagnostics.
    pub(super) diagnostic_generation: tokio::sync::watch::Sender<Option<EditWindow>>,
    /// Dependency findings owned by the current project generation, including
    /// closed files. Replacing the generation also clears retired findings.
    dependency_diagnostics:
        parking_lot::Mutex<(Text, Map<Url, List<diagnostics::DependencyDiagnostic>>)>,
}

impl Checks {
    pub(super) fn new(
        client: Client,
        config: Arc<SharedLspConfig>,
        project: Arc<parking_lot::Mutex<crate::project_context::ProjectContext>>,
        project_gate: Arc<tokio::sync::Mutex<()>>,
        documents: Arc<DocumentStore>,
        pending_text: Arc<dashmap::DashMap<Url, PendingText>>,
    ) -> Self {
        Self {
            project,
            project_gate,
            documents,
            pending_text,
            client,
            config,
            interactive_check: Default::default(),
            next_lint: Default::default(),
            lint_ready: tokio::sync::Notify::new(),
            diagnostic_generation: watch::channel(None).0,
            dependency_diagnostics: Default::default(),
        }
    }

    pub(super) fn start(self: &Arc<Self>) -> tokio::task::JoinSet<()> {
        let mut workers = tokio::task::JoinSet::new();
        // Subscribe before the first notification, including on a busy runtime.
        let edits = self.diagnostic_generation.subscribe();
        workers.spawn(self.clone().check_edits(edits));
        workers.spawn(self.clone().inspect_saved_files());
        workers
    }

    pub(super) fn schedule_edit(&self, _guard: OwnedMutexGuard<()>) {
        let now = Instant::now();
        let limit = match *self.diagnostic_generation.borrow() {
            Some(EditWindow::Waiting { limit, .. }) => limit,
            Some(EditWindow::Running) | None => now + Duration::from_secs(1),
        };
        let due = limit.min(now + Duration::from_millis(250));
        self.diagnostic_generation
            .send_replace(Some(EditWindow::Waiting { limit, due }));
    }

    /// Promote just the currently scheduled edit, under the same gate that
    /// protects document identity. Subsequent writers get their own debounce.
    /// Never disturb a running check: its receiver also guards publication.
    pub(super) fn expedite_edit(&self, _gate: &tokio::sync::MutexGuard<'_, ()>) {
        let now = Instant::now();
        self.diagnostic_generation.send_if_modified(|window| {
            if let Some(EditWindow::Waiting { due, .. }) = window
                && *due > now
            {
                *due = now;
                return true;
            }
            false
        });
    }

    async fn check_edits(self: Arc<Self>, mut edits: watch::Receiver<Option<EditWindow>>) {
        loop {
            let current = *edits.borrow_and_update();
            let Some(EditWindow::Waiting { due, .. }) = current else {
                if edits.changed().await.is_err() {
                    return;
                }
                continue;
            };
            // An explicit reader can bring the deadline forward while this
            // worker is asleep. Re-read the latest window on every wakeup.
            // Poll even an elapsed timer so a writer already runnable at
            // the hard deadline can publish the last edit in that window.
            tokio::select! {
                _ = tokio::time::sleep_until(due) => {}
                _ = edits.changed() => continue,
            }
            let guard = self.project_gate.clone().lock_owned().await;
            // Re-read under the gate. New keystrokes may shift the quiet
            // interval but cannot postpone this check beyond its time limit.
            let Some(EditWindow::Waiting { due, .. }) = *edits.borrow() else {
                continue;
            };
            if due > Instant::now() {
                continue;
            }
            // Consume the deadline only when the worker actually gets the
            // gate. An edit interrupting that attempt starts a fresh window.
            // Inheriting an expired limit here would launch project analysis
            // on every keystroke for the rest of a sustained edit stream.
            self.diagnostic_generation.send_replace(Some(EditWindow::Running));
            edits.borrow_and_update();
            self.check_latest(guard).await;
        }
    }

    async fn inspect_saved_files(self: Arc<Self>) {
        loop {
            self.lint_ready.notified().await;
            let job = self.next_lint.lock().take();
            if let Some(job) = job {
                self.publish_saved_lint(job.pending, job.settings, job.generation)
                    .await;
            }
        }
    }

    // The next writer is already queued for the gate. Retry the current
    // revision if that writer is refused or dropped. A successful edit
    // replaces this retry with its own scheduling window.
    fn retry_after_writer(&self) {
        let now = Instant::now();
        self.diagnostic_generation.send_replace(Some(EditWindow::Waiting {
            limit: now + Duration::from_secs(1),
            due: now,
        }));
    }

    pub(super) async fn check_latest(self: &Arc<Self>, guard: OwnedMutexGuard<()>) {
        // tower-lsp polls requests on the transport task. Keep that task
        // responsive to incoming writes even during type checking. Transfer
        // the gate to the job so dropping a handler cannot race a mutation.
        let project = Arc::clone(&self.project);
        let documents = Arc::clone(&self.documents);
        let check = Arc::new(InteractiveCheck {
            control: crate::AnalysisControl::with_deadline(
                std::time::Instant::now() + crate::ANALYSIS_TIMEOUT,
            ),
            queued: parking_lot::Mutex::new(Some(guard)),
        });
        let generation = self.diagnostic_generation.subscribe();
        {
            // A write can queue after this worker started waiting for the
            // gate but before it obtained a cancellation handle. Check for
            // these writers atomically with registering the handle.
            let mut active = self.interactive_check.lock();
            if !self.pending_text.is_empty() {
                drop(active);
                self.retry_after_writer();
                return;
            }
            *active = Some(check.clone());
        }
        let queued = super::latency_start();
        let outcome = tokio::task::spawn_blocking(move || {
            let guard = check.queued.lock().take()?;
            let started = queued.map(|_| std::time::Instant::now());
            let result = project
                .lock()
                .refresh_for_edit(&documents, check.control.clone());
            // Even a successful result may be superseded before the executor
            // polls its JoinHandle. Never hold the gate in that result.
            drop(guard);
            if let (Some(queued), Some(started)) = (queued, started) {
                tracing::trace!(
                    target: "verum_lsp::latency",
                    spawn_us = (started - queued).as_micros() as u64,
                    refresh_us = started.elapsed().as_micros() as u64,
                    interrupted = check.control.is_cancelled(),
                    "interactive project check"
                );
            }
            Some(result)
        })
        .await;
        let guard = self.project_gate.clone().lock_owned().await;
        let interrupted = self.interactive_check.lock().take().is_none();
        // An accepted edit (or save/close) already scheduled or published
        // a newer generation. Do not overwrite it with a result or retry.
        if generation.has_changed().unwrap_or(true) {
            return;
        }
        if interrupted {
            self.retry_after_writer();
            return;
        }
        let result = match outcome {
            Ok(Some(result)) => result,
            Ok(None) => return,
            Err(error) => Err(anyhow::anyhow!("interactive checker failed: {error}")),
        };
        if let Err(error) = result {
            self.invalidate_project_documents(&error);
        }
        self.publish_project_diagnostics(guard).await;
    }

    /// Serialize publication with mutations, but never keep the project gate
    /// during disk lint. All compiler findings must reach the client first.
    pub(super) async fn publish_project_diagnostics(
        &self,
        project: tokio::sync::OwnedMutexGuard<()>,
    ) {
        self.diagnostic_generation.send_replace(None);
        let settings = self.config.lint_settings();
        let mut pending = List::new();
        for uri in self.refresh_dependency_diagnostics() {
            if let Some(snapshot) = self.documents.diagnostic_snapshot(&uri) {
                let findings = self.compiler_findings(&uri, &snapshot);
                if self
                    .publish_snapshot(&project, &uri, &snapshot, findings)
                    .await
                    && settings.enabled
                {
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
        let generation = self.diagnostic_generation.subscribe();
        *self.next_lint.lock() = Some(LintJob {
            pending,
            settings,
            generation,
        });
        drop(project);
        self.lint_ready.notify_one();
    }

    pub(crate) fn refresh_project(&self) {
        let result = self.project.lock().refresh(&self.documents);
        if let Err(error) = result {
            self.invalidate_project_documents(&error);
        }
    }

    pub(super) fn invalidate_project_documents(&self, error: &anyhow::Error) {
        self.project.lock().invalidate(&error.to_string());
        let uris = self.documents.workspace_uris();
        for uri in uris {
            self.documents.with_document_mut(&uri, |doc| {
                doc.analysis_revision = None;
                doc.project_module_path = None;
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
    pub(super) fn refresh_dependency_diagnostics(&self) -> Set<Url> {
        let revision: Text = self.project.lock().revision().into();
        let foreign = self.documents.flat_collect_workspace(|uri, doc| {
            if doc.analysis_revision.as_deref() != Some(revision.as_str()) {
                return Vec::new();
            }
            diagnostics::project_diagnostics(
                &doc.diagnostics,
                &doc.text,
                uri,
                &doc.diagnostic_sources,
            )
            .1
            .into()
        });
        let mut next: Map<Url, List<diagnostics::DependencyDiagnostic>> = Map::new();
        for diagnostic in foreign {
            next.entry(diagnostic.uri.clone())
                .or_default()
                .push(diagnostic);
        }
        let mut uris: Set<_> = self.documents.workspace_uris()
            .into_iter()
            .collect();
        {
            let mut published = self.dependency_diagnostics.lock();
            uris.extend(published.1.keys().cloned());
            uris.extend(next.keys().cloned());
            *published = (revision, next);
        }
        uris
    }

    pub(super) fn dependency_findings(&self, uri: &Url, text: &str) -> Vec<Diagnostic> {
        let published = self.dependency_diagnostics.lock();
        if published.0.as_str() != self.project.lock().revision() {
            return Vec::new();
        }
        let hash = hex::encode(Sha256::digest(text.as_bytes()));
        let mut findings: Vec<_> = published
            .1
            .get(uri)
            .into_iter()
            .flatten()
            .filter(|finding| finding.source_hash.as_str() == hash)
            .map(|finding| finding.diagnostic.clone())
            .collect();
        findings.sort_by(|a, b| {
            a.range
                .start
                .cmp(&b.range.start)
                .then_with(|| a.range.end.cmp(&b.range.end))
                .then_with(|| a.message.cmp(&b.message))
        });
        findings.dedup();
        findings
    }

    pub(super) fn compiler_findings(
        &self,
        uri: &Url,
        snapshot: &DiagnosticSnapshot,
    ) -> Vec<Diagnostic> {
        let mut findings: Vec<_> = diagnostics::project_diagnostics(
            &snapshot.diagnostics,
            &snapshot.text,
            uri,
            &snapshot.sources,
        )
        .0
        .into();
        for diagnostic in self.dependency_findings(uri, &snapshot.text) {
            if !findings.contains(&diagnostic) {
                findings.push(diagnostic);
            }
        }
        findings
    }

    // All writers, including close and reopen, use this same project gate.
    // Requiring the guard also prevents a late publication from creating
    // synchronization state for a URI that has already been retired.
    pub(super) async fn publish_snapshot(
        &self,
        _project: &OwnedMutexGuard<()>,
        uri: &Url,
        snapshot: &DiagnosticSnapshot,
        diagnostics: Vec<Diagnostic>,
    ) -> bool {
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

    /// Each invocation of `verum lint --inspect` covers a whole root. Group by
    /// the nearest manifest, including separate nested workspaces, and retain
    /// no report across publication generations.
    async fn publish_saved_lint(
        &self,
        pending: List<LintRevision>,
        settings: LintSettings,
        generation: tokio::sync::watch::Receiver<Option<EditWindow>>,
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
            if self
                .documents
                .with_document(&revision.uri, |doc| doc.text == saved)
                == Some(true)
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
                let project = self.project_gate.clone().lock_owned().await;
                if obsolete() || self.config.lint_settings() != settings {
                    return;
                }
                if self.documents.is_current_snapshot(&uri, &snapshot) {
                    let mut diagnostics = self.compiler_findings(&uri, &snapshot);
                    diagnostics
                        .extend(findings.iter().map(crate::lint_report::Finding::diagnostic));
                    self.publish_snapshot(&project, &uri, &snapshot, diagnostics)
                        .await;
                }
            }
        }
    }
}
