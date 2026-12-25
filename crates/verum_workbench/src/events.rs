//! Real-time Studio event hub and debounced workspace filesystem watcher.
//!
//! Replaces client polling with authenticated Server-Sent Events (`GET /events`).
//! All watched paths are filtered strictly through `project_files::exposed` so
//! hidden dotfiles, `.git/`, `target/`, and symlinks never leak across the wire.

use crate::project_files::exposed;
use hyper::body::Bytes;
use notify::RecursiveMode;
use notify_debouncer_mini::{
    DebounceEventResult, DebouncedEventBatch, DebouncedEventKind, Debouncer, new_debouncer,
};
use serde::Serialize;
use std::{
    path::Path,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};
use tokio::sync::broadcast;
use verum_common::{List, Set, Text};

const CHANNEL_CAPACITY: usize = 256;
const WATCH_DEBOUNCE: Duration = Duration::from_millis(150);
const MAX_EVENT_PATHS: usize = 128;

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum StudioEvent {
    FilesChanged { paths: List<Text> },
    OperationUpdated { id: Text, status: Text },
    AgentUpdated { provider: Text },
    DebugUpdated { status: Text },
    Resync,
}

impl StudioEvent {
    pub fn event_name(&self) -> &'static str {
        match self {
            Self::FilesChanged { .. } => "files_changed",
            Self::OperationUpdated { .. } => "operation_updated",
            Self::AgentUpdated { .. } => "agent_updated",
            Self::DebugUpdated { .. } => "debug_updated",
            Self::Resync => "resync",
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct SequencedEvent {
    pub seq: u64,
    #[serde(flatten)]
    pub event: StudioEvent,
}

impl SequencedEvent {
    pub fn to_sse_frame(&self) -> Bytes {
        let payload = serde_json::to_string(self).unwrap_or_else(|_| {
            format!("{{\"seq\":{},\"kind\":\"resync\"}}", self.seq)
        });
        Bytes::from(format!(
            "id: {}\nevent: {}\ndata: {}\n\n",
            self.seq,
            self.event.event_name(),
            payload
        ))
    }
}

/// A bounded subscription for the language service. Missing any part of a
/// burst invalidates all disk state. Subsequent changes still arrive normally.
pub struct WorkspaceUpdates(broadcast::Receiver<SequencedEvent>);

impl WorkspaceUpdates {
    pub async fn recv(&mut self) -> Option<StudioEvent> {
        loop {
            match self.0.recv().await {
                Ok(message) => match message.event {
                    change @ (StudioEvent::FilesChanged { .. } | StudioEvent::Resync) => {
                        return Some(change);
                    }
                    _ => continue,
                },
                Err(broadcast::error::RecvError::Lagged(_)) => {
                    // Subscribe before rescanning to include edits during the scan.
                    self.0 = self.0.resubscribe();
                    return Some(StudioEvent::Resync);
                }
                Err(broadcast::error::RecvError::Closed) => return None,
            }
        }
    }
}

pub struct EventHub {
    tx: broadcast::Sender<SequencedEvent>,
    seq: AtomicU64,
    watcher: Mutex<Option<Debouncer<notify::RecommendedWatcher>>>,
}

impl EventHub {
    /// Create an event hub without an OS filesystem watcher (for tests or fallback).
    pub fn new() -> Arc<Self> {
        let (tx, _) = broadcast::channel(CHANNEL_CAPACITY);
        Arc::new(Self {
            tx,
            seq: AtomicU64::new(0),
            watcher: Mutex::new(None),
        })
    }

    /// Create an event hub backed by a debounced OS watcher on `root`.
    /// Falls back gracefully to an event-only hub if the OS rejects watch setup.
    pub fn watch(root: &Path) -> Arc<Self> {
        let hub = Self::new();
        let weak = Arc::downgrade(&hub);
        let root_buf = root.to_path_buf();
        let debouncer = new_debouncer(
            WATCH_DEBOUNCE,
            move |res: DebounceEventResult| {
                if let Some(hub) = weak.upgrade() {
                    hub.emit_watch_batch(&root_buf, res);
                }
            },
        )
        .ok()
        .and_then(|mut debouncer| {
            debouncer
                .watcher()
                .watch(root, RecursiveMode::Recursive)
                .ok()
                .map(|()| debouncer)
        });
        if let Ok(mut slot) = hub.watcher.lock() {
            *slot = debouncer;
        }
        hub
    }

    /// Publish one OS notification batch. An incomplete delta invalidates the
    /// whole workspace, even if none of the reported paths are visible.
    pub fn emit_watch_batch(&self, root: &Path, batch: DebounceEventResult) {
        let Ok(DebouncedEventBatch::Events(events)) = batch else {
            self.emit(StudioEvent::Resync);
            return;
        };
        let mut unique = Set::<Text>::new();
        let mut paths = List::<Text>::new();
        for event in events {
            if !matches!(
                event.kind,
                DebouncedEventKind::Any | DebouncedEventKind::AnyContinuous
            ) {
                continue;
            }
            if let Some(rel) = relative_exposed_path(root, &event.path) {
                if unique.insert(rel.clone()) {
                    if paths.len() == MAX_EVENT_PATHS {
                        self.emit(StudioEvent::Resync);
                        return;
                    }
                    paths.push(rel);
                }
            }
        }
        if !paths.is_empty() {
            self.emit(StudioEvent::FilesChanged { paths });
        }
    }

    pub fn emit(&self, event: StudioEvent) -> u64 {
        let seq = self.seq.fetch_add(1, Ordering::AcqRel) + 1;
        let _ = self.tx.send(SequencedEvent { seq, event });
        seq
    }

    pub fn emit_file_changed(&self, relative: &str) {
        if exposed(relative) {
            let mut paths = List::new();
            paths.push(Text::from(relative));
            self.emit(StudioEvent::FilesChanged { paths });
        }
    }

    pub fn emit_operation_updated(&self, id: &str, status: &str) {
        self.emit(StudioEvent::OperationUpdated {
            id: Text::from(id),
            status: Text::from(status),
        });
    }

    pub fn emit_agent_updated(&self, provider: &str) {
        self.emit(StudioEvent::AgentUpdated {
            provider: Text::from(provider),
        });
    }

    pub fn emit_debug_updated(&self, status: &str) {
        self.emit(StudioEvent::DebugUpdated {
            status: Text::from(status),
        });
    }

    pub fn workspace_updates(&self) -> WorkspaceUpdates {
        WorkspaceUpdates(self.subscribe())
    }

    pub fn subscribe(&self) -> broadcast::Receiver<SequencedEvent> {
        self.tx.subscribe()
    }

    pub fn current_seq(&self) -> u64 {
        self.seq.load(Ordering::Acquire)
    }

    pub fn ready_frame(&self) -> Bytes {
        Bytes::from(format!(
            "event: ready\ndata: {{\"seq\":{}}}\n\n",
            self.current_seq()
        ))
    }

    pub fn resync_frame(&self) -> Bytes {
        Bytes::from(format!(
            "event: resync\ndata: {{\"seq\":{}}}\n\n",
            self.current_seq()
        ))
    }

    pub fn heartbeat_frame() -> Bytes {
        Bytes::from_static(b": keep-alive\n\n")
    }
}

pub(crate) fn relative_exposed_path(root: &Path, path: &Path) -> Option<Text> {
    let rel = path.strip_prefix(root).ok()?;
    let rel_str = rel.to_str()?;
    #[cfg(windows)]
    let normalized = rel_str.replace('\\', "/");
    #[cfg(not(windows))]
    let normalized = rel_str.to_owned();
    if exposed(&normalized) {
        Some(Text::from(normalized))
    } else {
        None
    }
}
