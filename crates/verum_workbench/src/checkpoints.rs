//! Atomic content-addressed workspace checkpoints with 1-click rollback.
//!
//! Snapshots are persisted under `<workspace>/.verum-studio/checkpoints/<id>.json`
//! (0o700 private dir, capped at 64 retained checkpoints). Every agent-approved
//! `verum_propose` write automatically records a pre-apply checkpoint so the
//! operator can roll back any change deterministically.

use crate::{
    project_files::exposed,
    workspace::{SOURCE_LIMIT, Workspace, digest, private_dir},
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::{
    io::Write,
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};
use verum_common::{List, Text};

const MAX_CHECKPOINTS: usize = 64;
const MAX_FILES_PER_CHECKPOINT: usize = 64;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CheckpointFile {
    pub path: Text,
    pub existed: bool,
    pub source: Option<Text>,
    pub hash: Option<Text>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Checkpoint {
    pub id: Text,
    pub created_unix_ms: u64,
    pub label: Text,
    pub files: List<CheckpointFile>,
}

#[derive(Clone, Debug, Serialize)]
pub struct CheckpointSummary {
    pub id: Text,
    pub created_unix_ms: u64,
    pub label: Text,
    pub file_count: usize,
    pub paths: List<Text>,
}

impl From<&Checkpoint> for CheckpointSummary {
    fn from(cp: &Checkpoint) -> Self {
        Self {
            id: cp.id.clone(),
            created_unix_ms: cp.created_unix_ms,
            label: cp.label.clone(),
            file_count: cp.files.len(),
            paths: cp.files.iter().map(|f| f.path.clone()).collect(),
        }
    }
}

fn valid_id(id: &str) -> bool {
    !id.is_empty()
        && id.len() <= 80
        && id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

/// Capture an immutable checkpoint of the listed exposed workspace paths.
pub fn create(workspace: &Workspace, label: &str, paths: &[Text]) -> Result<CheckpointSummary> {
    let trimmed = label.trim();
    ensure!(
        !trimmed.is_empty() && trimmed.len() <= 240,
        "Checkpoint label must be 1..240 characters"
    );
    ensure!(
        !paths.is_empty() && paths.len() <= MAX_FILES_PER_CHECKPOINT,
        "Checkpoint requires 1..64 workspace paths"
    );
    let mut files = List::new();
    for rel in paths {
        ensure!(exposed(rel.as_str()), "Checkpoint path must be exposed");
        let abs = workspace.document_path(rel.as_str())?;
        if abs.exists() {
            ensure!(abs.is_file(), "Checkpoint targets must be regular files");
            let bytes = std::fs::read(&abs).context("Read file for checkpoint")?;
            ensure!(bytes.len() <= SOURCE_LIMIT, "File exceeds checkpoint size limit");
            ensure!(!bytes.contains(&0), "Binary files cannot be checkpointed");
            let source = Text::from_utf8(bytes).context("Checkpoint file must be UTF-8")?;
            let hash = digest(source.as_bytes());
            files.push(CheckpointFile {
                path: rel.clone(),
                existed: true,
                source: Some(source),
                hash: Some(hash),
            });
        } else {
            files.push(CheckpointFile {
                path: rel.clone(),
                existed: false,
                source: None,
                hash: None,
            });
        }
    }

    let created_unix_ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0);
    let id: Text = format!(
        "cp-{}-{}",
        created_unix_ms,
        &uuid::Uuid::new_v4().simple().to_string()[..8]
    )
    .into();
    let checkpoint = Checkpoint {
        id: id.clone(),
        created_unix_ms,
        label: Text::from(trimmed),
        files,
    };

    let dir = private_dir(&workspace.root, &[".verum-studio", "checkpoints"])?;
    let target = dir.join(format!("{}.json", checkpoint.id.as_str()));
    let mut temp = tempfile::NamedTempFile::new_in(&dir)?;
    let encoded = serde_json::to_vec_pretty(&checkpoint)?;
    temp.write_all(&encoded)?;
    temp.as_file().sync_all()?;
    temp.persist_noclobber(&target)?;

    prune_old_checkpoints(&dir);
    Ok(CheckpointSummary::from(&checkpoint))
}

/// List retained checkpoints newest-first.
pub fn list(root: &Path) -> Result<List<CheckpointSummary>> {
    let dir = root.join(".verum-studio").join("checkpoints");
    if !dir.is_dir() {
        return Ok(List::new());
    }
    let mut all = List::<Checkpoint>::new();
    for entry in std::fs::read_dir(&dir)? {
        let entry = entry?;
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("json") {
            continue;
        }
        let Ok(meta) = std::fs::symlink_metadata(&path) else {
            continue;
        };
        if !meta.is_file() || meta.file_type().is_symlink() {
            continue;
        }
        let Ok(bytes) = std::fs::read(&path) else {
            continue;
        };
        if let Ok(cp) = serde_json::from_slice::<Checkpoint>(&bytes) {
            all.push(cp);
        }
    }
    all.sort_by(|a, b| b.created_unix_ms.cmp(&a.created_unix_ms).then_with(|| b.id.cmp(&a.id)));
    Ok(all.iter().map(CheckpointSummary::from).collect())
}

#[derive(Clone, Debug, Serialize)]
pub struct CheckpointFileDiff {
    pub path: Text,
    pub existed_in_checkpoint: bool,
    pub exists_now: bool,
    pub checkpoint_source: Option<Text>,
    pub current_source: Option<Text>,
    pub changed: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct CheckpointDiff {
    pub id: Text,
    pub label: Text,
    pub created_unix_ms: u64,
    pub files: List<CheckpointFileDiff>,
}

/// Compare checkpoint `id` against current workspace files without mutating disk.
pub fn diff(workspace: &Workspace, id: &str) -> Result<CheckpointDiff> {
    ensure!(valid_id(id), "Invalid checkpoint ID");
    let path = workspace
        .root
        .join(".verum-studio")
        .join("checkpoints")
        .join(format!("{id}.json"));
    let meta = std::fs::symlink_metadata(&path).context("Checkpoint not found")?;
    ensure!(
        meta.is_file() && !meta.file_type().is_symlink(),
        "Invalid checkpoint file"
    );
    let bytes = std::fs::read(&path).context("Read checkpoint")?;
    let checkpoint: Checkpoint = serde_json::from_slice(&bytes).context("Parse checkpoint")?;
    let mut files = List::new();
    for entry in &checkpoint.files {
        ensure!(
            exposed(entry.path.as_str()),
            "Checkpoint contains non-exposed path"
        );
        let abs = workspace.document_path(entry.path.as_str())?;
        let (exists_now, current_source) = if abs.is_file() {
            let cur = std::fs::read_to_string(&abs).ok().map(Text::from);
            (true, cur)
        } else {
            (false, None)
        };
        let changed = entry.existed != exists_now || entry.source != current_source;
        files.push(CheckpointFileDiff {
            path: entry.path.clone(),
            existed_in_checkpoint: entry.existed,
            exists_now,
            checkpoint_source: entry.source.clone(),
            current_source,
            changed,
        });
    }
    Ok(CheckpointDiff {
        id: checkpoint.id,
        label: checkpoint.label,
        created_unix_ms: checkpoint.created_unix_ms,
        files,
    })
}

/// Atomically restore every file recorded in checkpoint `id`.
pub fn restore(workspace: &Workspace, id: &str) -> Result<CheckpointSummary> {
    ensure!(valid_id(id), "Invalid checkpoint ID");
    let path = workspace
        .root
        .join(".verum-studio")
        .join("checkpoints")
        .join(format!("{id}.json"));
    let meta = std::fs::symlink_metadata(&path).context("Unknown checkpoint")?;
    ensure!(meta.is_file() && !meta.file_type().is_symlink(), "Invalid checkpoint file");
    let bytes = std::fs::read(&path)?;
    let cp: Checkpoint = serde_json::from_slice(&bytes).context("Corrupted checkpoint")?;

    for file in &cp.files {
        ensure!(exposed(file.path.as_str()), "Checkpoint contains non-exposed path");
        let abs = workspace.document_path(file.path.as_str())?;
        if file.existed {
            let source = file
                .source
                .as_ref()
                .context("Checkpoint entry missing saved source")?;
            if let Some(parent) = abs.parent() {
                std::fs::create_dir_all(parent)?;
            }
            let mut temp = tempfile::NamedTempFile::new_in(abs.parent().context("Missing parent")?)?;
            temp.write_all(source.as_bytes())?;
            temp.as_file().sync_all()?;
            temp.persist(&abs)?;
        } else if abs.exists() && abs.is_file() {
            std::fs::remove_file(&abs)?;
        }
    }
    Ok(CheckpointSummary::from(&cp))
}

fn prune_old_checkpoints(dir: &Path) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut files: Vec<(u64, std::path::PathBuf)> = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("json") {
            continue;
        }
        let stamp = entry
            .metadata()
            .and_then(|m| m.modified())
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| d.as_millis() as u64)
            .unwrap_or(0);
        files.push((stamp, path));
    }
    if files.len() <= MAX_CHECKPOINTS {
        return;
    }
    files.sort_by(|a, b| b.0.cmp(&a.0));
    for (_, stale) in files.into_iter().skip(MAX_CHECKPOINTS) {
        let _ = std::fs::remove_file(stale);
    }
}
