//! Workspace paths and compare-and-swap edits shared by UI and agent tools.
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    io::{Read, Write},
    path::{Component, Path, PathBuf},
};
use verum_common::Text;

pub const SOURCE_LIMIT: usize = 512 * 1024;
#[derive(Clone, Debug, serde::Deserialize)]
pub struct FileEditSpec {
    pub path: Text,
    pub source: Text,
    #[serde(default)]
    pub expected: Option<Text>,
}
pub fn digest(bytes: &[u8]) -> Text {
    hex::encode(Sha256::digest(bytes)).into()
}

pub fn private_dir(root: &Path, components: &[&str]) -> Result<PathBuf> {
    let mut path = root.to_path_buf();
    for name in components {
        path.push(name);
        match std::fs::create_dir(&path) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e.into()),
        }
        ensure!(std::fs::symlink_metadata(&path)?.is_dir(), "Studio storage must be a regular directory");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o700))?;
        }
    }
    Ok(path)
}

pub struct Workspace {
    pub root: PathBuf,
}
impl Workspace {
    pub fn open(root: &Path) -> Result<Self> {
        let root = root.canonicalize().context("Open workspace directory")?;
        ensure!(root.is_dir(), "Workspace must be a directory");
        Ok(Self { root })
    }
    pub fn path(&self, relative: &str) -> Result<PathBuf> {
        ensure!(
            Path::new(relative).extension().is_some_and(|e| e == "vr"),
            "Select a .vr source file"
        );
        let path = self.document_path(relative)?;
        ensure!(
            path.parent().is_some_and(Path::is_dir),
            "Parent directory does not exist"
        );
        Ok(path)
    }
    /// Shared path boundary for project text, directory browsing and Git views.
    pub fn document_path(&self, relative: &str) -> Result<PathBuf> {
        ensure!(!relative.is_empty(), "Expected a workspace-relative path");
        // On Unix a URI scheme with a trailing colon is also a legal
        // directory name. Never reinterpret a virtual document as a file.
        ensure!(
            !crate::language::is_library_uri(relative),
            "Standard library sources are read-only and outside the workspace"
        );
        let relative = Path::new(relative);
        ensure!(
            relative
                .components()
                .all(|c| matches!(c, Component::Normal(_))),
            "Path must stay inside the workspace"
        );
        let mut path = self.root.clone();
        for component in relative.components() {
            let name = component.as_os_str().to_string_lossy();
            ensure!(
                !name.starts_with('.'),
                "Hidden workspace paths are not exposed"
            );
            path.push(component);
            match std::fs::symlink_metadata(&path) {
                Ok(meta) => ensure!(
                    !meta.file_type().is_symlink(),
                    "Symlink paths are not exposed"
                ),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(e.into()),
            }
        }
        Ok(path)
    }
    pub(super) fn source_input(&self, relative: &str, draft: Option<Text>) -> Result<(PathBuf, Text)> {
        let path = self.path(relative)?;
        let source = match draft {
            Some(source) => source,
            None => Self::read_text(&path)?,
        };
        Ok((path, source))
    }
    pub fn read(&self, relative: &str) -> Result<Value> {
        Self::read_at(relative, &self.path(relative)?)
    }
    pub fn read_document(&self, relative: &str) -> Result<Value> {
        Self::read_at(relative, &self.document_path(relative)?)
    }
    fn read_at(relative: &str, path: &Path) -> Result<Value> {
        let source = Self::read_text(path)?;
        Ok(json!({"path":relative, "hash":digest(source.as_bytes()), "source":source}))
    }
    fn read_text(path: &Path) -> Result<Text> {
        ensure!(path.metadata()?.is_file(), "Select a regular text file");
        ensure!(
            path.metadata()?.len() <= SOURCE_LIMIT as u64,
            "Source exceeds editor limit"
        );
        // The standard I/O boundary requires a Vec; retain Text in the model.
        let mut bytes = vec![];
        std::fs::File::open(path)?
            .take(SOURCE_LIMIT as u64 + 1)
            .read_to_end(&mut bytes)?;
        let source = Text::from_utf8(bytes)?;
        ensure!(source.len() <= SOURCE_LIMIT, "Source exceeds editor limit");
        ensure!(
            !source.contains("\0"),
            "Binary files cannot be edited as text"
        );
        Ok(source)
    }
    pub fn write(&self, relative: &str, source: &str, expected: Option<&str>) -> Result<Value> {
        self.path(relative)?;
        self.write_document(relative, source, expected)
    }
    pub fn write_document(
        &self,
        relative: &str,
        source: &str,
        expected: Option<&str>,
    ) -> Result<Value> {
        ensure!(source.len() <= SOURCE_LIMIT, "Source exceeds editor limit");
        ensure!(
            !source.contains('\0'),
            "Binary files cannot be edited as text"
        );
        let path = self.document_path(relative)?;
        ensure!(
            path.parent().is_some_and(Path::is_dir),
            "Parent directory does not exist"
        );
        if path.exists() {
            ensure!(path.is_file(), "Select a regular text file");
        }
        let actual = match std::fs::File::open(&path) {
            Ok(file) => {
                let mut bytes = vec![];
                file.take(SOURCE_LIMIT as u64 + 1).read_to_end(&mut bytes)?;
                ensure!(bytes.len() <= SOURCE_LIMIT, "Source exceeds editor limit");
                Some(digest(&bytes))
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => return Err(e.into()),
        };
        ensure!(
            actual.as_deref() == expected,
            "File changed on disk; reload and review before saving"
        );
        let mut temp = tempfile::NamedTempFile::new_in(path.parent().context("Missing parent")?)?;
        temp.write_all(source.as_bytes())?;
        if path.exists() {
            temp.as_file()
                .set_permissions(path.metadata()?.permissions())?;
        }
        temp.as_file().sync_all()?;
        // Serializes workbench edits; external writers are detected on the next read/save.
        if actual.is_none() {
            temp.persist_noclobber(&path)?;
        } else {
            temp.persist(&path)?;
        }
        Ok(json!({"path":relative,"source":source,"hash":digest(source.as_bytes())}))
    }
    /// Atomically apply compare-and-swap edits across multiple `.vr` files
    /// (e.g. multi-file `F2` rename). Pre-validates every file's path, size,
    /// binary guard, and disk SHA-256 BEFORE mutating disk, and automatically
    /// rolls back any written file if a later write fails (T5603).
    pub fn apply_edits(&self, edits: &[FileEditSpec]) -> Result<Value> {
        ensure!(!edits.is_empty(), "Provide at least one file edit");
        ensure!(edits.len() <= 64, "Atomic multi-file edit is bounded to 64 files");
        let mut seen = verum_common::Set::<Text>::new();
        let mut originals = verum_common::List::<(PathBuf, Option<Vec<u8>>)>::new();
        for edit in edits {
            ensure!(
                seen.insert(edit.path.clone()),
                "Duplicate path in atomic edit batch: {}",
                edit.path
            );
            ensure!(edit.source.len() <= SOURCE_LIMIT, "Source exceeds editor limit");
            ensure!(
                !edit.source.contains("\0"),
                "Binary files cannot be edited as text"
            );
            let abs = self.path(edit.path.as_str())?;
            let existing = match std::fs::File::open(&abs) {
                Ok(file) => {
                    let mut bytes = vec![];
                    file.take(SOURCE_LIMIT as u64 + 1).read_to_end(&mut bytes)?;
                    ensure!(bytes.len() <= SOURCE_LIMIT, "Source exceeds editor limit");
                    Some(bytes)
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(e) => return Err(e.into()),
            };
            let actual_hash = existing.as_deref().map(digest);
            ensure!(
                actual_hash.as_deref() == edit.expected.as_deref(),
                "File changed on disk before atomic apply: {}",
                edit.path
            );
            originals.push((abs, existing));
        }

        let mut applied = Vec::with_capacity(edits.len());
        for (idx, edit) in edits.iter().enumerate() {
            match self.write_document(
                edit.path.as_str(),
                edit.source.as_str(),
                edit.expected.as_deref(),
            ) {
                Ok(entry) => applied.push(entry),
                Err(err) => {
                    // Roll back every file already written in reverse order.
                    for prev_idx in (0..idx).rev() {
                        let (ref abs, ref orig) = originals[prev_idx];
                        match orig {
                            Some(bytes) => {
                                let _ = std::fs::write(abs, bytes);
                            }
                            None => {
                                let _ = std::fs::remove_file(abs);
                            }
                        }
                    }
                    return Err(err.context(format!(
                        "Atomic multi-file edit failed on `{}` and rolled back {idx} file(s)",
                        edit.path
                    )));
                }
            }
        }
        Ok(json!({ "files": applied, "count": applied.len() }))
    }
    pub fn list(&self) -> Result<Value> {
        self.source_page(None, Self::MAX_SOURCE_PAGE)
    }

    pub(crate) const MAX_SOURCE_PAGE: usize = 2000;

    /// Names are workspace-relative UTF-8. A trailing slash on a directory
    /// gives its descendants their correct position among sibling file names.
    pub fn source_page(&self, after: Option<&str>, limit: usize) -> Result<Value> {
        ensure!(
            (1..=Self::MAX_SOURCE_PAGE).contains(&limit),
            "Source page limit must be 1..2000"
        );
        if let Some(cursor) = after {
            ensure!(
                crate::project_files::exposed(cursor)
                    && cursor
                        .split('/')
                        .all(|part| !part.is_empty() && part != ".")
                    && Path::new(cursor).extension().is_some_and(|ext| ext == "vr"),
                "Source cursor must be a workspace-relative .vr path"
            );
        }
        let disappeared = |e: &std::io::Error| {
            matches!(e.kind(), std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory)
        };
        let mut pending = vec![String::new()];
        let mut files = Vec::with_capacity(limit);
        let mut has_more = false;
        while let Some(key) = pending.pop() {
            let directory = key.is_empty() || key.ends_with('/');
            if let Some(cursor) = after
                && key.as_str() <= cursor
                && !(directory && cursor.starts_with(&key))
            {
                continue;
            }
            if !directory {
                if files.len() == limit {
                    has_more = true;
                    break;
                }
                files.push(key);
                continue;
            }
            let mut children = Vec::new();
            // Strip the sort-key suffix so symlink_metadata inspects the
            // directory entry itself on Unix.
            let path = self.root.join(key.trim_end_matches('/'));
            // A queued directory can be removed or replaced between reads.
            // Check its current entry before opening it. Other I/O failures
            // carry the directory name instead of returning an incomplete page.
            let label = if key.is_empty() { "." } else { key.as_str() };
            if !key.is_empty() {
                match std::fs::symlink_metadata(&path) {
                    Ok(meta) if meta.is_dir() => {}
                    Ok(_) => continue,
                    Err(e) if disappeared(&e) => continue,
                    Err(e) => anyhow::bail!("Inspect source directory {label}: {e}"),
                }
            }
            let entries = match std::fs::read_dir(&path) {
                Ok(entries) => entries,
                Err(e) if !key.is_empty() && disappeared(&e) => continue,
                Err(e) => anyhow::bail!("Read source directory {label}: {e}"),
            };
            for entry in entries {
                let entry = match entry {
                    Ok(entry) => entry,
                    Err(e) if disappeared(&e) => continue,
                    Err(e) => anyhow::bail!("Read entry in source directory {label}: {e}"),
                };
                let name = entry.file_name();
                if name.as_encoded_bytes().starts_with(b".") {
                    continue;
                }
                let ty = match entry.file_type() {
                    Ok(ty) => ty,
                    Err(e) if disappeared(&e) => continue,
                    Err(e) => {
                        anyhow::bail!("Inspect entry {name:?} in source directory {label}: {e}")
                    }
                };
                if !ty.is_dir()
                    && !(ty.is_file()
                        && Path::new(&name).extension().is_some_and(|ext| ext == "vr"))
                {
                    continue;
                }
                let name = name
                    .to_str()
                    .with_context(|| format!("Source path {name:?} in {label} must be UTF-8"))?;
                if !crate::project_files::exposed(name) {
                    continue;
                }
                if ty.is_dir() {
                    children.push(format!("{key}{name}/"));
                } else {
                    children.push(format!("{key}{name}"));
                }
            }
            children.sort_unstable_by(|a, b| b.cmp(a));
            pending.extend(children);
        }
        let next = if has_more {
            files.last().cloned()
        } else {
            None
        };
        let files: Vec<_> = files.into_iter().map(|path| json!({"path":path})).collect();
        Ok(json!({"root":self.root,"files":files,"next":next}))
    }

    /// User-initiated creation of a new text file inside the workspace boundary.
    pub fn create_file(&self, relative: &str, content: &str) -> Result<Value> {
        ensure!(
            crate::project_files::exposed(relative),
            "Select an exposed workspace path"
        );
        self.write_document(relative, content, None)
    }

    /// User-initiated creation of a new directory inside the workspace boundary.
    pub fn create_dir(&self, relative: &str) -> Result<Value> {
        ensure!(
            crate::project_files::exposed(relative),
            "Select an exposed workspace path"
        );
        let path = self.document_path(relative)?;
        ensure!(
            path.parent().is_some_and(Path::is_dir),
            "Parent directory does not exist"
        );
        ensure!(!path.exists(), "Path already exists");
        std::fs::create_dir(&path).context("Create workspace directory")?;
        Ok(json!({"path": relative, "kind": "directory"}))
    }

    /// User-initiated rename/move of a file or directory strictly inside the workspace.
    pub fn rename_path(&self, from: &str, to: &str) -> Result<Value> {
        ensure!(
            crate::project_files::exposed(from) && crate::project_files::exposed(to),
            "Select exposed workspace paths"
        );
        ensure!(from != to, "Source and destination paths are identical");
        let src = self.document_path(from)?;
        let dst = self.document_path(to)?;
        let src_meta = std::fs::symlink_metadata(&src).context("Source path does not exist")?;
        ensure!(
            !src_meta.file_type().is_symlink(),
            "Symlink paths are not exposed"
        );
        ensure!(
            dst.parent().is_some_and(Path::is_dir),
            "Destination parent directory does not exist"
        );
        ensure!(
            std::fs::symlink_metadata(&dst).is_err(),
            "Destination path already exists"
        );
        std::fs::rename(&src, &dst).context("Rename workspace path")?;
        Ok(json!({"from": from, "to": to}))
    }

    /// User-initiated removal of a regular file or empty directory strictly inside the workspace.
    pub fn delete_path(&self, relative: &str) -> Result<Value> {
        ensure!(
            crate::project_files::exposed(relative),
            "Select an exposed workspace path"
        );
        let path = self.document_path(relative)?;
        let meta = std::fs::symlink_metadata(&path).context("Path does not exist")?;
        ensure!(!meta.file_type().is_symlink(), "Symlink paths are not exposed");
        if meta.is_file() {
            std::fs::remove_file(&path).context("Delete file")?;
            Ok(json!({"path": relative, "kind": "file", "deleted": true}))
        } else if meta.is_dir() {
            std::fs::remove_dir(&path)
                .context("Directory is not empty; remove its files first")?;
            Ok(json!({"path": relative, "kind": "directory", "deleted": true}))
        } else {
            anyhow::bail!("Only regular files and empty directories can be deleted")
        }
    }
}
