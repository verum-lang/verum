//! Bounded, lazy project discovery. The editor and agents consume the same paths.
use crate::workspace::Workspace;
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use std::path::Path;
use verum_common::{List, Text};

const DIRECTORY_LIMIT: usize = 10_000;
const SEARCH_VISIT_LIMIT: usize = 50_000;
const SEARCH_MATCH_LIMIT: usize = 200;
const GREP_FILE_LIMIT: usize = 2_000;
const GREP_PREVIEW_MAX: usize = 240;

#[derive(Clone, Serialize)]
pub struct GrepMatch {
    pub path: Text,
    pub line: usize,
    pub column: usize,
    pub text: Text,
}

#[derive(Serialize)]
pub struct GrepResult {
    pub query: Text,
    pub matches: List<GrepMatch>,
    pub files_searched: usize,
    pub truncated: bool,
}

#[derive(Clone, Serialize)]
pub struct Entry {
    pub path: Text,
    pub kind: &'static str,
    pub size: u64,
}
#[derive(Serialize)]
pub struct Listing {
    pub root: std::path::PathBuf,
    pub entries: List<Entry>,
    pub truncated: bool,
}
pub fn exposed(path: &str) -> bool {
    !path.is_empty()
        && Path::new(path).components().all(|component| {
            let std::path::Component::Normal(name) = component else {
                return false;
            };
            name.to_str().is_some_and(|name| {
                !name.starts_with('.') && !matches!(name, "target" | "node_modules" | "llvm")
            })
        })
}
impl Workspace {
    pub fn browse(&self, relative: &str) -> Result<Listing> {
        ensure!(
            relative.is_empty() || exposed(relative),
            "Select an exposed project directory"
        );
        let directory = if relative.is_empty() {
            self.root.clone()
        } else {
            self.document_path(relative)?
        };
        ensure!(directory.is_dir(), "Select a project directory");
        let mut entries = List::new();
        for entry in std::fs::read_dir(directory)? {
            let entry = entry?;
            let path = entry.path();
            let relative = path
                .strip_prefix(&self.root)?
                .to_str()
                .context("Project paths must be UTF-8")?
                .to_owned();
            #[cfg(windows)]
            let relative = relative.replace('\\', "/");
            if !exposed(&relative) {
                continue;
            }
            let ty = entry.file_type()?;
            if !ty.is_dir() && !ty.is_file() {
                continue;
            }
            ensure!(
                entries.len() < DIRECTORY_LIMIT,
                "Directory exceeds 10000 entries; narrow the workspace"
            );
            entries.push(Entry {
                path: relative.into(),
                kind: if ty.is_dir() { "directory" } else { "file" },
                size: if ty.is_file() {
                    entry.metadata()?.len()
                } else {
                    0
                },
            });
        }
        entries.sort_by(|a, b| {
            (a.kind != "directory")
                .cmp(&(b.kind != "directory"))
                .then_with(|| a.path.cmp(&b.path))
        });
        Ok(Listing {
            root: self.root.clone(),
            entries,
            truncated: false,
        })
    }
    pub fn search_files(&self, query: &str) -> Result<Listing> {
        let query = query.trim().to_lowercase();
        ensure!(
            !query.is_empty() && query.len() <= 256,
            "Search needs 1..256 characters"
        );
        let mut pending = List::new();
        pending.push(Text::new());
        let mut matches = List::new();
        let mut visited = 0;
        let mut truncated = false;
        'search: while let Some(directory) = pending.pop() {
            let listing = self.browse(&directory)?;
            for entry in listing.entries {
                visited += 1;
                if visited > SEARCH_VISIT_LIMIT {
                    truncated = true;
                    break 'search;
                }
                if entry.kind == "directory" {
                    pending.push(entry.path);
                } else if entry.path.to_lowercase().contains(&query) {
                    if matches.len() == SEARCH_MATCH_LIMIT {
                        truncated = true;
                        break 'search;
                    }
                    matches.push(entry);
                }
            }
        }
        matches.sort_by(|a, b| a.path.cmp(&b.path));
        Ok(Listing {
            root: self.root.clone(),
            entries: matches,
            truncated,
        })
    }

    /// Bounded workspace literal full-text search (skips binary, hidden, and oversized files).
    pub fn grep(
        &self,
        query: &str,
        case_sensitive: bool,
        path_prefix: Option<&str>,
    ) -> Result<GrepResult> {
        let trimmed = query.trim();
        ensure!(
            !trimmed.is_empty() && trimmed.len() <= 256,
            "Content search needs 1..256 characters"
        );
        if let Some(prefix) = path_prefix {
            ensure!(
                prefix.is_empty() || exposed(prefix),
                "Path filter must stay inside exposed workspace paths"
            );
        }
        let needle = if case_sensitive {
            trimmed.to_owned()
        } else {
            trimmed.to_lowercase()
        };
        let mut pending = List::new();
        pending.push(Text::from(path_prefix.unwrap_or("")));
        let mut matches = List::new();
        let mut visited = 0usize;
        let mut files_searched = 0usize;
        let mut truncated = false;
        'walk: while let Some(directory) = pending.pop() {
            let listing = self.browse(&directory)?;
            for entry in listing.entries {
                visited += 1;
                if visited > SEARCH_VISIT_LIMIT {
                    truncated = true;
                    break 'walk;
                }
                if entry.kind == "directory" {
                    pending.push(entry.path);
                    continue;
                }
                if entry.size > crate::workspace::SOURCE_LIMIT as u64 {
                    continue;
                }
                if files_searched >= GREP_FILE_LIMIT {
                    truncated = true;
                    break 'walk;
                }
                let Ok(abs_path) = self.document_path(&entry.path) else {
                    continue;
                };
                let Ok(bytes) = std::fs::read(&abs_path) else {
                    continue;
                };
                if bytes.len() > crate::workspace::SOURCE_LIMIT || bytes.contains(&0) {
                    continue;
                }
                let Ok(content) = std::str::from_utf8(&bytes) else {
                    continue;
                };
                files_searched += 1;
                for (line_idx, raw_line) in content.lines().enumerate() {
                    let lowered;
                    let haystack = if case_sensitive {
                        raw_line
                    } else {
                        lowered = raw_line.to_lowercase();
                        lowered.as_str()
                    };
                    let mut preview_cached: Option<Text> = None;
                    for (byte_col, _) in haystack.match_indices(&needle) {
                        let column = haystack[..byte_col].chars().count() + 1;
                        let preview = preview_cached.get_or_insert_with(|| {
                            Text::from(
                                raw_line
                                    .trim()
                                    .chars()
                                    .take(GREP_PREVIEW_MAX)
                                    .collect::<String>(),
                            )
                        });
                        matches.push(GrepMatch {
                            path: entry.path.clone(),
                            line: line_idx + 1,
                            column,
                            text: preview.clone(),
                        });
                        if matches.len() >= SEARCH_MATCH_LIMIT {
                            truncated = true;
                            break 'walk;
                        }
                    }
                }
            }
        }
        Ok(GrepResult {
            query: Text::from(trimmed),
            matches,
            files_searched,
            truncated,
        })
    }
}
