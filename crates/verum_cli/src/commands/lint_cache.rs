//! Per-file digest cache for `verum lint`.
//!
//! On a CI run that re-lints an unchanged repository, every file
//! parse and AST walk is wasted work — the diagnostics are
//! deterministic, so the result for *(content_hash, config_hash)*
//! is stable. This module persists that result on disk so the
//! second run becomes O(files) cache lookups instead of O(files)
//! parses.
//!
//! ## Layout
//!
//! ```text
//! target/lint-cache/
//!  <config-hash>/
//!  <source-hash>.json ← Vec<CachedIssue> for one file
//! ```
//!
//! `<config-hash>` covers the effective lint policy, including typed
//! rule settings, the CLI version and the diagnostic cache format.
//! A different policy produces a new directory. Old
//! directories become unreachable and are cleaned up by the GC step
//! (see [`gc`]). The per-file key hashes the source path and bytes because
//! diagnostics retain their locations and custom rules can be path-sensitive.
//!
//! ## Why JSON, not bincode
//!
//! The cache entries are tiny (a few KB tops) and reading them is
//! not the hot path — it's the *avoidance* of running passes that
//! makes this fast. JSON keeps the cache human-inspectable, which
//! is worth more than a 2-3× decode speedup for files this size.

use std::path::{Path, PathBuf};

use blake3::Hasher;
use serde::{Deserialize, Serialize};

use super::lint::{LintConfig, LintIssue, LintLevel};
use verum_common::{List, Text};

/// Bump when cached diagnostics or their on-disk representation become stale.
const CACHE_FORMAT_VERSION: u32 = 5;

/// Per-issue cache record. Mirrors `LintIssue` but uses `String`
/// for the rule name so it survives a serialisation round-trip;
/// the `'static str` invariant is restored on load via `Box::leak`.
#[derive(Debug, Clone, Serialize, Deserialize)]
struct CachedIssue {
    rule: String,
    level: LintLevel,
    file: PathBuf,
    line: usize,
    column: usize,
    message: String,
    suggestion: Option<String>,
    fixable: bool,
}

#[derive(Debug, Serialize, Deserialize)]
struct CacheFile {
    version: u32,
    issues: Vec<CachedIssue>,
}

/// Resolved cache configuration for one lint run. Built once at the
/// start of the run; passed by reference into the parallel walker.
pub struct LintCache {
    /// `target/lint-cache/<config-hash>/`. Per-file lookups append
    /// `<source-hash>.json` to this path.
    bucket: PathBuf,
    /// Whether reads + writes are honoured; `false` means the cache
    /// is bypassed (forces every file to re-lint).
    enabled: bool,
}

impl LintCache {
    /// Construct a cache rooted at `target/lint-cache/`. The
    /// `enabled` flag is the kill switch read from the CLI
    /// (`--no-cache`) or `[lint.cache].enabled = false`.
    pub fn new(target_dir: &Path, config: &LintConfig, enabled: bool) -> Self {
        let bucket = target_dir
            .join("lint-cache")
            .join(config_hash(config).to_hex().as_str());
        if enabled {
            // Best-effort directory creation. If the FS rejects us
            // we'll just miss every cache entry, which is correct
            // behaviour but not fast.
            let _ = std::fs::create_dir_all(&bucket);
        }
        LintCache { bucket, enabled }
    }

    /// Build a "cache disabled" handle. Callers that don't have a
    /// resolved config (or are running in single-file mode) use
    /// this to keep the lookup API uniform.
    pub fn disabled() -> Self {
        LintCache {
            bucket: PathBuf::new(),
            enabled: false,
        }
    }

    /// Compute the path the cache *would* use for a given source
    /// hash, regardless of whether the entry exists.
    fn entry_path(&self, source_hash: &str) -> PathBuf {
        self.bucket.join(format!("{source_hash}.json"))
    }

    /// Try to load cached issues for this source hash. Returns
    /// `None` if the cache is disabled, the file doesn't exist,
    /// the JSON is malformed, or the format version doesn't match.
    pub fn load(&self, source_hash: &str) -> Option<Vec<LintIssue>> {
        if !self.enabled {
            return None;
        }
        let path = self.entry_path(source_hash);
        let raw = std::fs::read(&path).ok()?;
        let parsed: CacheFile = serde_json::from_slice(&raw).ok()?;
        if parsed.version != CACHE_FORMAT_VERSION {
            return None;
        }
        Some(parsed.issues.into_iter().map(into_lint_issue).collect())
    }

    /// Persist this set of issues under the given source hash.
    /// Failures are silent — a write error means the next run
    /// re-lints the file, which is correct behaviour.
    pub fn store(&self, source_hash: &str, issues: &[LintIssue]) {
        if !self.enabled {
            return;
        }
        let entry = CacheFile {
            version: CACHE_FORMAT_VERSION,
            issues: issues.iter().map(from_lint_issue).collect(),
        };
        let payload = match serde_json::to_vec(&entry) {
            Ok(b) => b,
            Err(_) => return,
        };
        let path = self.entry_path(source_hash);
        // Atomic write: write to a sibling temp file, then rename.
        // Avoids a partially-written cache entry being read.
        let tmp = path.with_extension("json.tmp");
        if std::fs::write(&tmp, &payload).is_ok() {
            let _ = std::fs::rename(&tmp, &path);
        }
    }

    /// Clean every cache bucket that does *not* match the current
    /// config hash. Run once per CLI invocation that owns the cache
    /// — doing so on every read would amplify I/O in the common
    /// hit case.
    pub fn gc(&self) {
        if !self.enabled {
            return;
        }
        let parent = match self.bucket.parent() {
            Some(p) => p,
            None => return,
        };
        let our_dir = match self.bucket.file_name() {
            Some(n) => n.to_owned(),
            None => return,
        };
        let entries = match std::fs::read_dir(parent) {
            Ok(e) => e,
            Err(_) => return,
        };
        for entry in entries.flatten() {
            let name = entry.file_name();
            if name == our_dir {
                continue;
            }
            // Only touch directories we created — anything else
            // (a stray file, a lockfile from another tool) stays
            // put.
            if entry.path().is_dir() {
                let _ = std::fs::remove_dir_all(entry.path());
            }
        }
    }
}

/// A path is part of rule evaluation and of the resulting edit targets.
pub fn source_key(path: &Path, content: &str) -> String {
    let path_bytes = path.as_os_str().as_encoded_bytes();
    let mut hash = Hasher::new();
    hash.update(&(path_bytes.len() as u64).to_le_bytes());
    hash.update(path_bytes);
    hash.update(content.as_bytes());
    hash.finalize().to_hex().to_string()
}

/// Length-prefix each field and list. Configuration values can themselves
/// contain delimiters, and empty override slots still affect policy.
struct ConfigKey(Hasher);

impl ConfigKey {
    fn count(&mut self, count: usize) {
        self.0.update(&(count as u64).to_le_bytes());
    }

    fn text(&mut self, value: &str) {
        self.count(value.len());
        self.0.update(value.as_bytes());
    }

    fn optional(&mut self, value: Option<&str>) {
        self.0.update(&[value.is_some() as u8]);
        if let Some(s) = value {
            self.text(s);
        }
    }

    fn list<'a>(&mut self, values: impl ExactSizeIterator<Item = &'a str>) {
        self.count(values.len());
        for value in values {
            self.text(value);
        }
    }

    /// Preserve TOML scalar types and array order. A table is its sorted
    /// names followed by the corresponding values, independent of map order.
    /// Each node is queued once, without recursing on the source's nesting.
    fn rule_settings(&mut self, root: &toml::Value) {
        use toml::Value;
        let mut pending = List::new();
        pending.push(root);
        while let Some(value) = pending.pop() {
            self.text(value.type_str());
            match value {
                Value::String(text) => self.text(text),
                Value::Integer(n) => {
                    self.0.update(&n.to_le_bytes());
                }
                Value::Float(f) => {
                    self.0.update(&f.to_bits().to_le_bytes());
                }
                Value::Boolean(b) => {
                    self.0.update(&[*b as u8]);
                }
                Value::Datetime(dt) => self.text(&dt.to_string()),
                Value::Array(items) => {
                    self.count(items.len());
                    pending.extend(items.iter().rev());
                }
                Value::Table(table) => {
                    let mut entries: List<_> = table.iter().collect();
                    entries.sort_unstable_by_key(|&(name, _)| name);
                    self.list(entries.iter().map(|(name, _)| name.as_str()));
                    pending.extend(entries.into_iter().rev().map(|(_, value)| value));
                }
            }
        }
    }
}

/// Profiles are applied before cache construction. Hash the resulting
/// policy so an unused profile never invalidates an unrelated lint run.
fn config_hash(config: &LintConfig) -> blake3::Hash {
    let LintConfig {
        extends,
        disabled,
        denied,
        allowed,
        warned,
        severity_map,
        rules,
        per_file_overrides,
        profiles: _,
        custom_rules,
    } = config;
    let mut key = ConfigKey(Hasher::new());
    key.0.update(&CACHE_FORMAT_VERSION.to_le_bytes());
    key.text(env!("CARGO_PKG_VERSION"));
    key.optional(extends.as_deref());

    for set in [disabled, denied, allowed, warned] {
        let mut entries: List<_> = set.iter().map(|s| s.as_str()).collect();
        entries.sort_unstable();
        key.list(entries.into_iter());
    }
    let mut levels: List<_> = severity_map.iter().collect();
    levels.sort_unstable_by_key(|&(name, _)| name);
    key.count(levels.len());
    for (name, level) in levels {
        key.text(name);
        key.text(level.as_str());
    }
    let mut settings: List<_> = rules.iter().collect();
    settings.sort_unstable_by_key(|&(name, _)| name);
    key.count(settings.len());
    for (name, value) in settings {
        key.text(name);
        key.rule_settings(value);
    }

    // The first match wins between equally specific file patterns.
    key.count(per_file_overrides.len());
    for (pattern, policy) in per_file_overrides {
        key.text(pattern);
        for slot in [&policy.allow, &policy.deny, &policy.warn, &policy.disable] {
            key.list(slot.iter().map(|s| s.as_str()));
        }
    }
    key.count(custom_rules.len());
    for rule in custom_rules {
        key.text(&rule.name);
        key.text(&rule.pattern);
        key.text(&rule.message);
        key.text(rule.level.as_str());
        key.list(rule.paths.iter().map(|s| s.as_str()));
        key.list(rule.exclude.iter().map(|s| s.as_str()));
        key.optional(rule.suggestion.as_deref());
        key.0.update(&[rule.ast_match.is_some() as u8]);
        if let Some(spec) = &rule.ast_match {
            key.text(&spec.kind);
            key.optional(spec.method.as_deref());
            key.optional(spec.path.as_deref());
            key.optional(spec.name.as_deref());
        }
    }
    key.0.finalize()
}

fn from_lint_issue(issue: &LintIssue) -> CachedIssue {
    CachedIssue {
        rule: issue.rule.to_string(),
        level: issue.level,
        file: issue.file.clone(),
        line: issue.line,
        column: issue.column,
        message: issue.message.clone(),
        suggestion: issue.suggestion.as_ref().map(|t| t.as_str().to_string()),
        fixable: issue.fixable,
    }
}

fn into_lint_issue(cached: CachedIssue) -> LintIssue {
    // The rule name on `LintIssue` is `&'static str` — built-in
    // rules use string literals, custom rules already leak their
    // names. Cache loads need the same lifetime, so we leak here
    // too. The leak is bounded by the number of distinct rule
    // names a single process ever loads from cache (~tens), which
    // is small.
    let rule_static: &'static str = Box::leak(cached.rule.into_boxed_str());
    LintIssue {
        rule: rule_static,
        level: cached.level,
        file: cached.file,
        line: cached.line,
        column: cached.column,
        message: cached.message,
        suggestion: cached.suggestion.map(Text::from),
        fixable: cached.fixable,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{HashMap, HashSet};

    fn empty_config() -> LintConfig {
        LintConfig {
            extends: None,
            disabled: HashSet::new(),
            denied: HashSet::new(),
            allowed: HashSet::new(),
            warned: HashSet::new(),
            severity_map: HashMap::new(),
            rules: HashMap::new(),
            per_file_overrides: Vec::new(),
            profiles: HashMap::new(),
            custom_rules: Vec::new(),
        }
    }

    #[test]
    fn config_hash_changes_with_severity_map() {
        let mut c1 = empty_config();
        let h_empty = config_hash(&c1);
        c1.severity_map
            .insert("todo-in-code".into(), LintLevel::Error);
        let h_changed = config_hash(&c1);
        assert_ne!(h_empty, h_changed, "severity change must reshape the hash");
    }

    #[test]
    fn config_hash_is_order_independent() {
        let mut c1 = empty_config();
        c1.severity_map.insert("a".into(), LintLevel::Warning);
        c1.severity_map.insert("b".into(), LintLevel::Error);
        let h1 = config_hash(&c1);

        let mut c2 = empty_config();
        c2.severity_map.insert("b".into(), LintLevel::Error);
        c2.severity_map.insert("a".into(), LintLevel::Warning);
        let h2 = config_hash(&c2);
        assert_eq!(h1, h2, "hash must not depend on insertion order");
    }

    #[test]
    fn source_key_distinguishes_paths_and_content() {
        let a = source_key(Path::new("a.vr"), "fn main() { let x = 1; }");
        let b = source_key(Path::new("a.vr"), "fn main() { let x = 2; }");
        assert_ne!(a, b);
        assert_ne!(a, source_key(Path::new("b.vr"), "fn main() { let x = 1; }"));
    }

    #[test]
    fn store_and_load_round_trip() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let cfg = empty_config();
        let cache = LintCache::new(tmp.path(), &cfg, true);
        let sh = source_key(Path::new("a.vr"), "fn main() {}");
        let issues = vec![LintIssue {
            rule: "todo-in-code",
            level: LintLevel::Warning,
            file: PathBuf::from("a.vr"),
            line: 1,
            column: 5,
            message: "TODO".to_string(),
            suggestion: None,
            fixable: false,
        }];
        cache.store(&sh, &issues);
        let loaded = cache.load(&sh).expect("cache hit expected");
        assert_eq!(loaded.len(), 1);
        assert_eq!(loaded[0].rule, "todo-in-code");
        assert_eq!(loaded[0].line, 1);
    }

    #[test]
    fn disabled_cache_returns_none_and_does_not_persist() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let cfg = empty_config();
        let cache = LintCache::new(tmp.path(), &cfg, false);
        let sh = source_key(Path::new("a.vr"), "fn main() {}");
        cache.store(&sh, &[]);
        assert!(cache.load(&sh).is_none());
    }
}
