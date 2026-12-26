//! End-to-end script-mode context (P3.3 + P1.7 + P2.2 + P3.1 glue).
//!
//! The script runner needs to gather a lot of state before it can
//! execute: source bytes, frontmatter, merged permission
//! set, cache key, lockfile path. Doing this inline at every call site
//! invites drift; this module centralises it as a single
//! [`ScriptContext`] value built in one shot from a path + caller
//! options.
//!
//! ```text
//!  path on disk
//!  │
//!  ▼
//!  read bytes ──► retain original bytes for a possible lockfile
//!  │
//!  ▼
//!  extract frontmatter ──► validate
//!  │
//!  ▼
//!  merge frontmatter + CLI flags ──► PermissionSet
//!  │
//!  ▼
//!  cache key (raw bytes, compiler identity, resolved options)
//! ```
//!
//! The cache key consumes the original bytes directly. Only
//! [`ScriptContext::fresh_lockfile`] needs a separate source-only digest.
//! Building the context does not open the cache or the lockfile.

use crate::script::cache::{
    CacheDep, CacheEntry, CacheError, CacheKey, ScriptCache, key_for,
};
use crate::script::frontmatter::{self, Frontmatter, FrontmatterError};
use crate::script::lockfile::ScriptLockfile;
use crate::script::permission_flags::{
    BuildError as PermissionBuildError, PermissionFlags, build_permission_set,
};
use crate::script::permissions::PermissionSet;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use verum_compiler::session::Session;

/// All script-mode state a runner needs to start executing.
#[derive(Debug, Clone)]
pub struct ScriptContext {
    /// Physical path selected before reading a disk entry, or an absolute
    /// virtual path for buffers without a corresponding file.
    pub source_path: PathBuf,

    /// Raw source bytes. Held in memory because every downstream step
    /// (lex, hash, frontmatter extract) needs them; reading once is
    /// cheaper than re-reading.
    pub source: Vec<u8>,

    /// Parsed inline metadata, if any. `None` for plain scripts with
    /// no `// /// script` block.
    pub frontmatter: Option<Frontmatter>,

    /// Merged permission set: frontmatter + run defaults + CLI flags,
    /// or the [`--allow-all`/`--deny-all`] override result.
    pub permissions: PermissionSet,

    /// Distinguishes legacy unrestricted execution from an explicit empty policy.
    permission_policy_requested: bool,

    /// Cache key for this (source, compiler, extra-flags) tuple.
    pub cache_key: CacheKey,

    /// Toolchain version that built this context. Pinned so cache
    /// stores carry the right diagnostic and lockfile verification
    /// keys on the same string.
    pub compiler_version: String,
}

/// Caller-supplied options. Toolchain + flags are required; permission
/// CLI flags are optional (default = no extra grants).
#[derive(Debug, Clone, Default)]
pub struct ScriptContextOptions {
    /// CLI permission flags (`--allow`, `--allow-all`, `--deny-all`).
    pub flags: PermissionFlags,

    /// Toolchain version stamp. Mixed into the cache key so a compiler
    /// upgrade invalidates the cache, and stored verbatim in the
    /// lockfile so verify_against can detect drift.
    pub compiler_version: String,

    /// Extra cache-key contributors: profile tier, opt-level, verify
    /// mode, etc. Order is preserved and contributes to the digest, so
    /// callers should canonicalise (e.g. sort) before passing.
    pub extra_cache_flags: Vec<String>,
}

/// Failure mode for [`ScriptContext::from_path`].
#[derive(Debug)]
pub enum ScriptContextError {
    /// I/O error reading the script file. Path is the offending one.
    Io { path: PathBuf, source: io::Error },
    /// Frontmatter extraction or validation failed.
    Frontmatter(FrontmatterError),
    /// Compiler content identity could not be established. No cache key is usable.
    CompilerIdentity(io::Error),
    /// Permission flag merging failed (bad scope, conflicting overrides).
    Permissions(PermissionBuildError),
}

impl std::fmt::Display for ScriptContextError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io { path, source } => {
                write!(f, "read script {}: {source}", path.display())
            }
            Self::Frontmatter(e) => write!(f, "frontmatter: {e}"),
            Self::CompilerIdentity(e) => write!(f, "identify script compiler: {e}"),
            Self::Permissions(e) => write!(f, "permissions: {e}"),
        }
    }
}

impl std::error::Error for ScriptContextError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            Self::Frontmatter(e) => Some(e),
            Self::CompilerIdentity(e) => Some(e),
            Self::Permissions(e) => Some(e),
        }
    }
}

impl From<FrontmatterError> for ScriptContextError {
    fn from(e: FrontmatterError) -> Self {
        Self::Frontmatter(e)
    }
}

impl From<PermissionBuildError> for ScriptContextError {
    fn from(e: PermissionBuildError) -> Self {
        Self::Permissions(e)
    }
}

/// The same owned bytes feed profile selection, identity and compilation.
/// Keep the validated header private so it cannot be paired with other bytes.
pub(crate) struct ScriptSnapshot {
    source_path: PathBuf,
    source: verum_common::List<u8>,
    frontmatter: Option<Frontmatter>,
}

impl ScriptSnapshot {
    pub(crate) fn read(path: &Path) -> Result<Self, ScriptContextError> {
        let read_error = |source| ScriptContextError::Io {
            path: path.to_path_buf(),
            source,
        };
        // Resolve before opening: the alias may change during profile or
        // feature resolution. Do not derive a second identity from it.
        let source_path = fs::canonicalize(path).map_err(read_error)?;
        let source = fs::read(&source_path).map_err(read_error)?;
        Self::parse(source_path, source.into())
    }

    /// The label of anonymous stdin or eval is never a filesystem alias.
    pub(crate) fn anonymous(
        label: &Path,
        source: verum_common::List<u8>,
    ) -> Result<Self, ScriptContextError> {
        Self::parse(label.to_owned(), source)
    }

    pub(crate) fn from_buffer(
        path: &Path,
        source: verum_common::List<u8>,
    ) -> Result<Self, ScriptContextError> {
        let source_path = Session::entry_path_identity(path).map_err(|source| {
            ScriptContextError::Io { path: path.to_path_buf(), source }
        })?;
        Self::parse(source_path, source)
    }

    pub(crate) fn source_path(&self) -> &Path {
        &self.source_path
    }

    fn parse(
        source_path: PathBuf,
        source: verum_common::List<u8>,
    ) -> Result<Self, ScriptContextError> {
        let frontmatter = match std::str::from_utf8(&source) {
            Ok(text) => frontmatter::extract_and_validate(text)?.map(|e| e.frontmatter),
            // Preserve the diagnostic for invalid UTF-8 at source admission.
            Err(_) => None,
        };
        Ok(Self {
            source_path,
            source,
            frontmatter,
        })
    }

    pub(crate) fn has_shebang(&self) -> bool {
        super::starts_with_shebang(&self.source)
    }

    pub(crate) fn profile(&self) -> Option<&frontmatter::ProfileOverrides> {
        self.frontmatter.as_ref()?.profile.as_ref()
    }
}

impl ScriptContext {
    /// Build a context from a path on disk and caller options.
    pub fn from_path(path: &Path, opts: &ScriptContextOptions) -> Result<Self, ScriptContextError> {
        Self::from_snapshot(ScriptSnapshot::read(path)?, opts)
    }

    /// Accept an already-read source, including in-memory scripts.
    pub fn from_source(
        path: &Path,
        source: Vec<u8>,
        opts: &ScriptContextOptions,
    ) -> Result<Self, ScriptContextError> {
        Self::from_snapshot(ScriptSnapshot::from_buffer(path, source.into())?, opts)
    }

    pub(crate) fn from_snapshot(
        snapshot: ScriptSnapshot,
        opts: &ScriptContextOptions,
    ) -> Result<Self, ScriptContextError> {
        let ScriptSnapshot {
            source_path,
            source,
            frontmatter,
        } = snapshot;
        let permissions = build_permission_set(frontmatter.as_ref(), &opts.flags)?;

        let permission_policy_requested = opts.flags.allow_all
            || opts.flags.deny_all
            || !opts.flags.allow.is_empty()
            || frontmatter.as_ref().is_some_and(|fm| {
                fm.permissions.is_some()
                    || fm.run.as_ref().is_some_and(|run| {
                        run.default_permissions.is_some()
                    })
            });
        let cache_flags = Self::cache_flags(opts, permission_policy_requested);
        let extra_refs: Vec<&str> = cache_flags.iter().map(|s| s.as_str()).collect();
        let cache_key = key_for(&source, &opts.compiler_version, &extra_refs)
            .map_err(ScriptContextError::CompilerIdentity)?;

        Ok(Self {
            source_path,
            source: source.into(),
            frontmatter,
            permissions,
            permission_policy_requested,
            cache_key,
            compiler_version: opts.compiler_version.clone(),
        })
    }

    fn cache_flags(opts: &ScriptContextOptions, permission_policy_requested: bool) -> Vec<String> {
        // Native caches contain baked permissions. Even an explicit empty policy
        // must have a different identity from the legacy unrestricted execution.
        let mut cache_flags = opts.extra_cache_flags.clone();
        cache_flags.push(format!("permission-policy-v1={permission_policy_requested}"));
        cache_flags.push(format!(
            "allow-all={};deny-all={}",
            opts.flags.allow_all, opts.flags.deny_all
        ));
        let mut grants = opts.flags.allow.clone();
        grants.sort();
        for grant in grants {
            cache_flags.push(format!("allow={grant}"));
        }
        cache_flags
    }

    /// Compare effective script inputs across two *different* executables.
    /// This is not a cache key. Disk caches also require the exact executable
    /// fingerprint, so only the worker can look up native artifacts.
    pub(crate) fn native_admission(&self, opts: &ScriptContextOptions) -> blake3::Hash {
        let mut state = blake3::Hasher::new_derive_key("verum native script admission v1");
        let mut add = |bytes: &[u8]| {
            state.update(&(bytes.len() as u64).to_le_bytes());
            state.update(bytes);
        };
        add(self.source_path.as_os_str().as_encoded_bytes());
        add(&self.source);
        for flag in Self::cache_flags(opts, self.permission_policy_requested) {
            add(flag.as_bytes());
        }
        state.finalize()
    }

    /// A retargeted alias no longer names the project used to build this entry.
    pub(crate) fn matches_entry(&self, input: &Path) -> bool {
        Session::entry_path_identity(input).is_ok_and(|path| path == self.source_path)
    }

    /// The one policy-selection boundary for interpreter and native execution.
    /// `Some(empty)` is enforced denial; `None` is the legacy unrestricted mode.
    pub fn enforced_permissions(&self) -> Option<&PermissionSet> {
        self.permission_policy_requested.then_some(&self.permissions)
    }

    /// Conventional sidecar lockfile path: `<script>.lock` next to the
    /// source. Computed lazily — caller decides whether to actually
    /// read/write it.
    pub fn lockfile_path(&self) -> PathBuf {
        ScriptLockfile::sidecar_path(&self.source_path)
    }

    /// Cache lookup using this context's [`cache_key`]. Returns
    /// `Ok(Some(entry))` on hit, `Ok(None)` on miss, `Err(e)` on I/O
    /// failure or schema-incompatibility.
    pub fn cache_lookup(&self, cache: &ScriptCache) -> Result<Option<CacheEntry>, CacheError> {
        cache.lookup_if(self.cache_key, |meta| {
            if meta.source_len != self.source.len() as u64 {
                tracing::warn!(
                    "script cache: stale source length for {}",
                    self.source_path.display(),
                );
                return false;
            }
            // Changing a mount leaves the entry source unchanged. Recheck
            // bytes even if file size and modification time stayed the same.
            meta.deps.iter().all(|dep| {
                let current = dep.matches_disk();
                if !current {
                    tracing::debug!(
                        "script cache: dependency {} of {} changed since compilation",
                        dep.path(),
                        self.source_path.display(),
                    );
                }
                current
            })
        })
    }

    /// Cache store for the compiled VBC produced from this context's
    /// source. Consistent metadata: source path + length + compiler
    /// version are pinned to the values this context already holds.
    /// `deps` is the transitive mount closure the compile read — see
    /// [`CacheMeta::deps`]. Pass an empty vector only for a source with
    /// no mounts; passing one for a script that HAS mounts re-opens
    /// T1003 (a stale hit after a mounted module changes).
    pub fn cache_store(
        &self,
        cache: &ScriptCache,
        vbc: &[u8],
        deps: Vec<CacheDep>,
    ) -> Result<(), CacheError> {
        cache.store(
            self.cache_key,
            vbc,
            self.source_path.display().to_string(),
            self.source.len() as u64,
            self.compiler_version.clone(),
            deps,
        )
    }

    /// Hash the same snapshot used for the cache key, even if the file changed
    /// while dependencies were being resolved. Cache hits and scripts without
    /// dependencies never need this second pass.
    pub fn fresh_lockfile(&self, deps: Vec<crate::script::lockfile::LockedDep>) -> ScriptLockfile {
        ScriptLockfile::new(
            self.source_path.clone(),
            ScriptLockfile::hash_source(&self.source),
            self.compiler_version.clone(),
            deps,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::script::cache::ScriptCache;
    use crate::script::permissions::PermissionRequest;
    use std::fs;
    use tempfile::TempDir;

    fn write_script(dir: &Path, name: &str, body: &str) -> PathBuf {
        let path = dir.join(name);
        fs::write(&path, body).expect("write script");
        path
    }

    fn opts_with_compiler(version: &str) -> ScriptContextOptions {
        ScriptContextOptions {
            flags: PermissionFlags::default(),
            compiler_version: version.to_string(),
            extra_cache_flags: Vec::new(),
        }
    }

    #[test]
    fn from_path_plain_script_no_frontmatter() {
        let tmp = TempDir::new().unwrap();
        let path = write_script(tmp.path(), "plain.vr", "fn main() { 0 }\n");
        let ctx = ScriptContext::from_path(&path, &opts_with_compiler("0.1.0")).unwrap();
        assert!(ctx.frontmatter.is_none());
        assert!(ctx.permissions.is_empty());
        assert_eq!(ctx.compiler_version, "0.1.0");
        assert_eq!(ctx.source, b"fn main() { 0 }\n");
        let flags = [
            "permission-policy-v1=false",
            "allow-all=false;deny-all=false",
        ];
        assert_eq!(
            ctx.cache_key,
            key_for(b"fn main() { 0 }\n", "0.1.0", &flags).unwrap()
        );
    }

    #[test]
    fn from_path_with_frontmatter_and_permissions() {
        let tmp = TempDir::new().unwrap();
        let body = "// /// script\n\
                    // permissions = [\"net=api.example.com:443\"]\n\
                    // ///\n\
                    fn main() { 0 }\n";
        let path = write_script(tmp.path(), "x.vr", body);
        let ctx = ScriptContext::from_path(&path, &opts_with_compiler("0.1.0")).unwrap();
        assert!(ctx.frontmatter.is_some());
        assert_eq!(
            ctx.frontmatter.as_ref().unwrap().permissions.as_ref().unwrap().len(),
            1
        );
        assert!(
            ctx.permissions
                .check(&PermissionRequest::Net {
                    host: "api.example.com",
                    port: Some(443),
                })
                .is_ok()
        );
    }

    #[test]
    fn from_path_returns_io_error_for_missing_script() {
        let tmp = TempDir::new().unwrap();
        let absent = tmp.path().join("absent.vr");
        let err = ScriptContext::from_path(&absent, &opts_with_compiler("0.1.0")).unwrap_err();
        assert!(matches!(err, ScriptContextError::Io { .. }));
    }

    #[test]
    fn cli_flags_extend_frontmatter_grants() {
        let tmp = TempDir::new().unwrap();
        let body = "// /// script\n// permissions = [\"net=api.x\"]\n// ///\nfn main() {}\n";
        let path = write_script(tmp.path(), "x.vr", body);
        let opts = ScriptContextOptions {
            flags: PermissionFlags {
                allow: vec!["fs:read=./data".to_string()],
                ..Default::default()
            },
            compiler_version: "0.1.0".to_string(),
            extra_cache_flags: Vec::new(),
        };
        let ctx = ScriptContext::from_path(&path, &opts).unwrap();
        assert_eq!(ctx.permissions.len(), 2);
        assert!(
            ctx.permissions
                .check(&PermissionRequest::FsRead(Path::new("./data/file")))
                .is_ok()
        );
    }

    #[test]
    fn deny_all_overrides_frontmatter() {
        let tmp = TempDir::new().unwrap();
        let body = "// /// script\n// permissions = [\"net\"]\n// ///\nfn main() {}\n";
        let path = write_script(tmp.path(), "x.vr", body);
        let opts = ScriptContextOptions {
            flags: PermissionFlags {
                deny_all: true,
                ..Default::default()
            },
            compiler_version: "0.1.0".to_string(),
            extra_cache_flags: Vec::new(),
        };
        let ctx = ScriptContext::from_path(&path, &opts).unwrap();
        assert!(ctx.permissions.is_empty());
    }

    #[test]
    fn invalid_frontmatter_permission_surfaces_as_error() {
        let tmp = TempDir::new().unwrap();
        let body = "// /// script\n// permissions = [\"kernel=/dev/mem\"]\n// ///\nfn main() {}\n";
        let path = write_script(tmp.path(), "x.vr", body);
        let err = ScriptContext::from_path(&path, &opts_with_compiler("0.1.0")).unwrap_err();
        // Frontmatter validate catches it first.
        assert!(matches!(err, ScriptContextError::Frontmatter(_)));
    }

    #[test]
    fn cache_key_changes_with_compiler() {
        let tmp = TempDir::new().unwrap();
        let path = write_script(tmp.path(), "x.vr", "fn main() {}\n");
        let a = ScriptContext::from_path(&path, &opts_with_compiler("0.1.0")).unwrap();
        let b = ScriptContext::from_path(&path, &opts_with_compiler("0.2.0")).unwrap();
        assert_ne!(a.cache_key, b.cache_key);
    }

    #[test]
    fn cache_key_changes_with_extra_flags() {
        let tmp = TempDir::new().unwrap();
        let path = write_script(tmp.path(), "x.vr", "fn main() {}\n");
        let plain = ScriptContext::from_path(&path, &opts_with_compiler("0.1.0")).unwrap();
        let with_flags = ScriptContext::from_path(
            &path,
            &ScriptContextOptions {
                compiler_version: "0.1.0".into(),
                extra_cache_flags: vec!["tier=1".into(), "opt=2".into()],
                ..Default::default()
            },
        )
        .unwrap();
        assert_ne!(plain.cache_key, with_flags.cache_key);
        assert_eq!(
            plain.fresh_lockfile(Vec::new()).source_hash,
            with_flags.fresh_lockfile(Vec::new()).source_hash
        );
    }

    #[test]
    fn cache_key_stable_across_runs() {
        let tmp = TempDir::new().unwrap();
        let path = write_script(tmp.path(), "x.vr", "fn main() { 1 + 1 }\n");
        let a = ScriptContext::from_path(&path, &opts_with_compiler("0.1.0")).unwrap();
        let b = ScriptContext::from_path(&path, &opts_with_compiler("0.1.0")).unwrap();
        assert_eq!(a.cache_key, b.cache_key);
    }

    #[test]
    fn lockfile_path_is_sidecar() {
        let tmp = TempDir::new().unwrap();
        let path = write_script(tmp.path(), "script.vr", "fn main() {}\n");
        let ctx = ScriptContext::from_path(&path, &opts_with_compiler("0.1.0")).unwrap();
        let lock_path = ctx.lockfile_path();
        assert!(lock_path.to_string_lossy().ends_with("script.vr.lock"));
    }

    #[test]
    fn cache_store_then_lookup_round_trip() {
        let tmp = TempDir::new().unwrap();
        let cache_root = tmp.path().join("cache");
        let cache = ScriptCache::at(cache_root).unwrap();
        let path = write_script(tmp.path(), "x.vr", "fn main() { 7 }\n");
        let ctx = ScriptContext::from_path(&path, &opts_with_compiler("0.1.0")).unwrap();

        // Initial lookup is a miss.
        assert!(ctx.cache_lookup(&cache).unwrap().is_none());

        // Store + re-lookup hits.
        // Empty dep list: this test is about the entry itself, and the
        // closure it records is covered by tests/script_cache_closure.rs.
        ctx.cache_store(&cache, b"\x01\x02\x03 fake VBC", Vec::new())
            .unwrap();
        let entry = ctx.cache_lookup(&cache).unwrap().expect("hit");
        assert_eq!(entry.vbc, b"\x01\x02\x03 fake VBC");
        assert_eq!(entry.meta.compiler_version, "0.1.0");
        assert_eq!(entry.meta.source_len, ctx.source.len() as u64);
        assert!(entry.meta.source_path.contains("x.vr"));
    }

    #[test]
    fn fresh_lockfile_pins_context_metadata() {
        let tmp = TempDir::new().unwrap();
        let original = "fn main() { 1 }\r\n";
        let changed = "fn main() { 2 }\r\n";
        let path = write_script(tmp.path(), "x.vr", original);
        let ctx = ScriptContext::from_path(&path, &opts_with_compiler("0.7.3")).unwrap();
        fs::write(&path, changed).unwrap();
        let lf = ctx.fresh_lockfile(Vec::new());
        assert_eq!(
            lf.source_hash,
            ScriptLockfile::hash_source(original.as_bytes())
        );
        assert!(lf.verify_against(original.as_bytes(), "0.7.3").is_fresh());
        assert!(!lf.verify_against(changed.as_bytes(), "0.7.3").is_fresh());
        assert_eq!(lf.source_path, ctx.source_path);
        assert_eq!(lf.compiler_version, "0.7.3");
        assert!(lf.deps.is_empty());
    }

    #[test]
    fn from_source_skips_disk_io() {
        let path = Path::new("/non/existent/synthetic.vr");
        let ctx = ScriptContext::from_source(
            path,
            b"fn main() {}\n".to_vec(),
            &opts_with_compiler("0.1.0"),
        )
        .unwrap();
        // Source path falls back to input when canonicalize fails.
        assert!(ctx.source_path.to_string_lossy().contains("synthetic.vr"));
        assert!(ctx.frontmatter.is_none());
        let lock = ctx.fresh_lockfile(Vec::new());
        assert!(lock.verify_against(b"fn main() {}\n", "0.1.0").is_fresh());
    }

    #[test]
    fn non_utf8_source_skips_frontmatter_silently() {
        let tmp = TempDir::new().unwrap();
        let path = tmp.path().join("bin.vr");
        // Mid-byte invalid UTF-8 sequence.
        let bytes = [0xFFu8, 0xFE, 0xFD, b'\n'];
        fs::write(&path, bytes).unwrap();
        let ctx = ScriptContext::from_path(&path, &opts_with_compiler("0.1.0")).unwrap();
        assert!(ctx.frontmatter.is_none());
        assert!(ctx.permissions.is_empty());
        assert!(
            ctx.fresh_lockfile(Vec::new())
                .verify_against(&bytes, "0.1.0")
                .is_fresh()
        );
    }
}
