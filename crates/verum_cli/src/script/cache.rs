//! Content-addressed cache for compiled Verum scripts.
//!
//! P1.7 — script cache lives at `~/.verum/script-cache/<blake3>/`. Each
//! directory holds:
//!
//! ```text
//! <blake3-hex>/
//! ├── cog.vbc — the compiled VBC bytecode
//! └── meta.toml — typed metadata (schema, key components, timestamps)
//! ```
//!
//! # Cache key
//!
//! The key includes the wire schema, VBC version, interpreter platform,
//! compiler identity, source bytes, compiler version and ordered flags.
//! Each variable-length field has an explicit byte length.
//!
//! Every field is part of the digest because a source file alone does NOT
//! determine the compilation output:
//!
//!  * the **compiler identity** comes from verum_compiler::cache_identity.
//!    It uses a recognized linker build ID and file length where available,
//!    and hashes all bytes otherwise. Unreadable executables and observed
//!    changes during reading prevent key creation.
//!    This is a cache discriminator, not authentication of an executable.
//!  * a different compiler **version** string may emit different VBC for
//!  the same source (e.g. an intrinsic-name change, a codegen optimisation
//!  pass that landed mid-release);
//!  * profile **flags** (verify mode, tier, opt-level) change the bytecode
//!  materially;
//!  * the **VBC version** follows the writer automatically. The separate
//!  [`WIRE_SCHEMA_VERSION`] covers changes to interpreter conventions.
//!
//! Executables must remain immutable while running. Cache lookup also checks
//! the source/dependency metadata; a key alone is not a validity certificate.
//!
//! # Publication and lookup
//!
//! A writer stages a complete entry under a unique temporary name. Replacing
//! a directory can leave a brief miss. A reader validates the descriptor
//! and dependencies before opening the payload and checks the bytes read
//! against that descriptor. Mounted inputs can change between generations
//! even if the key stays the same.
//!
//! Access time uses the payload file timestamp. Touches are best effort
//! and throttled. Listing and automatic pruning ignore in-progress writes.
//! Operator-supplied budgets apply to the encoded payload and its descriptor.

use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};
use verum_common::{List, Maybe, Text};

/// 32-byte blake3 digest used as the cache key. Stored hex-encoded on disk.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct CacheKey([u8; 32]);

impl CacheKey {
    /// Hex-encode the digest into a 64-character lowercase ASCII string —
    /// the on-disk directory name format.
    pub fn to_hex(&self) -> String {
        let mut out = String::with_capacity(64);
        for byte in self.0 {
            out.push(NIBBLE[(byte >> 4) as usize]);
            out.push(NIBBLE[(byte & 0x0F) as usize]);
        }
        out
    }

    /// Parse a 64-character hex string. Returns `None` on length / charset
    /// mismatch.
    pub fn from_hex(s: &str) -> Option<Self> {
        if s.len() != 64 {
            return None;
        }
        let bytes = s.as_bytes();
        let mut out = [0u8; 32];
        for i in 0..32 {
            let hi = hex_value(bytes[i * 2])?;
            let lo = hex_value(bytes[i * 2 + 1])?;
            out[i] = (hi << 4) | lo;
        }
        Some(Self(out))
    }

    /// Raw 32-byte digest.
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

const NIBBLE: [char; 16] = [
    '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f',
];

#[inline]
fn hex_value(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

impl std::fmt::Display for CacheKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Compute the cache key for a source + compiler + flag set.
///
/// The digest order is `wire_schema ++ vbc_version ++ b"\x00" ++ compiler_identity ++
/// b"\x00" ++ source ++ b"\x00" ++ compiler ++ b"\x00" ++ flag1 ++ b"\x00"
/// ++ flag2 ++ ...` — null bytes between fields prevent length-extension
/// collisions where, e.g., `("a", "bc")` and `("ab", "c")` would otherwise
/// hash identically.
/// Bytecode-wire schema version mixed into every script-cache key. **BUMP THIS**
/// whenever an interpreter dispatch convention changes independently of the
/// VBC format. VBC major and minor are mixed in automatically. Without it, a `~/.verum/script-cache` entry produced
/// by an older binary is silently reused by a newer interpreter that re-parses
/// the same bytes differently — the 2026-07-16 stale-cache incident where a
/// probe cached at one wire schema ran its bytecode against re-shaped handler
/// arms and SIGSEGV'd, masquerading as a code regression (T0197). Keep in
/// lockstep with the stdlib bake schema (see T0219 BAKE-CACHE-COMPILER-IDENTITY).
///
/// As of T0387 this is belt-and-suspenders: `key_for` also mixes in a
/// content-based compiler identity ([`verum_compiler::cache_identity::executable`]), so changed compiler
/// bytes invalidate the cache even without a manual schema bump.
///
/// Schema 8 requires the typed executable projection in both caches.
/// General modules and archives use their own declaration encoding.
pub const WIRE_SCHEMA_VERSION: u32 = 8;

pub fn key_for(source: &[u8], compiler_version: &str, flags: &[&str]) -> io::Result<CacheKey> {
    Ok(key_with_identity(
        source, compiler_version, flags, verum_compiler::cache_identity::executable()?.as_bytes(),
    ))
}

/// The single hashing authority behind [`key_for`]. `compiler_identity` is
/// the build-unique fingerprint of the running compiler binary (see
/// [`verum_compiler::cache_identity::executable`]); it is an explicit parameter so tests can prove a
/// changed compiler identity yields a different key without rebuilding the
/// binary. `key_for` supplies the real process identity — no other caller
/// should invent one.
fn key_with_identity(
    source: &[u8],
    compiler_version: &str,
    flags: &[&str],
    compiler_identity: &[u8],
) -> CacheKey {
    let mut hasher = blake3::Hasher::new();
    // Wire-schema component FIRST: a bump invalidates every cached script,
    // so re-shaped bytecode is never re-run against a mismatched interpreter.
    hasher.update(&WIRE_SCHEMA_VERSION.to_le_bytes());
    hasher.update(&verum_vbc::VERSION_MAJOR.to_le_bytes());
    hasher.update(&verum_vbc::VERSION_MINOR.to_le_bytes());
    let mut field = |bytes: &[u8]| {
        hasher.update(&(bytes.len() as u64).to_le_bytes());
        hasher.update(bytes);
    };
    // The same universal executable can run on different interpreter
    // platforms. This cache is never used to select an AOT target.
    field(std::env::consts::OS.as_bytes());
    field(std::env::consts::ARCH.as_bytes());
    field(compiler_identity);
    field(source);
    field(compiler_version.as_bytes());
    for flag in flags {
        field(flag.as_bytes());
    }
    let hash = hasher.finalize();
    let mut bytes = [0u8; 32];
    bytes.copy_from_slice(hash.as_bytes());
    CacheKey(bytes)
}

#[cfg(test)]
#[path = "../../tests/script_cache/identity.rs"]
mod identity_tests;

/// Schema version for `meta.toml`. Bumped on incompatible layout changes
/// so older cache entries are evicted automatically (see `lookup`).
const META_SCHEMA_VERSION: u32 = 4;
const MAX_CACHE_BLOB: u64 = 1 << 30;
const MAX_CACHE_META: u64 = 8 << 20;

/// The descriptor checks below cannot reject a FIFO until open returns.
/// Set the flags at open time so a replacement cannot race a path check.
fn open_cache_input(path: &Path) -> io::Result<fs::File> {
    let mut options = fs::File::options();
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW | libc::O_NOCTTY);
    }
    options.read(true).open(path)
}

/// The caller has checked the file kind and bounded its length on the same
/// open handle. Read directly into the final allocation. `io::copy` into a
/// `List` otherwise stages every chunk in a separate stack buffer.
///
/// Keep a single extra byte for detecting growth without reallocating the
/// entire payload. A short read at EOF or a longer generation is a miss.
fn read_cache_bytes(reader: impl Read, expected: usize) -> io::Result<Maybe<List<u8>>> {
    let limit = expected.checked_add(1).ok_or(io::ErrorKind::InvalidData)?;
    let mut bytes = List::<u8>::new();
    bytes.try_reserve_exact(limit).map_err(io::Error::other)?;
    let mut buffer = bytes.into();
    let n = reader.take(limit as u64).read_to_end(&mut buffer)?;
    Ok((n == expected).then(|| buffer.into()))
}

fn read_cache_meta(path: &Path) -> io::Result<Text> {
    let file = open_cache_input(path)?;
    let metadata = file.metadata()?;
    let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid script cache descriptor");
    if !metadata.is_file() || metadata.len() > MAX_CACHE_META {
        return Err(invalid());
    }
    let bytes = read_cache_bytes(file, metadata.len() as usize)?.ok_or_else(invalid)?;
    Text::from_utf8(bytes.into()).map_err(|_| invalid())
}

/// Recorded compiler inputs. A directory or a missing preferred candidate
/// can change resolution without changing any previously loaded source.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CacheDep {
    Source { path: String, len: u64, hash: String },
    Lookup { path: Text, state: verum_compiler::session::ScriptPathState },
}

impl CacheDep {
    pub(crate) fn path(&self) -> &str {
        match self {
            Self::Source { path, .. } => path.as_str(),
            Self::Lookup { path, .. } => path.as_str(),
        }
    }

    fn fingerprint(&self, digest: &mut blake3::Hasher) {
        use verum_compiler::session::ScriptPathState;
        let path = self.path().as_bytes();
        digest.update(&(path.len() as u64).to_le_bytes());
        digest.update(path);
        match self {
            Self::Source { len, hash, .. } => {
                digest.update(&[0]);
                digest.update(&len.to_le_bytes());
                digest.update(&(hash.len() as u64).to_le_bytes());
                digest.update(hash.as_bytes());
            }
            Self::Lookup { state, .. } => {
                digest.update(&match state {
                    ScriptPathState::Exists(value) => [1, u8::from(*value)],
                    ScriptPathState::IsDir(value) => [2, u8::from(*value)],
                    ScriptPathState::DirectSource => [3, 0],
                });
            }
        }
    }

    /// Re-read mounted inputs without allocating their entire contents.
    pub(crate) fn matches_disk(&self) -> bool {
        let (path, len, hash) = match self {
            Self::Lookup { path, state } => return state.matches_disk(Path::new(path.as_str())),
            Self::Source { path, len, hash } => (path, *len, hash),
        };
        let Ok(file) = open_cache_input(Path::new(path)) else {
            return false;
        };
        if !file.metadata().is_ok_and(|m| m.is_file() && m.len() == len) {
            return false;
        }
        let mut digest = blake3::Hasher::new();
        matches!(io::copy(&mut file.take(len.saturating_add(1)), &mut digest),
            Ok(n) if n == len && digest.finalize().to_hex().as_str() == hash.as_str())
    }
}

/// The single hashing authority for dependency bytes. Store and lookup
/// both go through it so the two sides cannot drift into disagreeing
/// about what "unchanged" means.
pub fn dep_hash(bytes: &[u8]) -> String {
    blake3::hash(bytes).to_hex().to_string()
}

/// Metadata for one cache entry. Round-trips through TOML.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CacheMeta {
    /// Bumped on incompatible meta layout changes.
    pub schema_version: u32,
    /// Source-file path the entry was compiled from. Diagnostic only —
    /// a moved/renamed source on the same machine produces a different
    /// key (the path isn't part of the digest), so this field is just
    /// a breadcrumb for `verum cache list`.
    pub source_path: String,
    /// Source byte length at compile time. Quick stale-detection
    /// signal independent of the digest.
    pub source_len: u64,
    /// Toolchain version that produced the bytecode. Diagnostic.
    pub compiler_version: String,
    /// Wall-clock seconds since UNIX epoch when the entry was created.
    pub created_at: u64,
    /// Wall-clock seconds since UNIX epoch when the entry was last
    /// looked up. The payload timestamp supplies subsequent LRU updates.
    pub last_accessed_at: u64,
    /// Encoded payload length, checked against the opened file.
    pub vbc_len: u64,
    /// Size before optional LZ4 compression. Equal lengths mean raw bytes.
    #[serde(default)]
    pub decoded_len: u64,
    /// These two hashes detect corruption and torn reads, including an
    /// incomplete dependency list. They do not authenticate a producer.
    #[serde(default)]
    pub payload_digest: [u8; 32],
    #[serde(default)]
    pub descriptor_digest: [u8; 32],
    /// Source files and filesystem lookups beyond the entry — the transitive
    /// mount closure. Empty for a single-file script.
    ///
    /// The cache key digests the ENTRY BYTES ALONE, so a script that
    /// mounts a sibling module was measured serving the OLD bytecode
    /// after that module changed: editing `src/showcase/sizes.vr` and
    /// re-running `src/main.vr` printed the pre-edit text, and only an
    /// edit to `main.vr` itself picked the change up (T1003).
    ///
    /// Folding the closure INTO the key is not possible: the key is
    /// needed at lookup, and the closure is not known until after the
    /// compile the lookup exists to avoid. So the closure is recorded
    /// here on store and VERIFIED on lookup — the same shape as
    /// `source_len`, one level out.
    #[serde(default)]
    pub deps: Vec<CacheDep>,
}

impl CacheMeta {
    /// Excludes mutable LRU data. Field lengths are explicit even for paths
    /// and hashes so distinct descriptor boundaries cannot alias.
    fn digest(&self, key: CacheKey) -> [u8; 32] {
        let mut hash = blake3::Hasher::new();
        hash.update(b"verum-script-descriptor-v4");
        hash.update(&key.0);
        hash.update(&self.schema_version.to_le_bytes());
        for field in [&self.source_path, &self.compiler_version] {
            hash.update(&(field.len() as u64).to_le_bytes());
            hash.update(field.as_bytes());
        }
        hash.update(&self.source_len.to_le_bytes());
        hash.update(&self.vbc_len.to_le_bytes());
        hash.update(&self.decoded_len.to_le_bytes());
        hash.update(&self.payload_digest);
        hash.update(&(self.deps.len() as u64).to_le_bytes());
        for dep in &self.deps {
            dep.fingerprint(&mut hash);
        }
        *hash.finalize().as_bytes()
    }

    fn now_secs() -> u64 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0)
    }
}

/// One cache entry returned by `lookup`.
#[derive(Debug, Clone)]
pub struct CacheEntry {
    pub vbc: Vec<u8>,
    pub meta: CacheMeta,
}

/// Errors surfaced from cache operations. Wraps `io::Error` and `toml`
/// parse / serialise errors with structural context (the offending
/// directory / file name).
#[derive(Debug)]
pub enum CacheError {
    Io {
        op: &'static str,
        path: PathBuf,
        source: io::Error,
    },
    InvalidKey {
        name: String,
    },
    InvalidMeta {
        path: PathBuf,
        reason: String,
    },
}

impl std::fmt::Display for CacheError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io { op, path, source } => {
                write!(
                    f,
                    "script-cache {op} failed on {}: {source}",
                    path.display()
                )
            }
            Self::InvalidKey { name } => {
                write!(
                    f,
                    "script-cache: directory name {name:?} is not a valid 64-char blake3 hex digest"
                )
            }
            Self::InvalidMeta { path, reason } => {
                write!(
                    f,
                    "script-cache: meta.toml at {} is invalid: {reason}",
                    path.display()
                )
            }
        }
    }
}

impl std::error::Error for CacheError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            _ => None,
        }
    }
}

/// Convenience: lift an `io::Error` into a `CacheError::Io` with context.
fn io_err<'a>(op: &'static str, path: &'a Path) -> impl FnOnce(io::Error) -> CacheError + 'a {
    move |source| CacheError::Io {
        op,
        path: path.to_path_buf(),
        source,
    }
}

pub type CacheResult<T> = Result<T, CacheError>;

/// Minimum seconds between best-effort payload timestamp updates.
const ACCESS_REFRESH_INTERVAL_SECS: u64 = 60;

/// Default automatic LRU budget for `ScriptCache` (512 MiB). Overrideable via
/// `VERUM_SCRIPT_CACHE_MAX_BYTES` (`0` disables auto-GC).
const DEFAULT_MAX_CACHE_BYTES: u64 = 512 * 1024 * 1024;

fn auto_gc_max_bytes() -> Option<u64> {
    if let Ok(raw) = std::env::var("VERUM_SCRIPT_CACHE_MAX_BYTES") {
        let parsed = raw.trim().parse::<u64>().ok()?;
        return (parsed > 0).then_some(parsed);
    }
    Some(DEFAULT_MAX_CACHE_BYTES)
}

fn encode_cache_blob(vbc: &[u8]) -> std::borrow::Cow<'_, [u8]> {
    if let Ok(Some((compressed, _))) = verum_vbc::compression::compress(
        vbc,
        &verum_vbc::compression::CompressionOptions::lz4(),
    ) && compressed.len() < vbc.len()
    {
        return std::borrow::Cow::Owned(compressed);
    }
    std::borrow::Cow::Borrowed(vbc)
}

fn decode_cache_blob(raw: List<u8>, decoded_len: u64) -> Option<List<u8>> {
    if raw.len() as u64 == decoded_len {
        return Some(raw);
    }
    // Bind the block prefix to the cache metadata and enforce the cache size limit.
    let declared = u32::from_le_bytes(raw.as_slice().get(..4)?.try_into().ok()?);
    if u64::from(declared) != decoded_len || decoded_len > MAX_CACHE_BLOB {
        return None;
    }
    verum_vbc::compression::decompress(
        &raw,
        verum_vbc::format::CompressionAlgorithm::Lz4,
        declared,
    )
    .ok()
    .map(Into::into)
}

/// Content-addressed cache rooted at a directory.
///
/// Cheap to clone — internally just a `PathBuf`.
#[derive(Debug, Clone)]
pub struct ScriptCache {
    root: PathBuf,
    /// Process-wide store serialiser: cleanup+rename is unavoidably
    /// racy on POSIX directories (`fs::rename` over a populated dir
    /// fails with ENOTEMPTY; the cleanup+rename window is exposed to
    /// every concurrent same-key writer in the same process). The
    /// content-addressed property makes the race benign across
    /// processes (any winning bytes are identical to losing bytes), so
    /// we only need to coordinate in-process. `Arc<Mutex<()>>` keeps
    /// `ScriptCache` cheap to clone — every clone shares the same lock,
    /// which is what test rigs depend on when they spawn N threads
    /// against `cache.clone()`.
    store_lock: std::sync::Arc<std::sync::Mutex<()>>,
}

impl ScriptCache {
    /// Default cache location: `$HOME/.verum/script-cache/`.
    ///
    /// The directory is created if missing.
    pub fn at_default() -> CacheResult<Self> {
        let home = dirs::home_dir().ok_or_else(|| CacheError::Io {
            op: "resolve home directory",
            path: PathBuf::from("~"),
            source: io::Error::new(io::ErrorKind::NotFound, "$HOME unset"),
        })?;
        let root = home.join(".verum").join("script-cache");
        Self::at(root)
    }

    /// Use a custom root directory. Created if missing.
    pub fn at(root: PathBuf) -> CacheResult<Self> {
        fs::create_dir_all(&root).map_err(io_err("mkdir -p", &root))?;
        Ok(Self {
            root,
            store_lock: std::sync::Arc::new(std::sync::Mutex::new(())),
        })
    }

    /// Path to the per-entry directory for `key`.
    fn entry_dir(&self, key: CacheKey) -> PathBuf {
        self.root.join(key.to_hex())
    }

    /// Look up an entry. Returns `Ok(None)` on miss; `Ok(Some(entry))` on
    /// hit (with `last_accessed_at` refreshed); `Err(CacheError)` only on
    /// I/O or schema-incompatibility failure (incompatible-schema entries
    /// are silently evicted and reported as miss).
    pub fn lookup(&self, key: CacheKey) -> CacheResult<Option<CacheEntry>> {
        self.lookup_if(key, |_| true)
    }

    /// Stale dependencies count as misses before payload I/O and LRU updates.
    pub(crate) fn lookup_if(
        &self,
        key: CacheKey,
        admit: impl FnOnce(&CacheMeta) -> bool,
    ) -> CacheResult<Option<CacheEntry>> {
        let dir = self.entry_dir(key);
        let vbc_path = dir.join("cog.vbc");
        let meta_path = dir.join("meta.toml");
        let meta_text = match read_cache_meta(&meta_path) {
            Ok(text) => text,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(io_err("read meta.toml", &meta_path)(e)),
        };
        let mut meta: CacheMeta = match toml::from_str(&meta_text) {
            Ok(m) => m,
            Err(e) => {
                // Corrupt entry — silently evict. The caller will recompile
                // and store a fresh entry; we don't surface this as an error
                // because the cache is meant to be best-effort.
                let _ = fs::remove_dir_all(&dir);
                return Err(CacheError::InvalidMeta {
                    path: meta_path,
                    reason: e.to_string(),
                });
            }
        };
        if meta.schema_version != META_SCHEMA_VERSION {
            // Schema-skew evicts. New schema → recompile.
            let _ = fs::remove_dir_all(&dir);
            return Ok(None);
        }
        if meta.vbc_len > meta.decoded_len
            || meta.decoded_len > MAX_CACHE_BLOB
            || meta.descriptor_digest != meta.digest(key)
            || !admit(&meta)
        {
            return Ok(None);
        }
        // A writer can publish another generation during dependency checks.
        // Bind the exact file read to the admitted descriptor.
        let file = match open_payload(&vbc_path) {
            Ok(file) => file,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(io_err("open cog.vbc", &vbc_path)(e)),
        };
        let payload_metadata = file.metadata().map_err(io_err("stat cog.vbc", &vbc_path))?;
        if !payload_metadata.is_file() || payload_metadata.len() != meta.vbc_len {
            return Ok(None);
        }
        let Some(raw_vbc) = read_cache_bytes(&file, meta.vbc_len as usize)
            .map_err(io_err("read cog.vbc", &vbc_path))?
        else {
            return Ok(None);
        };
        if blake3::hash(&raw_vbc).as_bytes() != &meta.payload_digest {
            return Ok(None);
        }
        let Some(vbc) = decode_cache_blob(raw_vbc, meta.decoded_len) else {
            return Ok(None);
        };
        // A new generation may have replaced the path while we read it.
        // Only touch the descriptor that supplied this validated payload.
        if let Ok(modified) = payload_metadata.modified() {
            let accessed = refresh_access(&file, modified, SystemTime::now());
            meta.last_accessed_at = access_seconds(accessed);
        }
        Ok(Some(CacheEntry { vbc: vbc.into(), meta }))
    }

    /// Publish a complete generation with one directory rename. A concurrent
    /// lookup can miss during replacement. Every hit validates both files.
    pub fn store(
        &self,
        key: CacheKey,
        vbc: &[u8],
        source_path: impl Into<String>,
        source_len: u64,
        compiler_version: impl Into<String>,
        deps: Vec<CacheDep>,
    ) -> CacheResult<()> {
        if vbc.len() as u64 > MAX_CACHE_BLOB {
            return Err(CacheError::InvalidMeta {
                path: self.entry_dir(key),
                reason: "script exceeds the cache payload limit".into(),
            });
        }
        let dir = self.entry_dir(key);
        let encoded = encode_cache_blob(vbc);
        let now = CacheMeta::now_secs();
        let mut meta = CacheMeta {
            schema_version: META_SCHEMA_VERSION,
            source_path: source_path.into(),
            source_len,
            compiler_version: compiler_version.into(),
            created_at: now,
            last_accessed_at: now,
            vbc_len: encoded.len() as u64,
            decoded_len: vbc.len() as u64,
            payload_digest: *blake3::hash(&encoded).as_bytes(),
            descriptor_digest: [0; 32],
            deps,
        };
        meta.descriptor_digest = meta.digest(key);
        let meta_str = toml::to_string(&meta).map_err(|e| CacheError::InvalidMeta {
            path: dir.join("meta.toml"),
            reason: e.to_string(),
        })?;
        if meta_str.len() as u64 > MAX_CACHE_META {
            return Err(CacheError::InvalidMeta {
                path: dir,
                reason: "script cache descriptor exceeds size limit".into(),
            });
        }

        // Keep the staging directory on the cache filesystem. Its guard
        // removes partial writes on failure. Close both files before publish.
        // This cache is rebuildable: after a crash a missing or torn pair
        // fails admission, so script exit need not wait for durable syncs.
        let staging =
            tempfile::tempdir_in(&self.root).map_err(io_err("mkdir tempdir", &self.root))?;
        for (name, bytes) in [
            ("cog.vbc", encoded.as_ref()),
            ("meta.toml", meta_str.as_bytes()),
        ] {
            let path = staging.path().join(name);
            fs::File::create_new(&path)
                .and_then(|mut file| file.write_all(bytes))
                .map_err(io_err("write cache file", &path))?;
        }

        // If a previous entry for this key exists, remove it before the
        // rename — `fs::rename` over a populated directory is not atomic
        // on either Unix (ENOTEMPTY) or Windows. We hold an in-process
        // mutex across cleanup and rename. Other processes may publish
        // different generations for the same key. Readers validate the
        // winning descriptor, dependency closure and payload together.
        let _guard = self.store_lock.lock().unwrap_or_else(|p| p.into_inner());
        let _ = fs::remove_dir_all(&dir);
        match fs::rename(staging.path(), &dir) {
            Ok(()) => {
                // Never clean a staging path another writer can now reuse.
                let _ = staging.keep();
            }
            // A sibling writer may have published between removal and rename.
            Err(_) if dir.is_dir() => {}
            Err(source) => {
                return Err(CacheError::Io {
                    op: "rename tempdir into place",
                    path: dir,
                    source,
                });
            }
        }
        drop(_guard);
        // Best-effort bounded LRU eviction on cold stores only (never on hot lookups).
        if let Some(max_bytes) = auto_gc_max_bytes() {
            let _ = self.gc_to_size(max_bytes);
        }
        Ok(())
    }

    /// Evict a single entry by key.
    pub fn evict(&self, key: CacheKey) -> CacheResult<()> {
        let dir = self.entry_dir(key);
        match fs::remove_dir_all(&dir) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(CacheError::Io {
                op: "remove entry",
                path: dir,
                source: e,
            }),
        }
    }

    /// Walk only published entries. Staging directories can belong to a live
    /// writer, even if their metadata and payload are already complete.
    fn visit_entries(&self, mut visit: impl FnMut(&Path, DiskEntry)) -> CacheResult<()> {
        let read = match fs::read_dir(&self.root) {
            Ok(r) => r,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(io_err("read cache root", &self.root)(e)),
        };
        for child in read.flatten() {
            let name = child.file_name();
            let Some(name) = name.to_str() else { continue };
            let Some(key) = CacheKey::from_hex(name) else {
                continue;
            };
            // Only canonical names round-trip through entry_dir on all hosts.
            if name.bytes().any(|b| b.is_ascii_uppercase())
                || !child.file_type().is_ok_and(|kind| kind.is_dir())
            {
                continue;
            }
            let path = child.path();
            if let Some(entry) = DiskEntry::inspect(&path, key) {
                visit(&path, entry);
            }
        }
        Ok(())
    }

    /// Inspection is read-only. Use the same access clock as eviction and
    /// bound metadata reads even for damaged entries left by other processes.
    pub fn list(&self) -> CacheResult<Vec<(CacheKey, CacheMeta)>> {
        let mut out = Vec::new();
        self.visit_entries(|path, entry| {
            let Some(accessed) = entry.accessed() else {
                return;
            };
            let Ok(text) = read_cache_meta(&path.join("meta.toml")) else {
                return;
            };
            let Ok(mut meta) = toml::from_str::<CacheMeta>(text.as_str()) else {
                return;
            };
            meta.last_accessed_at = access_seconds(accessed);
            out.push((entry.key, meta));
        })?;
        Ok(out)
    }

    /// Encoded payload and metadata lengths, excluding directory overhead.
    pub fn total_size(&self) -> CacheResult<u64> {
        let mut total = 0u64;
        self.visit_entries(|_, entry| total = total.saturating_add(entry.bytes()))?;
        Ok(total)
    }

    /// Build a single snapshot without parsing TOML or trusting stored lengths.
    /// Most stores stay under budget and need no sorting.
    fn eviction_plan(&self, max_bytes: u64) -> CacheResult<EvictionPlan<'_>> {
        let mut entries = List::new();
        let mut total = 0u64;
        self.visit_entries(|_, entry| {
            total = total.saturating_add(entry.bytes());
            entries.push(entry);
        })?;
        // A zero budget also removes empty, damaged pairs. Clear needs no sort.
        if max_bytes != 0 {
            if total <= max_bytes {
                entries.clear();
            } else {
                entries.sort_unstable_by_key(|entry| (entry.accessed(), entry.key));
                let mut count = 0;
                for entry in &entries {
                    if total <= max_bytes {
                        break;
                    }
                    total = total.saturating_sub(entry.bytes());
                    count += 1;
                }
                entries.truncate(count);
            }
        }
        Ok(EvictionPlan {
            cache: self,
            entries,
        })
    }

    pub(crate) fn gc_preview(&self, max_bytes: u64) -> CacheResult<(usize, u64)> {
        let plan = self.eviction_plan(max_bytes)?;
        let bytes = plan
            .entries
            .iter()
            .fold(0u64, |sum, entry| sum.saturating_add(entry.bytes()));
        Ok((plan.len(), bytes))
    }

    /// Best-effort eviction of the oldest entries over budget.
    pub fn gc_to_size(&self, max_bytes: u64) -> CacheResult<usize> {
        self.eviction_plan(max_bytes)?.execute()
    }

    /// Confirm and remove one snapshot, including malformed descriptors.
    pub(crate) fn clear_plan(&self) -> CacheResult<EvictionPlan<'_>> {
        self.eviction_plan(0)
    }

    /// Remove every published entry in the cache.
    pub fn clear(&self) -> CacheResult<usize> {
        self.clear_plan()?.execute()
    }

    /// Cache root path — exposed for `verum cache` subcommand UX.
    pub fn root(&self) -> &Path {
        &self.root
    }
}

pub(crate) struct EvictionPlan<'a> {
    cache: &'a ScriptCache,
    entries: List<DiskEntry>,
}

impl EvictionPlan<'_> {
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    /// Recheck only victims. Another process could have touched or replaced
    /// a payload while the user considered the confirmation prompt.
    pub(crate) fn execute(self) -> CacheResult<usize> {
        let mut evicted = 0;
        let cache = self.cache;
        for entry in self.entries {
            let _guard = cache.store_lock.lock().unwrap_or_else(|p| p.into_inner());
            let path = cache.entry_dir(entry.key);
            if DiskEntry::inspect(&path, entry.key) == Some(entry) {
                cache.evict(entry.key)?;
                evicted += 1;
            }
        }
        Ok(evicted)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct CachePart {
    modified: SystemTime,
    len: u64,
    #[cfg(unix)]
    inode: u64,
    #[cfg(not(unix))]
    created: Option<SystemTime>,
}

impl CachePart {
    fn inspect(path: &Path) -> io::Result<Option<Self>> {
        let meta = match fs::symlink_metadata(path) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            result => result?,
        };
        if !meta.is_file() {
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        }
        Ok(Some(Self {
            modified: meta.modified()?,
            len: meta.len(),
            #[cfg(unix)]
            inode: std::os::unix::fs::MetadataExt::ino(&meta),
            #[cfg(not(unix))]
            created: meta.created().ok(),
        }))
    }
}

/// Track both halves independently. An incomplete published entry counts
/// toward the budget, but a replacement should survive a pending clear.
#[derive(Clone, Copy, PartialEq, Eq)]
struct DiskEntry {
    key: CacheKey,
    payload: Option<CachePart>,
    descriptor: Option<CachePart>,
}

impl DiskEntry {
    fn inspect(dir: &Path, key: CacheKey) -> Option<Self> {
        let payload = CachePart::inspect(&dir.join("cog.vbc")).ok()?;
        let descriptor = CachePart::inspect(&dir.join("meta.toml")).ok()?;
        if payload.is_none() && descriptor.is_none() {
            return None;
        }
        Some(Self { key, payload, descriptor })
    }

    fn bytes(&self) -> u64 {
        self.payload.map_or(0, |part| part.len)
            .saturating_add(self.descriptor.map_or(0, |part| part.len))
    }

    // Orphans sort before any usable pair, including one stamped at the epoch.
    fn accessed(&self) -> Option<SystemTime> {
        self.descriptor?;
        Some(self.payload?.modified)
    }
}

fn access_seconds(time: SystemTime) -> u64 {
    time.duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs()
}

fn refresh_access(file: &fs::File, modified: SystemTime, now: SystemTime) -> SystemTime {
    if now
        .duration_since(modified)
        .is_ok_and(|age| age.as_secs() >= ACCESS_REFRESH_INTERVAL_SECS)
        && file.set_modified(now).is_ok()
    {
        now
    } else {
        modified
    }
}

#[cfg(not(windows))]
fn open_payload(path: &Path) -> io::Result<fs::File> {
    open_cache_input(path)
}

#[cfg(windows)]
fn open_payload(path: &Path) -> io::Result<fs::File> {
    use std::os::windows::fs::OpenOptionsExt;

    // SetFileTime requires attribute access. A read-only cache still serves hits.
    const GENERIC_READ: u32 = 0x8000_0000;
    const FILE_WRITE_ATTRIBUTES: u32 = 0x100;
    fs::File::options()
        .access_mode(GENERIC_READ | FILE_WRITE_ATTRIBUTES)
        .open(path)
        .or_else(|_| fs::File::open(path))
}

#[cfg(test)]
#[path = "../../tests/script_cache/storage.rs"]
mod tests;
