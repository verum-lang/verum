//! Incremental Compilation Support for JIT.
//!
//! Content keys include compiler and target identity. The disk record binds
//! compiled data to the key, dependencies and settings. Only use a trusted
//! cache directory because compiled code may be executed after loading.
//!
//! ```rust
//! use verum_codegen::mlir::jit::{CacheConfig, CacheOptions, IncrementalCache};
//! let cache = IncrementalCache::new(CacheConfig::memory_only()).unwrap();
//! let key = IncrementalCache::hash_with_options(b"source", &CacheOptions::default());
//! assert!(cache.get(&key).is_none());
//! ```

use crate::mlir::error::{MlirError, Result};
use dashmap::DashMap;
use parking_lot::RwLock;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::SystemTime;
use verum_common::Text;

// ============================================================================
// Cache Configuration
// ============================================================================

/// Configuration for incremental compilation cache.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CacheConfig {
    /// Cache directory path.
    pub cache_dir: PathBuf,

    /// Maximum cache size in bytes (0 = unlimited).
    pub max_size_bytes: u64,

    /// Maximum number of cached entries.
    pub max_entries: usize,

    /// Enable persistent cache (write to disk).
    pub persistent: bool,

    /// Cache entry TTL in seconds (0 = no expiry).
    pub ttl_seconds: u64,

    /// Enable verbose logging.
    pub verbose: bool,
}

impl CacheConfig {
    /// Create new cache configuration.
    pub fn new(cache_dir: impl AsRef<Path>) -> Self {
        Self {
            cache_dir: cache_dir.as_ref().to_path_buf(),
            max_size_bytes: 1024 * 1024 * 1024, // 1 GB
            max_entries: 10000,
            persistent: true,
            ttl_seconds: 86400 * 7, // 7 days
            verbose: false,
        }
    }

    /// Builder: set max size in bytes.
    pub fn max_size(mut self, bytes: u64) -> Self {
        self.max_size_bytes = bytes;
        self
    }

    /// Builder: set max entries.
    pub fn max_entries(mut self, entries: usize) -> Self {
        self.max_entries = entries;
        self
    }

    /// Builder: enable/disable persistence.
    pub fn persistent(mut self, enabled: bool) -> Self {
        self.persistent = enabled;
        self
    }

    /// Builder: set TTL.
    pub fn ttl(mut self, seconds: u64) -> Self {
        self.ttl_seconds = seconds;
        self
    }

    /// Builder: set verbose mode.
    pub fn verbose(mut self, verbose: bool) -> Self {
        self.verbose = verbose;
        self
    }

    /// Create in-memory only configuration.
    pub fn memory_only() -> Self {
        Self {
            cache_dir: PathBuf::from("/dev/null"),
            max_size_bytes: 256 * 1024 * 1024, // 256 MB
            max_entries: 1000,
            persistent: false,
            ttl_seconds: 0,
            verbose: false,
        }
    }

    /// Create development configuration.
    pub fn development() -> Self {
        let cache_dir = std::env::temp_dir().join("verum_jit_cache");
        Self::new(cache_dir).verbose(true).ttl(3600) // 1 hour
    }

    /// Create production configuration.
    pub fn production(cache_dir: impl AsRef<Path>) -> Self {
        Self::new(cache_dir)
            .max_size(10 * 1024 * 1024 * 1024) // 10 GB
            .max_entries(100000)
            .ttl(86400 * 30) // 30 days
    }
}

impl Default for CacheConfig {
    fn default() -> Self {
        let cache_dir = std::env::temp_dir().join("verum_jit_cache");
        Self::new(cache_dir)
    }
}

// ============================================================================
// Cache Entry
// ============================================================================

/// Hash type for content identification.
pub type ContentHash = [u8; 32];

/// A cached compilation entry.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CacheEntry {
    /// Content hash.
    pub hash: ContentHash,

    /// Module name.
    pub module_name: Text,

    /// Serialized LLVM IR or object code.
    pub data: Vec<u8>,

    /// Entry creation timestamp.
    pub created_at: u64,

    /// Last access timestamp.
    pub last_accessed: u64,

    /// Size in bytes.
    pub size: u64,

    /// Dependencies (other module hashes this depends on).
    pub dependencies: Vec<ContentHash>,

    /// Compilation options used.
    pub options: CacheOptions,

    /// Entry version for format compatibility.
    pub version: u32,
}

/// Options that affect compilation (must match for cache hit).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CacheOptions {
    /// Optimization level.
    pub optimization_level: usize,

    /// Target triple.
    pub target_triple: Option<Text>,

    /// CPU override, if different from native JIT defaults.
    pub target_cpu: Option<Text>,

    /// Ordered target feature overrides.
    pub target_features: Option<Text>,

    /// Debug info enabled.
    pub debug_info: bool,

    /// CBGR optimization enabled.
    pub cbgr_optimization: bool,

    /// Context monomorphization enabled.
    pub context_mono: bool,
}

impl Default for CacheOptions {
    fn default() -> Self {
        Self {
            optimization_level: 2,
            target_triple: None,
            target_cpu: None,
            target_features: None,
            debug_info: false,
            cbgr_optimization: true,
            context_mono: true,
        }
    }
}

impl CacheEntry {
    /// Current cache format version.
    pub const VERSION: u32 = 2;

    /// Create a new cache entry.
    pub fn new(
        hash: ContentHash,
        module_name: impl Into<Text>,
        data: Vec<u8>,
        dependencies: Vec<ContentHash>,
        options: CacheOptions,
    ) -> Self {
        let now = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap_or_default()
            .as_secs();

        Self {
            hash,
            module_name: module_name.into(),
            created_at: now,
            last_accessed: now,
            size: data.len() as u64,
            data,
            dependencies,
            options,
            version: Self::VERSION,
        }
    }

    /// Check if entry is expired.
    pub fn is_expired(&self, ttl_seconds: u64) -> bool {
        if ttl_seconds == 0 {
            return false;
        }

        let now = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap_or_default()
            .as_secs();

        now.checked_sub(self.last_accessed)
            .is_none_or(|age| age > ttl_seconds)
    }

    /// Update last access time.
    pub fn touch(&mut self) {
        self.last_accessed = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap_or_default()
            .as_secs();
    }
}

// ============================================================================
// Cache Statistics
// ============================================================================

/// Statistics for cache operations.
#[derive(Debug, Default)]
pub struct CacheStats {
    /// Number of cache hits.
    pub hits: AtomicU64,

    /// Number of cache misses.
    pub misses: AtomicU64,

    /// Number of entries added.
    pub entries_added: AtomicU64,

    /// Number of entries evicted.
    pub entries_evicted: AtomicU64,

    /// Number of entries invalidated.
    pub entries_invalidated: AtomicU64,

    /// Total bytes saved by cache hits.
    pub bytes_saved: AtomicU64,

    /// Total bytes stored.
    pub bytes_stored: AtomicU64,

    /// Total compilation time saved (microseconds).
    pub time_saved_us: AtomicU64,
}

impl CacheStats {
    /// Create new statistics.
    pub fn new() -> Self {
        Self::default()
    }

    /// Get hit rate.
    pub fn hit_rate(&self) -> f64 {
        let total = self.hits.load(Ordering::Relaxed) + self.misses.load(Ordering::Relaxed);
        if total == 0 {
            0.0
        } else {
            self.hits.load(Ordering::Relaxed) as f64 / total as f64
        }
    }

    /// Get summary.
    pub fn summary(&self) -> CacheStatsSummary {
        CacheStatsSummary {
            hits: self.hits.load(Ordering::Relaxed),
            misses: self.misses.load(Ordering::Relaxed),
            hit_rate: self.hit_rate(),
            entries_added: self.entries_added.load(Ordering::Relaxed),
            entries_evicted: self.entries_evicted.load(Ordering::Relaxed),
            bytes_stored: self.bytes_stored.load(Ordering::Relaxed),
            time_saved_us: self.time_saved_us.load(Ordering::Relaxed),
        }
    }
}

/// Summary of cache statistics.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CacheStatsSummary {
    pub hits: u64,
    pub misses: u64,
    pub hit_rate: f64,
    pub entries_added: u64,
    pub entries_evicted: u64,
    pub bytes_stored: u64,
    pub time_saved_us: u64,
}

// ============================================================================
// Dependency Tracker
// ============================================================================

/// Tracks dependencies between modules for invalidation.
pub struct DependencyTracker {
    /// Forward dependencies: module → modules it depends on.
    depends_on: DashMap<ContentHash, HashSet<ContentHash>>,

    /// Reverse dependencies: module → modules that depend on it.
    depended_by: DashMap<ContentHash, HashSet<ContentHash>>,
}

impl DependencyTracker {
    /// Create new dependency tracker.
    pub fn new() -> Self {
        Self {
            depends_on: DashMap::new(),
            depended_by: DashMap::new(),
        }
    }

    /// Register dependencies for a module.
    pub fn register(&self, module: ContentHash, dependencies: Vec<ContentHash>) {
        self.detach(&module);
        // Store forward dependencies
        self.depends_on
            .insert(module, dependencies.iter().cloned().collect());

        // Store reverse dependencies
        for dep in dependencies {
            self.depended_by
                .entry(dep)
                .or_insert_with(HashSet::new)
                .insert(module);
        }
    }

    /// Get modules that depend on the given module.
    pub fn get_dependents(&self, module: &ContentHash) -> Vec<ContentHash> {
        self.depended_by
            .get(module)
            .map(|set| set.iter().cloned().collect())
            .unwrap_or_default()
    }

    /// Get modules that the given module depends on.
    pub fn get_dependencies(&self, module: &ContentHash) -> Vec<ContentHash> {
        self.depends_on
            .get(module)
            .map(|set| set.iter().cloned().collect())
            .unwrap_or_default()
    }

    /// Get all modules that would be invalidated if the given module changes.
    /// Uses transitive closure to find all affected modules.
    pub fn get_invalidation_set(&self, module: &ContentHash) -> HashSet<ContentHash> {
        let mut invalidated = HashSet::new();
        let mut queue = vec![*module];

        while let Some(current) = queue.pop() {
            if invalidated.insert(current) {
                // Add all modules that depend on this one
                if let Some(dependents) = self.depended_by.get(&current) {
                    for dep in dependents.iter() {
                        if !invalidated.contains(dep) {
                            queue.push(*dep);
                        }
                    }
                }
            }
        }

        invalidated
    }

    // Replacing or evicting an entry does not remove references to it.
    fn detach(&self, module: &ContentHash) {
        if let Some((_, deps)) = self.depends_on.remove(module) {
            for dep in deps {
                if let Some(mut dependents) = self.depended_by.get_mut(&dep) {
                    dependents.remove(module);
                }
                self.depended_by.remove_if(&dep, |_, deps| deps.is_empty());
            }
        }
    }
    pub fn remove(&self, module: &ContentHash) {
        self.detach(module);
        self.depended_by.remove(module);
    }

    /// Clear all dependencies.
    pub fn clear(&self) {
        self.depends_on.clear();
        self.depended_by.clear();
    }
}

impl Default for DependencyTracker {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Incremental Cache
// ============================================================================

/// Incremental compilation cache.
pub struct IncrementalCache {
    /// Configuration.
    config: CacheConfig,

    /// In-memory cache.
    memory_cache: DashMap<ContentHash, CacheEntry>,

    /// Dependency tracker.
    dependencies: DependencyTracker,

    /// Statistics.
    stats: Arc<CacheStats>,

    /// Current cache size in bytes.
    current_size: AtomicU64,

    /// Cache directory lock.
    cache_lock: RwLock<()>,
}

impl IncrementalCache {
    /// Create a new incremental cache.
    pub fn new(config: CacheConfig) -> Result<Self> {
        if config.max_entries == 0 {
            return Err(MlirError::CacheError {
                message: "JIT cache requires a positive entry limit".into(),
            });
        }
        // Create cache directory if persistent
        if config.persistent {
            fs::create_dir_all(&config.cache_dir).map_err(|e| MlirError::CacheError {
                message: Text::from(format!("Failed to create cache dir: {}", e)),
            })?;
        }

        let cache = Self {
            config,
            memory_cache: DashMap::new(),
            dependencies: DependencyTracker::new(),
            stats: Arc::new(CacheStats::new()),
            current_size: AtomicU64::new(0),
            cache_lock: RwLock::new(()),
        };

        // Load persistent cache if enabled
        if cache.config.persistent {
            cache.load_persistent_cache()?;
        }

        Ok(cache)
    }

    /// Hash source with the default target and optimization options.
    pub fn hash_content(content: &[u8]) -> ContentHash {
        Self::hash_with_options(content, &CacheOptions::default())
    }

    /// Include the actual JIT host, even when targeting the native defaults.
    /// Preserve feature order since a later +/- flag overrides an earlier one.
    pub fn hash_with_options(content: &[u8], options: &CacheOptions) -> ContentHash {
        let mut hasher = Self::hasher(b"source");
        hasher.update(&(content.len() as u64).to_le_bytes());
        hasher.update(content);
        // CacheOptions contains only numbers, booleans and optional text.
        serde_json::to_writer(&mut hasher, options).expect("serializing JIT options to a hash");
        *hasher.finalize().as_bytes()
    }

    fn hasher(domain: &[u8]) -> blake3::Hasher {
        use verum_llvm::targets::TargetMachine;

        static HOST: OnceLock<ContentHash> = OnceLock::new();
        let identity = HOST.get_or_init(|| {
            let mut h = blake3::Hasher::new();
            let triple = TargetMachine::get_default_triple();
            let cpu = TargetMachine::get_host_cpu_name();
            let features = TargetMachine::get_host_cpu_features();
            for bytes in [
                verum_mlir::MLIR_VERSION.as_bytes(),
                triple.as_str().to_bytes(),
                cpu.to_bytes(),
                features.to_bytes(),
            ] {
                h.update(&(bytes.len() as u64).to_le_bytes());
                h.update(bytes);
            }
            *h.finalize().as_bytes()
        });
        let mut h = blake3::Hasher::new();
        h.update(b"verum-jit-cache");
        h.update(&CacheEntry::VERSION.to_le_bytes());
        h.update(identity);
        h.update(domain);
        h
    }

    /// Catch accidental changes to payload, options, dependency metadata
    /// and release identity. The cache directory must still be trusted.
    fn checksum(entry: &CacheEntry) -> Result<ContentHash> {
        let mut hasher = Self::hasher(b"entry");
        serde_json::to_writer(&mut hasher, entry).map_err(|error| MlirError::CacheError {
            message: error.to_string().into(),
        })?;
        Ok(*hasher.finalize().as_bytes())
    }

    fn hit(&self, hash: &ContentHash) -> Option<CacheEntry> {
        let mut entry = self.memory_cache.get_mut(hash)?;
        if entry.is_expired(self.config.ttl_seconds) {
            return None;
        }
        entry.touch();
        self.stats.hits.fetch_add(1, Ordering::Relaxed);
        self.stats
            .bytes_saved
            .fetch_add(entry.size, Ordering::Relaxed);
        Some(entry.clone())
    }

    pub fn get(&self, hash: &ContentHash) -> Option<CacheEntry> {
        {
            let _lock = self.cache_lock.read();
            if let Some(entry) = self.hit(hash) {
                return Some(entry);
            }
        }

        let _lock = self.cache_lock.write();
        if let Some(entry) = self.hit(hash) {
            return Some(entry);
        }
        if self.memory_cache.contains_key(hash) {
            self.invalidate_locked(hash);
        } else if let Some(entry) = self.load_from_disk(hash) {
            self.insert_locked(entry);
            return self.hit(hash);
        }
        self.stats.misses.fetch_add(1, Ordering::Relaxed);
        None
    }

    pub fn put(&self, mut entry: CacheEntry) -> Result<()> {
        let size = entry.data.len() as u64;
        entry.size = size;
        if !self.accept(&entry) {
            return Err(MlirError::CacheError {
                message: "incompatible, expired or oversized JIT cache entry".into(),
            });
        }
        let _lock = self.cache_lock.write();
        if self.config.persistent {
            self.save_to_disk(&entry)?;
        }
        self.insert_locked(entry);
        self.stats.entries_added.fetch_add(1, Ordering::Relaxed);
        self.stats.bytes_stored.fetch_add(size, Ordering::Relaxed);
        Ok(())
    }

    fn accept(&self, entry: &CacheEntry) -> bool {
        entry.version == CacheEntry::VERSION
            && entry.options.optimization_level <= 3
            && entry.size == entry.data.len() as u64
            && (self.config.max_size_bytes == 0 || entry.size <= self.config.max_size_bytes)
            && !entry.is_expired(self.config.ttl_seconds)
    }

    /// Call under the writer lock or during exclusive cache initialization.
    fn insert_locked(&self, entry: CacheEntry) {
        let hash = entry.hash;
        if let Some((_, previous)) = self.memory_cache.remove(&hash) {
            self.current_size
                .fetch_sub(previous.size, Ordering::Relaxed);
        }
        while self.len() >= self.config.max_entries
            || (self.config.max_size_bytes > 0
                && self.size() > self.config.max_size_bytes - entry.size)
        {
            // The entry alone fits by construction, so each iteration removes
            // exactly one old entry. A zero count limit was rejected in new().
            let Some(oldest) = self
                .memory_cache
                .iter()
                .min_by_key(|e| e.last_accessed)
                .map(|e| *e.key())
            else {
                break;
            };
            self.remove_locked(&oldest);
            self.stats.entries_evicted.fetch_add(1, Ordering::Relaxed);
        }
        self.dependencies.register(hash, entry.dependencies.clone());
        self.current_size.fetch_add(entry.size, Ordering::Relaxed);
        self.memory_cache.insert(hash, entry);
    }

    pub fn contains(&self, hash: &ContentHash) -> bool {
        let _lock = self.cache_lock.read();
        if let Some(entry) = self.memory_cache.get(hash) {
            !entry.is_expired(self.config.ttl_seconds)
        } else {
            self.load_from_disk(hash).is_some()
        }
    }

    fn remove_locked(&self, hash: &ContentHash) {
        if let Some((_, entry)) = self.memory_cache.remove(hash) {
            self.current_size.fetch_sub(entry.size, Ordering::Relaxed);
        }
        self.dependencies.detach(hash);
        if self.config.persistent {
            let path = self.cache_path(hash);
            if let Err(error) = fs::remove_file(&path) {
                if error.kind() != std::io::ErrorKind::NotFound {
                    tracing::warn!("cannot invalidate {}: {error}", path.display());
                }
            }
        }
    }

    fn invalidate_locked(&self, hash: &ContentHash) {
        for h in self.dependencies.get_invalidation_set(hash) {
            if self.memory_cache.contains_key(&h) {
                self.stats
                    .entries_invalidated
                    .fetch_add(1, Ordering::Relaxed);
            }
            self.remove_locked(&h);
        }
    }

    pub fn invalidate(&self, hash: &ContentHash) {
        let _lock = self.cache_lock.write();
        self.invalidate_locked(hash);
    }

    pub fn invalidate_dependents(&self, hash: &ContentHash) {
        let _lock = self.cache_lock.write();
        for dep in self.dependencies.get_dependents(hash) {
            self.invalidate_locked(&dep);
        }
    }

    /// Remove only files owned by this cache format. A user-selected
    /// directory may also contain unrelated files and nested projects.
    pub fn clear(&self) -> Result<()> {
        let _lock = self.cache_lock.write();
        if self.config.persistent {
            for entry in fs::read_dir(&self.config.cache_dir)? {
                let entry = entry?;
                if entry.file_type()?.is_file() && Self::entry_hash(&entry.path()).is_some() {
                    fs::remove_file(entry.path())?;
                }
            }
        }
        self.memory_cache.clear();
        self.dependencies.clear();
        self.current_size.store(0, Ordering::Relaxed);
        Ok(())
    }
    /// Get cache statistics.
    pub fn stats(&self) -> &CacheStats {
        &self.stats
    }

    /// Get cache configuration.
    pub fn config(&self) -> &CacheConfig {
        &self.config
    }

    /// Get current cache size in bytes.
    pub fn size(&self) -> u64 {
        self.current_size.load(Ordering::Relaxed)
    }

    /// Get number of entries.
    pub fn len(&self) -> usize {
        self.memory_cache.len()
    }

    /// Check if cache is empty.
    pub fn is_empty(&self) -> bool {
        self.memory_cache.is_empty()
    }

    fn cache_path(&self, hash: &ContentHash) -> PathBuf {
        self.config
            .cache_dir
            .join(format!("verum-mlir-{}.cache", hex::encode(hash)))
    }

    fn entry_hash(path: &Path) -> Option<ContentHash> {
        let name = path.file_name()?.to_str()?;
        let hex = name.strip_prefix("verum-mlir-")?.strip_suffix(".cache")?;
        if hex.len() != 64 || hex.bytes().any(|c| c.is_ascii_uppercase()) {
            return None;
        }
        let mut hash = [0; 32];
        hex::decode_to_slice(hex, &mut hash).ok()?;
        Some(hash)
    }

    fn load_from_disk(&self, hash: &ContentHash) -> Option<CacheEntry> {
        if !self.config.persistent {
            return None;
        }
        let path = self.cache_path(hash);
        let meta = path.symlink_metadata().ok()?;
        // JSON stores each byte using up to four characters, plus metadata.
        let bound = self
            .config
            .max_size_bytes
            .saturating_mul(4)
            .saturating_add(1 << 20);
        if !meta.is_file() || (self.config.max_size_bytes != 0 && meta.len() > bound) {
            return None;
        }
        let input = BufReader::new(File::open(path).ok()?);
        let (expected, entry): (ContentHash, CacheEntry) = serde_json::from_reader(input).ok()?;
        if entry.hash != *hash || !self.accept(&entry) || Self::checksum(&entry).ok()? != expected {
            return None;
        }
        Some(entry)
    }

    fn save_to_disk(&self, entry: &CacheEntry) -> Result<()> {
        let mut staged = tempfile::NamedTempFile::new_in(&self.config.cache_dir)?;
        {
            let mut writer = BufWriter::new(staged.as_file_mut());
            serde_json::to_writer(&mut writer, &(Self::checksum(entry)?, entry)).map_err(
                |error| MlirError::CacheError {
                    message: error.to_string().into(),
                },
            )?;
            writer.flush()?;
        }
        staged
            .persist(self.cache_path(&entry.hash))
            .map_err(|e| e.error)?;
        Ok(())
    }

    fn load_persistent_cache(&self) -> Result<()> {
        for file in fs::read_dir(&self.config.cache_dir)? {
            let Some(hash) = Self::entry_hash(&file?.path()) else {
                continue;
            };
            if let Some(entry) = self.load_from_disk(&hash) {
                self.insert_locked(entry);
            }
        }
        Ok(())
    }
}

// ============================================================================
// Content Hasher
// ============================================================================

/// Helper for computing content hashes for various AST elements.
pub struct ContentHasher {
    hasher: blake3::Hasher,
}

impl ContentHasher {
    /// Create a new content hasher.
    pub fn new() -> Self {
        Self {
            hasher: blake3::Hasher::new(),
        }
    }

    /// Add bytes to hash.
    pub fn update(&mut self, data: &[u8]) -> &mut Self {
        self.hasher.update(data);
        self
    }

    /// Add a string to hash.
    pub fn update_str(&mut self, s: &str) -> &mut Self {
        self.hasher.update(s.as_bytes());
        self
    }

    /// Add a number to hash.
    pub fn update_u64(&mut self, n: u64) -> &mut Self {
        self.hasher.update(&n.to_le_bytes());
        self
    }

    /// Finalize and get the hash.
    pub fn finalize(self) -> ContentHash {
        *self.hasher.finalize().as_bytes()
    }
}

impl Default for ContentHasher {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cache_config_default() {
        let config = CacheConfig::default();
        assert!(config.persistent);
        assert!(config.max_size_bytes > 0);
        assert!(config.max_entries > 0);
    }

    #[test]
    fn test_cache_config_memory_only() {
        let config = CacheConfig::memory_only();
        assert!(!config.persistent);
        assert_eq!(config.ttl_seconds, 0);
    }

    #[test]
    fn test_content_hasher() {
        let mut hasher1 = ContentHasher::new();
        hasher1.update(b"hello");
        hasher1.update_str(" world");
        let hash1 = hasher1.finalize();

        let mut hasher2 = ContentHasher::new();
        hasher2.update(b"hello world");
        let hash2 = hasher2.finalize();

        // Different order should give different hash
        let mut hasher3 = ContentHasher::new();
        hasher3.update(b"world hello");
        let hash3 = hasher3.finalize();

        // hash1 and hash2 are different because the input is different
        // "hello" + " world" vs "hello world" (same content, should be equal)
        assert_ne!(hash1, hash3);
        assert_ne!(hash2, hash3);
    }

    #[test]
    fn test_cache_entry_expiry() {
        let entry = CacheEntry::new([0u8; 32], "test", vec![], vec![], CacheOptions::default());

        // Should not be expired with 0 TTL
        assert!(!entry.is_expired(0));

        // Should not be expired with large TTL
        assert!(!entry.is_expired(86400));
    }

    #[test]
    fn test_dependency_tracker() {
        let tracker = DependencyTracker::new();

        let module_a = [1u8; 32];
        let module_b = [2u8; 32];
        let module_c = [3u8; 32];

        // A depends on B
        tracker.register(module_a, vec![module_b]);
        // B depends on C
        tracker.register(module_b, vec![module_c]);

        // Get dependents of C (should include B and A through transitivity)
        let invalidated = tracker.get_invalidation_set(&module_c);
        assert!(invalidated.contains(&module_c));
        assert!(invalidated.contains(&module_b));
        assert!(invalidated.contains(&module_a));
    }

    #[test]
    fn test_incremental_cache_memory() -> Result<()> {
        let config = CacheConfig::memory_only();
        let cache = IncrementalCache::new(config)?;

        let hash = IncrementalCache::hash_content(b"test content");
        let entry = CacheEntry::new(
            hash,
            "test_module",
            b"compiled data".to_vec(),
            vec![],
            CacheOptions::default(),
        );

        // Initially empty
        assert!(cache.get(&hash).is_none());

        // Put and get
        cache.put(entry)?;
        let retrieved = cache.get(&hash);
        assert!(retrieved.is_some());

        // Invalidate
        cache.invalidate(&hash);
        assert!(cache.get(&hash).is_none());

        Ok(())
    }

    #[test]
    fn test_cache_stats() {
        let stats = CacheStats::new();

        stats.hits.fetch_add(3, Ordering::Relaxed);
        stats.misses.fetch_add(1, Ordering::Relaxed);

        assert_eq!(stats.hit_rate(), 0.75);

        let summary = stats.summary();
        assert_eq!(summary.hits, 3);
        assert_eq!(summary.misses, 1);
    }
}
