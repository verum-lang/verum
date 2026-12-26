use super::*;
use std::sync::atomic::{AtomicU64, Ordering};

static SUFFIX: AtomicU64 = AtomicU64::new(0);

#[test]
fn descriptor_binds_both_successful_and_negative_resolution_probes() {
    use verum_compiler::session::ScriptPathState;

    let root = tempfile::tempdir().unwrap();
    let cache = ScriptCache::at(root.path().join("cache")).unwrap();
    let key = key_for(b"entry", "0.1", &[]).unwrap();
    let parent = root.path().canonicalize().unwrap();
    let source = parent.join("helper.vr");
    fs::write(&source, "abc").unwrap();
    let lookup = |path: &Path, state| CacheDep::Lookup {
        path: path.to_str().unwrap().into(),
        state,
    };
    let preferred = parent.join("alternative.vr");
    let deps = vec![
        lookup(&preferred, ScriptPathState::Exists(false)),
        lookup(&source, ScriptPathState::DirectSource),
        lookup(&parent, ScriptPathState::IsDir(true)),
        CacheDep::Source {
            path: source.to_str().unwrap().to_owned(),
            len: 3,
            hash: dep_hash(b"abc"),
        },
    ];
    cache.store(key, b"vbc", "a", 5, "0.1", deps.clone()).unwrap();
    let hit = || cache.lookup_if(key, |m| m.deps.iter().all(CacheDep::matches_disk)).unwrap();
    let mut meta = hit().expect("validated lookup").meta;
    assert_eq!(meta.deps, deps);
    fs::create_dir(&preferred).unwrap();
    assert!(hit().is_none());
    meta.deps[0] = lookup(&preferred, ScriptPathState::Exists(true));
    assert!(meta.deps.iter().all(CacheDep::matches_disk));
    assert_ne!(meta.digest(key), meta.descriptor_digest);
    fs::write(cache.entry_dir(key).join("meta.toml"), toml::to_string(&meta).unwrap()).unwrap();
    assert!(hit().is_none());
}

fn temp_root(label: &str) -> PathBuf {
    let n = SUFFIX.fetch_add(1, Ordering::SeqCst);
    std::env::temp_dir().join(format!(
        "verum_script_cache_{}_{}_{}_{}",
        label,
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos(),
        n,
    ))
}

// CacheKey hex round-trip ----------------------------------------------------------------

#[test]
fn cache_key_hex_round_trip() {
    let k = key_for(b"hello", "0.6.0", &["tier=0"]).unwrap();
    let s = k.to_hex();
    assert_eq!(s.len(), 64, "hex length");
    let k2 = CacheKey::from_hex(&s).expect("round-trip");
    assert_eq!(k, k2);
}

#[test]
fn cache_key_from_hex_rejects_garbage() {
    assert!(CacheKey::from_hex("").is_none());
    assert!(CacheKey::from_hex("abc").is_none()); // wrong length
    assert!(CacheKey::from_hex(&"z".repeat(64)).is_none()); // bad chars
}

#[test]
fn key_for_is_deterministic() {
    let a = key_for(b"src", "0.6", &["a", "b"]).unwrap();
    let b = key_for(b"src", "0.6", &["a", "b"]).unwrap();
    assert_eq!(a, b);
}

#[test]
fn key_for_distinguishes_compiler() {
    let a = key_for(b"src", "0.6.0", &["tier=0"]).unwrap();
    let b = key_for(b"src", "0.7.0", &["tier=0"]).unwrap();
    assert_ne!(a, b);
}

#[test]
fn key_for_distinguishes_flags() {
    let a = key_for(b"src", "0.6", &["tier=0"]).unwrap();
    let b = key_for(b"src", "0.6", &["tier=1"]).unwrap();
    assert_ne!(a, b);
}

#[test]
fn key_for_distinguishes_source() {
    let a = key_for(b"a", "0.6", &[]).unwrap();
    let b = key_for(b"b", "0.6", &[]).unwrap();
    assert_ne!(a, b);
}

#[test]
fn key_for_no_length_extension_collision() {
    // ("ab", []) vs ("a", ["b"]) — without separators these would
    // hash to the same digest. With null separators they don't.
    let a = key_for(b"ab", "0.6", &[]).unwrap();
    let b = key_for(b"a", "0.6", &["b"]).unwrap();
    assert_ne!(a, b);
}

// Build-unique compiler identity (T0387) ------------------------------------------------

#[test]
fn key_distinguishes_compiler_identity() {
    // The T0387 root: two builds that differ ONLY in codegen — same
    // source, same compiler_version, same flags, same WIRE_SCHEMA_VERSION
    // — carry different build-unique identities and so MUST NOT collide
    // on the cache key. Before the fix the key was identical and the
    // stale bytecode from build A was silently replayed under build B.
    let a = key_with_identity(b"src", "0.6.0", &["tier=0"], b"build-A-content");
    let b = key_with_identity(b"src", "0.6.0", &["tier=0"], b"build-B-content");
    assert_ne!(a, b, "different compiler identity must change the key");
    // Same identity + same inputs is still deterministic.
    let a2 = key_with_identity(b"src", "0.6.0", &["tier=0"], b"build-A-content");
    assert_eq!(a, a2, "same identity + inputs must be stable");
}

#[test]
fn compiler_identity_is_nonempty_and_process_stable() {
    // The process identity must be discoverable (current_exe present
    // under the test harness) and constant across calls within a run —
    // otherwise the cache would never hit.
    let a = verum_compiler::cache_identity::executable().unwrap();
    let b = verum_compiler::cache_identity::executable().unwrap();
    assert!(
        !a.as_bytes().is_empty(),
        "compiler identity must never be empty"
    );
    assert_eq!(a, b, "compiler identity is process-constant");
}

#[test]
fn key_for_folds_in_process_compiler_identity() {
    // key_for must fold in compiler_identity(): it equals the explicit
    // form fed the real process identity, and differs from one built
    // with a deliberately different identity.
    let via_public = key_for(b"src", "0.6.0", &["tier=0"]).unwrap();
    let via_same = key_with_identity(
        b"src",
        "0.6.0",
        &["tier=0"],
        verum_compiler::cache_identity::executable()
            .unwrap()
            .as_bytes(),
    );
    assert_eq!(
        via_public, via_same,
        "key_for must fold in compiler_identity()"
    );
    let via_other = key_with_identity(b"src", "0.6.0", &["tier=0"], b"a-different-binary");
    assert_ne!(
        via_public, via_other,
        "a different binary identity must change key_for's output"
    );
}

// ScriptCache CRUD -----------------------------------------------------------------------

#[test]
fn store_then_lookup_round_trip() {
    let root = temp_root("rt");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"fn main() {}", "0.6", &["tier=0"]).unwrap();
    let bytecode = b"VBC\x00\x01\x02fake".as_ref();
    cache
        .store(key, bytecode, "/tmp/x.vr", 100, "0.6.0", vec![])
        .unwrap();
    let entry = cache.lookup(key).unwrap().expect("hit");
    assert_eq!(entry.vbc, bytecode);
    assert_eq!(entry.meta.source_path, "/tmp/x.vr");
    assert_eq!(entry.meta.source_len, 100);
    assert_eq!(entry.meta.compiler_version, "0.6.0");
    assert_eq!(entry.meta.vbc_len as usize, bytecode.len());
    assert_eq!(entry.meta.schema_version, META_SCHEMA_VERSION);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn lookup_miss_returns_none() {
    let root = temp_root("miss");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"never-stored", "0.6", &[]).unwrap();
    assert!(cache.lookup(key).unwrap().is_none());
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn store_overwrite_is_safe() {
    let root = temp_root("overwrite");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"src", "0.6", &[]).unwrap();
    cache.store(key, b"first", "p", 1, "0.6.0", vec![]).unwrap();
    cache
        .store(key, b"second", "p", 1, "0.6.0", vec![])
        .unwrap();
    let e = cache.lookup(key).unwrap().expect("hit");
    assert_eq!(e.vbc, b"second");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn failed_publication_cleans_staging_and_allows_retry() {
    let root = tempfile::tempdir().unwrap();
    let cache = ScriptCache::at(root.path().to_owned()).unwrap();
    let key = key_for(b"src", "0.6", &[]).unwrap();
    let destination = cache.entry_dir(key);
    // A file blocks the final directory rename even under elevated privileges.
    // Force the error after both staged files have been written.
    fs::write(&destination, b"occupied").unwrap();
    let store = || cache.store(key, b"payload", "p", 3, "0.6", vec![]);
    assert!(matches!(
        store(),
        Err(CacheError::Io {
            op: "rename tempdir into place",
            ..
        })
    ));
    assert_eq!(fs::read(&destination).unwrap(), b"occupied");
    assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);

    fs::remove_file(&destination).unwrap();
    store().unwrap();
    assert_eq!(cache.lookup(key).unwrap().unwrap().vbc, b"payload");
    assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);
}

#[test]
fn evict_removes_entry() {
    let root = temp_root("evict");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"x", "0.6", &[]).unwrap();
    cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    assert!(cache.lookup(key).unwrap().is_some());
    cache.evict(key).unwrap();
    assert!(cache.lookup(key).unwrap().is_none());
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn evict_missing_is_idempotent() {
    let root = temp_root("evict-miss");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"never", "0.6", &[]).unwrap();
    cache.evict(key).unwrap();
    cache.evict(key).unwrap();
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn inspection_and_gc_preserve_concurrent_staging_directories() {
    let root = temp_root("list");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"x", "0.6", &[]).unwrap();
    let staging = root.join(format!(
        "{}.tmp.{}.123.456",
        key.to_hex(),
        std::process::id()
    ));
    fs::create_dir_all(&staging).unwrap();
    fs::write(staging.join("cog.vbc"), b"pending").unwrap();
    fs::write(staging.join("meta.toml"), b"pending").unwrap();
    fs::create_dir_all(root.join("not-a-key")).unwrap();

    // Publishing another entry also invokes automatic GC.
    cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    let listed = cache.list().unwrap();
    assert_eq!(listed.len(), 1);
    assert_eq!(listed[0].0, key);
    assert_eq!(cache.gc_to_size(0).unwrap(), 1);
    assert_eq!(cache.total_size().unwrap(), 0);
    assert_eq!(fs::read(staging.join("cog.vbc")).unwrap(), b"pending");
    assert_eq!(fs::read(staging.join("meta.toml")).unwrap(), b"pending");
    assert!(root.join("not-a-key").exists());
    let _ = fs::remove_dir_all(&root);
}

#[cfg(unix)]
#[test]
fn lookup_rejects_unpaired_fifos_without_waiting_for_a_writer() {
    use std::os::unix::fs::OpenOptionsExt;
    use std::sync::mpsc;
    use std::time::Duration;

    let root = tempfile::tempdir().unwrap();
    let cache = ScriptCache::at(root.path().to_owned()).unwrap();
    let key = key_for(b"source", "0.6", &[]).unwrap();
    let input = root.path().join("helper.vr");
    fs::write(&input, b"helper").unwrap();
    let dep = CacheDep::Source {
        path: input.to_str().unwrap().to_owned(),
        len: 6,
        hash: dep_hash(b"helper"),
    };
    cache.store(key, b"v", "p", 6, "0.6", vec![dep]).unwrap();
    let lookup = move |cache: &ScriptCache| {
        cache.lookup_if(key, |meta| meta.deps.iter().all(CacheDep::matches_disk))
    };
    let dir = cache.entry_dir(key);
    let backup = root.path().join("backup");
    for path in [input, dir.join("meta.toml"), dir.join("cog.vbc")] {
        assert_eq!(lookup(&cache).unwrap().unwrap().vbc, b"v");
        fs::rename(&path, &backup).unwrap();
        assert!(
            std::process::Command::new("mkfifo")
                .arg(&path)
                .status()
                .unwrap()
                .success()
        );

        let (tx, rx) = mpsc::channel();
        let reader = cache.clone();
        let _reader = std::thread::spawn(move || {
            let _ = tx.send(matches!(lookup(&reader), Ok(Some(_))));
        });
        // Bound the test even if a future change reintroduces blocking open.
        // Release a blocked reader on failure without waiting for it.
        let Ok(hit) = rx.recv_timeout(Duration::from_secs(10)) else {
            let _ = fs::File::options()
                .write(true)
                .custom_flags(libc::O_NONBLOCK)
                .open(&path);
            panic!("lookup did not complete for {}", path.display());
        };
        assert!(!hit, "accepted FIFO at {}", path.display());
        fs::remove_file(&path).unwrap();
        fs::rename(&backup, &path).unwrap();
    }
}

#[test]
fn lookup_evicts_corrupt_meta_and_surfaces_error() {
    let root = temp_root("corrupt");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"x", "0.6", &[]).unwrap();
    cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    // Trash the meta.toml.
    let meta_path = cache.entry_dir(key).join("meta.toml");
    fs::write(&meta_path, "this is = not [valid] [[[[ TOML").unwrap();
    let res = cache.lookup(key);
    assert!(matches!(res, Err(CacheError::InvalidMeta { .. })));
    // Entry was evicted — subsequent lookup is a clean miss.
    assert!(cache.lookup(key).unwrap().is_none());
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn schema_version_skew_evicts_silently() {
    let root = temp_root("schema");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"x", "0.6", &[]).unwrap();
    cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    // Manually rewrite meta with a bumped schema version.
    let meta_path = cache.entry_dir(key).join("meta.toml");
    let text = fs::read_to_string(&meta_path).unwrap();
    let bumped = text.replace(
        &format!("schema_version = {META_SCHEMA_VERSION}"),
        &format!("schema_version = {}", META_SCHEMA_VERSION + 99),
    );
    fs::write(&meta_path, bumped).unwrap();
    // Lookup quietly evicts and returns miss.
    assert!(cache.lookup(key).unwrap().is_none());
    let _ = fs::remove_dir_all(&root);
}

fn set_access(cache: &ScriptCache, key: CacheKey, seconds: u64) {
    let path = cache.entry_dir(key).join("cog.vbc");
    fs::File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(UNIX_EPOCH + std::time::Duration::from_secs(seconds))
        .unwrap();
}

fn stored_bytes(cache: &ScriptCache, key: CacheKey) -> u64 {
    let dir = cache.entry_dir(key);
    ["cog.vbc", "meta.toml"]
        .iter()
        .map(|name| fs::read(dir.join(name)).unwrap().len() as u64)
        .sum()
}

#[test]
fn gc_evicts_oldest_first_under_budget() {
    let root = temp_root("gc");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let k1 = key_for(b"1", "0.6", &[]).unwrap();
    let k2 = key_for(b"2", "0.6", &[]).unwrap();
    let k3 = key_for(b"3", "0.6", &[]).unwrap();
    for (i, key) in [k3, k2, k1].into_iter().enumerate() {
        cache
            .store(key, &[0xAA; 1024], "p".repeat(1000 + i), 1, "0.6.0", vec![])
            .unwrap();
        set_access(&cache, key, 1_600_000_000 - 100 * i as u64);
    }
    let first = stored_bytes(&cache, k1);
    let total = first + stored_bytes(&cache, k2) + stored_bytes(&cache, k3);
    assert_eq!(cache.total_size().unwrap(), total);
    assert_eq!(cache.gc_preview(total).unwrap(), (0, 0));
    assert_eq!(cache.gc_preview(total - 1).unwrap(), (1, first));
    assert_eq!(cache.total_size().unwrap(), total, "preview is read-only");
    assert_eq!(cache.gc_to_size(total - 1).unwrap(), 1);
    assert_eq!(cache.total_size().unwrap(), total - first);
    assert!(cache.lookup(k1).unwrap().is_none());
    assert_eq!(cache.list().unwrap().len(), 2);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn gc_counts_both_kinds_of_orphan_and_rechecks_a_repaired_entry() {
    let root = tempfile::tempdir().unwrap();
    let cache = ScriptCache::at(root.path().to_owned()).unwrap();
    let a = key_for(b"a", "0.6", &[]).unwrap();
    let b = key_for(b"b", "0.6", &[]).unwrap();
    for key in [a, b] {
        cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    }
    fs::remove_file(cache.entry_dir(a).join("meta.toml")).unwrap();
    fs::remove_file(cache.entry_dir(b).join("cog.vbc")).unwrap();
    let part = |key, name: &str| fs::metadata(cache.entry_dir(key).join(name)).unwrap().len();
    let bytes = part(a, "cog.vbc") + part(b, "meta.toml");
    assert!(cache.list().unwrap().is_empty());
    assert_eq!(cache.total_size().unwrap(), bytes);
    assert_eq!(cache.gc_preview(0).unwrap(), (2, bytes));
    let plan = cache.clear_plan().unwrap();
    cache.store(b, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    assert_eq!(plan.execute().unwrap(), 1);
    assert!(!cache.entry_dir(a).exists());
    assert!(cache.lookup(b).unwrap().is_some());
}

#[cfg(unix)]
#[test]
fn a_replacement_payload_with_the_same_size_and_timestamp_survives_clear() {
    let root = tempfile::tempdir().unwrap();
    let cache = ScriptCache::at(root.path().to_owned()).unwrap();
    let key = key_for(b"same", "0.6", &[]).unwrap();
    cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    let payload = cache.entry_dir(key).join("cog.vbc");
    let stamp = fs::metadata(&payload).unwrap().modified().unwrap();
    let plan = cache.clear_plan().unwrap();
    let replacement = root.path().join("replacement");
    fs::copy(&payload, &replacement).unwrap();
    fs::File::open(&replacement)
        .unwrap()
        .set_modified(stamp)
        .unwrap();
    fs::rename(replacement, &payload).unwrap();
    assert_eq!(plan.execute().unwrap(), 0);
    assert!(cache.lookup(key).unwrap().is_some());
}

#[test]
fn damaged_metadata_is_accounted_for_without_side_effects() {
    let root = temp_root("gc-meta");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"x", "0.6", &[]).unwrap();
    cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    fs::write(cache.entry_dir(key).join("meta.toml"), b"invalid [").unwrap();
    let bytes = stored_bytes(&cache, key);
    assert!(cache.list().unwrap().is_empty());
    assert_eq!(cache.total_size().unwrap(), bytes);
    assert_eq!(cache.gc_preview(0).unwrap(), (1, bytes));
    assert_eq!(cache.gc_to_size(0).unwrap(), 1);
    assert_eq!(cache.total_size().unwrap(), 0);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn clear_only_removes_unchanged_entries_from_the_confirmed_snapshot() {
    let root = temp_root("clear-confirm");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let damaged = key_for(b"damaged", "0.6", &[]).unwrap();
    let touched = key_for(b"touched", "0.6", &[]).unwrap();
    let added = key_for(b"added", "0.6", &[]).unwrap();
    for key in [damaged, touched] {
        cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    }
    let dir = cache.entry_dir(damaged);
    fs::write(dir.join("meta.toml"), b"invalid [").unwrap();
    set_access(&cache, touched, 1_600_000_000);
    let plan = cache.clear_plan().unwrap();
    assert_eq!(plan.len(), 2);
    cache.store(added, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    assert!(cache.lookup(touched).unwrap().is_some());
    assert_eq!(plan.execute().unwrap(), 1);
    assert!(!dir.exists());
    assert!(cache.lookup(touched).unwrap().is_some());
    assert!(cache.lookup(added).unwrap().is_some());
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn clear_removes_all_entries() {
    let root = temp_root("clear");
    let cache = ScriptCache::at(root.clone()).unwrap();
    for i in 0u8..5 {
        let key = key_for(&[i], "0.6", &[]).unwrap();
        cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    }
    assert_eq!(cache.list().unwrap().len(), 5);
    let removed = cache.clear().unwrap();
    assert_eq!(removed, 5);
    assert_eq!(cache.list().unwrap().len(), 0);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn lookup_refreshes_last_accessed_at() {
    let root = temp_root("touch");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"x", "0.6", &[]).unwrap();
    cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    let meta_path = cache.entry_dir(key).join("meta.toml");
    let original = fs::read(&meta_path).unwrap();
    let backdated = 1_600_000_000;
    set_access(&cache, key, backdated);
    assert!(cache.lookup_if(key, |_| false).unwrap().is_none());
    assert_eq!(cache.list().unwrap()[0].1.last_accessed_at, backdated);
    let hit = cache.lookup(key).unwrap().expect("valid entry");
    assert!(hit.meta.last_accessed_at > backdated);
    assert_eq!(
        cache.list().unwrap()[0].1.last_accessed_at,
        hit.meta.last_accessed_at
    );
    assert_eq!(fs::read(meta_path).unwrap(), original);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn access_refresh_throttles_writes_on_the_open_descriptor() {
    use std::time::Duration;
    let root = temp_root("touch-throttle");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"x", "0.6", &[]).unwrap();
    cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    set_access(&cache, key, 1_600_000_000);
    let path = cache.entry_dir(key).join("cog.vbc");
    let file = open_payload(&path).unwrap();
    let before = file.metadata().unwrap().modified().unwrap();
    let due = before + Duration::from_secs(ACCESS_REFRESH_INTERVAL_SECS);
    assert_eq!(
        refresh_access(&file, before, due - Duration::from_secs(1)),
        before
    );
    assert_eq!(file.metadata().unwrap().modified().unwrap(), before);
    assert_eq!(refresh_access(&file, before, due), due);
    drop(file);
    assert_eq!(fs::metadata(path).unwrap().modified().unwrap(), due);
    let _ = fs::remove_dir_all(&root);
}

#[cfg(unix)]
#[test]
fn refresh_never_touches_a_replacement_at_the_same_path() {
    let root = temp_root("touch-replaced");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"x", "0.6", &[]).unwrap();
    cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    set_access(&cache, key, 1_600_000_000);
    let path = cache.entry_dir(key).join("cog.vbc");
    let file = open_payload(&path).unwrap();
    let before = file.metadata().unwrap().modified().unwrap();
    cache.store(key, b"v", "p", 1, "0.6.0", vec![]).unwrap();
    set_access(&cache, key, 1_600_000_200);
    let due = before + std::time::Duration::from_secs(ACCESS_REFRESH_INTERVAL_SECS);
    assert_eq!(refresh_access(&file, before, due), due);
    assert_eq!(cache.list().unwrap()[0].1.last_accessed_at, 1_600_000_200);
    let _ = fs::remove_dir_all(&root);
}

// Concurrency contract — last writer wins on identical key (content-addressed) ----------

#[test]
fn concurrent_store_same_key_yields_consistent_entry() {
    use std::thread;
    let root = temp_root("concurrent");
    let cache = ScriptCache::at(root.clone()).unwrap();
    let key = key_for(b"shared", "0.6", &[]).unwrap();
    let bytecode = b"AAAA";
    let handles: Vec<_> = (0..4)
        .map(|_| {
            let c = cache.clone();
            thread::spawn(move || {
                c.store(key, bytecode, "p", 4, "0.6.0", vec![]).unwrap();
            })
        })
        .collect();
    for h in handles {
        h.join().unwrap();
    }
    // After all stores, exactly one entry exists with the expected bytes.
    let entry = cache.lookup(key).unwrap().expect("hit");
    assert_eq!(entry.vbc, bytecode);
    assert_eq!(
        fs::read_dir(&root).unwrap().count(),
        1,
        "no staging residue"
    );
    let listing = cache.list().unwrap();
    assert_eq!(listing.len(), 1);
    let _ = fs::remove_dir_all(&root);
}
