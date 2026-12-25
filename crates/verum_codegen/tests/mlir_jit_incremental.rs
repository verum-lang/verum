#![cfg(feature = "jit")]

use std::{fs, path::Path};
use verum_codegen::mlir::jit::{
    CacheConfig, CacheEntry, CacheOptions, ContentHash, IncrementalCache,
};

fn key(bytes: &[u8]) -> ContentHash {
    IncrementalCache::hash_content(bytes)
}

fn record(source: &[u8], payload: &[u8]) -> CacheEntry {
    CacheEntry::new(
        key(source),
        "test",
        payload.to_vec(),
        vec![],
        CacheOptions::default(),
    )
}

#[test]
fn cache_separates_code_generation_options() {
    let source = b"function";
    let baseline = key(source);
    assert_eq!(
        baseline,
        IncrementalCache::hash_with_options(source, &CacheOptions::default())
    );
    let variants = [
        CacheOptions {
            optimization_level: 0,
            ..CacheOptions::default()
        },
        CacheOptions {
            optimization_level: 3,
            ..CacheOptions::default()
        },
        CacheOptions {
            target_triple: Some("x86_64-unknown-linux-gnu".into()),
            ..CacheOptions::default()
        },
        CacheOptions {
            target_cpu: Some("generic".into()),
            ..CacheOptions::default()
        },
        CacheOptions {
            target_features: Some("+avx,-avx".into()),
            ..CacheOptions::default()
        },
        CacheOptions {
            target_features: Some("-avx,+avx".into()),
            ..CacheOptions::default()
        },
        CacheOptions {
            debug_info: true,
            ..CacheOptions::default()
        },
    ];
    let mut keys = vec![baseline];
    for variant in variants {
        let current = IncrementalCache::hash_with_options(source, &variant);
        assert!(!keys.contains(&current));
        keys.push(current);
    }
}

fn record_path(dir: &Path) -> std::path::PathBuf {
    fs::read_dir(dir).unwrap().next().unwrap().unwrap().path()
}

#[test]
fn invalid_records_are_misses_at_startup_and_during_late_load() {
    let dir = tempfile::tempdir().unwrap();
    let config = CacheConfig::new(dir.path());
    let reader = IncrementalCache::new(config.clone()).unwrap();
    let writer = IncrementalCache::new(config.clone()).unwrap();
    let hash = key(b"source");
    writer.put(record(b"source", b"compiled")).unwrap();
    let path = record_path(dir.path());
    let original = fs::read(&path).unwrap();
    let (digest, entry): (ContentHash, CacheEntry) = serde_json::from_slice(&original).unwrap();
    for change in 0..7 {
        let mut bad = entry.clone();
        match change {
            0 => bad.version -= 1,
            1 => bad.hash[0] ^= 1,
            2 => bad.size += 1,
            3 => bad.options.optimization_level = 3,
            4 => bad.options.target_features = Some("+avx2".into()),
            5 => bad.data[0] ^= 1,
            _ => bad.last_accessed = u64::MAX,
        }
        fs::write(&path, serde_json::to_vec(&(digest, bad)).unwrap()).unwrap();
        let cold = IncrementalCache::new(config.clone()).unwrap();
        assert!(cold.is_empty());
        assert!(!cold.contains(&hash));
        assert!(reader.get(&hash).is_none());
    }
    fs::write(&path, &original[..original.len() / 2]).unwrap();
    assert!(reader.get(&hash).is_none());
    fs::write(&path, &original).unwrap();
    assert_eq!(reader.get(&hash).unwrap().data, b"compiled");
    assert_eq!(reader.size(), 8);
    let cold = IncrementalCache::new(config).unwrap();
    assert_eq!(cold.get(&hash).unwrap().data, b"compiled");
}

#[test]
fn capacity_rejection_and_replacement_terminate_without_losing_entries() {
    assert!(IncrementalCache::new(CacheConfig::memory_only().max_entries(0)).is_err());
    let cache =
        IncrementalCache::new(CacheConfig::memory_only().max_size(4).max_entries(1)).unwrap();
    cache.put(record(b"m", b"old")).unwrap();
    assert!(cache.put(record(b"m", b"large")).is_err());
    assert_eq!(cache.get(&key(b"m")).unwrap().data, b"old");
    let mut bad = record(b"m", b"new");
    bad.version -= 1;
    assert!(cache.put(bad).is_err());
    cache.put(record(b"m", b"four")).unwrap();
    assert_eq!((cache.len(), cache.size()), (1, 4));
    cache.put(record(b"x", b"x")).unwrap();
    assert_eq!((cache.len(), cache.size()), (1, 1));
    assert!(!cache.contains(&key(b"m")));
}

#[test]
fn dependencies_survive_restart_and_clear_preserves_other_files() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = CacheConfig::new(dir.path());
    fs::write(dir.path().join("notes.cache"), b"keep").unwrap();
    let writer = IncrementalCache::new(cfg.clone()).unwrap();
    let mut record = record(b"child", b"compiled");
    record.dependencies.push(key(b"a"));
    writer.put(record.clone()).unwrap();
    record.dependencies[0] = key(b"b");
    writer.put(record).unwrap();
    writer.invalidate(&key(b"a"));
    assert!(writer.contains(&key(b"child")));
    drop(writer);
    let reader = IncrementalCache::new(cfg).unwrap();
    assert!(reader.contains(&key(b"child")));
    reader.invalidate(&key(b"b"));
    assert!(!reader.contains(&key(b"child")));
    reader.clear().unwrap();
    assert_eq!(fs::read(dir.path().join("notes.cache")).unwrap(), b"keep");
}
