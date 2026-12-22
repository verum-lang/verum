//! Included by the production cache module to exercise its actual key producer.
use super::{AotObjectCache, object_key};
use crate::pipeline::StdlibMetadataState;
use std::{
    fs,
    path::Path,
    time::{Duration, UNIX_EPOCH},
};

fn stamp(path: &Path) {
    fs::File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_times(fs::FileTimes::new().set_modified(UNIX_EPOCH + Duration::from_secs(1_000_000)))
        .unwrap();
}

#[test]
fn native_object_keys_distinguish_same_stamped_compilers_by_bytes() {
    let root = tempfile::tempdir().unwrap();
    let first = root.path().join("compiler-a");
    let changed = root.path().join("compiler-b");
    let copied = root.path().join("compiler-copy");
    fs::write(&first, b"compiler-A").unwrap();
    fs::write(&changed, b"compiler-B").unwrap();
    fs::copy(&first, &copied).unwrap();
    stamp(&first);
    stamp(&changed);
    assert_eq!(
        fs::metadata(&first).unwrap().len(),
        fs::metadata(&changed).unwrap().len()
    );
    assert_eq!(
        fs::metadata(&first).unwrap().modified().unwrap(),
        fs::metadata(&changed).unwrap().modified().unwrap()
    );
    let source = b"fn answer() -> Int { 73 }";
    let source_hash = blake3::hash(source);
    let stdlib = blake3::hash(b"embedded stdlib archive");
    let key = |path: &Path| {
        object_key(
            &crate::cache_identity::file(path).unwrap(),
            "target=A",
            source.len(),
            &source_hash,
            &stdlib,
        )
    };
    assert_ne!(key(&first), key(&changed));
    assert_eq!(key(&first), key(&copied));
}

#[test]
fn native_keys_preserve_source_target_and_stdlib_dependencies() {
    let compiler = blake3::hash(b"compiler");
    let source = blake3::hash(b"source");
    let stdlib = blake3::hash(b"stdlib");
    let key = object_key(&compiler, "target=A", 6, &source, &stdlib);
    for other in [
        object_key(&compiler, "target=B", 6, &source, &stdlib),
        object_key(&compiler, "target=A", 6, &blake3::hash(b"change"), &stdlib),
        object_key(
            &compiler,
            "target=A",
            6,
            &source,
            &blake3::hash(b"changed stdlib"),
        ),
    ] {
        assert_ne!(key, other);
    }
}

#[test]
#[cfg(unix)]
fn missing_executable_cannot_prepare_native_cache() {
    const CHILD: &str = "VERUM_AOT_CACHE_IDENTITY_TEST_CHILD";
    if let Some(copy) = std::env::var_os(CHILD) {
        let actual = std::env::current_exe().unwrap();
        assert_eq!(actual, std::path::PathBuf::from(copy));
        fs::remove_file(&actual).unwrap();
        let root = tempfile::tempdir().unwrap();
        let source = root.path().join("main.vr");
        fs::write(&source, "fn main() -> Int { 73 }").unwrap();
        let metadata = StdlibMetadataState::LazyEmbedded(Default::default());
        for _ in 0..2 {
            assert!(crate::cache_identity::executable().is_err());
            assert!(AotObjectCache::prepare(root.path(), &source, "same-config", &metadata).is_none());
        }
        assert!(!root.path().join("aot-object-cache").exists());
        return;
    }
    let root = tempfile::tempdir().unwrap();
    let copy = root.path().canonicalize().unwrap().join("cache-test");
    fs::copy(std::env::current_exe().unwrap(), &copy).unwrap();
    let output = std::process::Command::new(&copy)
        .args(["--exact", "pipeline::aot_object_cache::identity_tests::missing_executable_cannot_prepare_native_cache", "--nocapture"])
        .env(CHILD, &copy).output().unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        std::str::from_utf8(&output.stdout).unwrap_or("<invalid UTF-8>"),
        std::str::from_utf8(&output.stderr).unwrap_or("<invalid UTF-8>")
    );
    assert!(!copy.exists(), "the child must remove its own executable");
}

#[test]
fn native_object_cache_follows_embedded_declarations() {
    const CHILD: &str = "VERUM_NATIVE_STDLIB_CACHE_CHILD";
    if let Ok(case) = std::env::var(CHILD) {
        tracing_subscriber::fmt()
            .with_writer(std::io::stderr)
            .with_max_level(tracing::Level::WARN)
            .init();
        let root = std::env::current_dir().unwrap();
        let source = root.join("main.vr");
        let prepare = |metadata| AotObjectCache::prepare(&root, &source, "target=A", metadata);
        let embedded = StdlibMetadataState::LazyEmbedded(Default::default());
        let empty = StdlibMetadataState::Eager(None);
        let index = verum_types::core_metadata_index::CoreMetadataIndex::from_metadata(
            verum_types::core_metadata::CoreMetadata::default().into(),
        );
        let injected = StdlibMetadataState::Eager(Some(index.into()));
        assert!(prepare(&empty).is_none());
        assert!(prepare(&injected).is_none());
        if case == "explicit" || !crate::embedded_stdlib_vbc::has_runtime_archive() {
            assert!(prepare(&embedded).is_none());
            return;
        }

        // A flat SDK may have an adjacent core tree for tooling. Neither
        // installing it nor editing a shadow tree may change the object.
        let before = prepare(&embedded).unwrap().key;
        fs::create_dir("core").unwrap();
        for contents in ["// sdk source\n", "// edited shadow\n"] {
            fs::write("core/mod.vr", contents).unwrap();
            assert_eq!(prepare(&embedded).unwrap().key, before);
        }
        let digest = crate::embedded_stdlib_vbc::embedded_archive_digest().unwrap();
        assert_eq!(
            crate::embedded_stdlib_vbc::resolved_stdlib_identity(),
            format!("emb:{}", digest.to_hex())
        );
        return;
    }

    // Isolate cwd and environment from other tests in the same process.
    for case in ["embedded", "explicit"] {
        let root = tempfile::tempdir().unwrap();
        fs::write(root.path().join("main.vr"), "fn main() -> Int { 73 }").unwrap();
        let core = root.path().join("core");
        let mut command = std::process::Command::new(std::env::current_exe().unwrap());
        command
            .args([
                "--exact",
                "pipeline::aot_object_cache::identity_tests::native_object_cache_follows_embedded_declarations",
                "--nocapture",
            ])
            .current_dir(root.path())
            .env(CHILD, case)
            .env("VERUM_CORE_PATH", &core)
            .env_remove("VERUM_STDLIB_PATH");
        if case == "explicit" {
            fs::create_dir(&core).unwrap();
            fs::write(core.join("mod.vr"), "// explicit stdlib\n").unwrap();
            command.env("VERUM_STDLIB_PATH", &core);
        }
        let output = command.output().unwrap();
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert!(output.status.success() && stdout.contains("1 passed"), "{stdout}\n{stderr}");
        assert!(!stderr.contains("No stdlib source found"), "{stderr}");
    }
}

fn synthetic_macho64(uuid: [u8; 16], extra_tail: usize) -> Vec<u8> {
    let mut buf = vec![0u8; 32 + 24 + extra_tail];
    // MH_MAGIC_64 (LE)
    buf[0..4].copy_from_slice(&0xfeed_facfu32.to_le_bytes());
    // ncmds = 1, sizeofcmds = 24
    buf[16..20].copy_from_slice(&1u32.to_le_bytes());
    buf[20..24].copy_from_slice(&24u32.to_le_bytes());
    // LC_UUID (0x1b), cmdsize = 24
    buf[32..36].copy_from_slice(&0x1bu32.to_le_bytes());
    buf[36..40].copy_from_slice(&24u32.to_le_bytes());
    buf[40..56].copy_from_slice(&uuid);
    buf
}

fn synthetic_elf64_build_id(build_id: &[u8], align: u64) -> Vec<u8> {
    // 64B ELF header + 56B single PT_NOTE phdr + note payload
    let align_up = |n: usize| (n + (align as usize - 1)) & !(align as usize - 1);
    let mut note = Vec::new();
    note.extend_from_slice(&4u32.to_le_bytes()); // namesz ("GNU\0")
    note.extend_from_slice(&(build_id.len() as u32).to_le_bytes()); // descsz
    note.extend_from_slice(&3u32.to_le_bytes()); // NT_GNU_BUILD_ID
    note.extend_from_slice(b"GNU\0");
    while note.len() < align_up(16) {
        note.push(0);
    }
    note.extend_from_slice(build_id);
    while note.len() % (align as usize) != 0 {
        note.push(0);
    }

    let ph_off = 64u64;
    let note_off = 120u64;
    let mut buf = vec![0u8; 120 + note.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[32..40].copy_from_slice(&ph_off.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum

    // PT_NOTE phdr at offset 64
    let ph = &mut buf[64..120];
    ph[0..4].copy_from_slice(&4u32.to_le_bytes()); // PT_NOTE
    ph[8..16].copy_from_slice(&note_off.to_le_bytes()); // p_offset
    ph[32..40].copy_from_slice(&(note.len() as u64).to_le_bytes()); // p_filesz
    ph[48..56].copy_from_slice(&align.to_le_bytes()); // p_align

    buf[120..].copy_from_slice(&note);
    buf
}

#[test]
fn t5582_macho_uuid_fast_path_distinguishes_ids_and_falls_back_on_zero_or_truncated() {
    let root = tempfile::tempdir().unwrap();
    let a = root.path().join("macho-a");
    let b = root.path().join("macho-b");
    let a_copy = root.path().join("macho-a-copy");
    let zero = root.path().join("macho-zero");
    let trunc = root.path().join("macho-trunc");

    let bytes_a = synthetic_macho64([0x11; 16], 128);
    let bytes_b = synthetic_macho64([0x22; 16], 128);
    let bytes_zero = synthetic_macho64([0x00; 16], 128);
    let mut bytes_trunc = synthetic_macho64([0x33; 16], 0);
    // Corrupt sizeofcmds beyond file length to trigger fallback.
    bytes_trunc[20..24].copy_from_slice(&4096u32.to_le_bytes());

    fs::write(&a, &bytes_a).unwrap();
    fs::write(&b, &bytes_b).unwrap();
    fs::copy(&a, &a_copy).unwrap();
    fs::write(&zero, &bytes_zero).unwrap();
    fs::write(&trunc, &bytes_trunc).unwrap();
    stamp(&a);
    stamp(&b);

    let id_a = crate::cache_identity::file(&a).unwrap();
    let id_b = crate::cache_identity::file(&b).unwrap();
    let id_copy = crate::cache_identity::file(&a_copy).unwrap();
    assert_ne!(id_a, id_b, "distinct LC_UUIDs must produce distinct identities");
    assert_eq!(id_a, id_copy, "copied binary with different mtime keeps identity");
    assert_ne!(id_a, blake3::hash(&bytes_a), "fast path must use domain-separated LC_UUID digest");

    // All-zero UUID and truncated load commands must rewind and hash the entire file.
    assert_eq!(crate::cache_identity::file(&zero).unwrap(), blake3::hash(&bytes_zero));
    assert_eq!(crate::cache_identity::file(&trunc).unwrap(), blake3::hash(&bytes_trunc));
}

#[test]
fn t5582_elf_build_id_fast_path_handles_align4_align8_and_fallback() {
    let root = tempfile::tempdir().unwrap();
    for align in [4u64, 8u64] {
        let a = root.path().join(format!("elf-a-{align}"));
        let b = root.path().join(format!("elf-b-{align}"));
        let copy = root.path().join(format!("elf-copy-{align}"));
        let bytes_a = synthetic_elf64_build_id(&[0xaa; 20], align);
        let bytes_b = synthetic_elf64_build_id(&[0xbb; 20], align);
        fs::write(&a, &bytes_a).unwrap();
        fs::write(&b, &bytes_b).unwrap();
        fs::copy(&a, &copy).unwrap();
        stamp(&a);
        stamp(&b);

        let id_a = crate::cache_identity::file(&a).unwrap();
        let id_b = crate::cache_identity::file(&b).unwrap();
        let id_copy = crate::cache_identity::file(&copy).unwrap();
        assert_ne!(id_a, id_b, "distinct NT_GNU_BUILD_IDs must differ (align={align})");
        assert_eq!(id_a, id_copy);
        assert_ne!(id_a, blake3::hash(&bytes_a), "fast path must fire for ELF build-id (align={align})");
    }

    // Missing PT_NOTE falls back cleanly to raw full-file blake3.
    let no_note = root.path().join("elf-no-note");
    let mut raw = vec![0u8; 128];
    raw[0..4].copy_from_slice(b"\x7fELF");
    raw[4] = 2;
    raw[5] = 1;
    fs::write(&no_note, &raw).unwrap();
    assert_eq!(crate::cache_identity::file(&no_note).unwrap(), blake3::hash(&raw));
}

#[test]
#[cfg(any(target_os = "macos", target_os = "linux"))]
fn t5582_current_executable_uses_build_id_fast_path() {
    let exe = std::env::current_exe().unwrap();
    let cached = *crate::cache_identity::executable().unwrap();
    let direct = crate::cache_identity::file(&exe).unwrap();
    assert_eq!(cached, direct);
    // On macOS (LC_UUID) and Linux (NT_GNU_BUILD_ID), the fast path produces a
    // domain-separated digest distinct from raw full-file blake3.
    let raw = fs::read(&exe).unwrap();
    assert_ne!(cached, blake3::hash(&raw));
}
