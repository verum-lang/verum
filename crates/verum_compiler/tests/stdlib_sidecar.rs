//! Exercise admission even on a source-only bootstrap with no stdlib bake.
#[path = "../src/embedded_stdlib_vbc/sidecar.rs"]
mod sidecar;

use sidecar::{Expected, Pack};
use std::{fs, io, path::Path};

const VBC: &[u8] = b"runtime archive";
const METADATA: &[u8] = b"runtime sidecar";

fn expected(bytes: &[u8]) -> Expected {
    Expected {
        len: bytes.len(),
        digest: blake3::hash(bytes),
    }
}

fn open(exe: &Path) -> io::Result<Pack> {
    Pack::open(exe, expected(VBC), expected(METADATA))
}

fn fixture() -> tempfile::TempDir {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path().join("stdlib");
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("runtime.vbca"), VBC).unwrap();
    fs::write(dir.join("runtime.core_metadata"), METADATA).unwrap();
    root
}

#[test]
fn admitted_bytes_are_stable_after_replacement() {
    let root = fixture();
    let exe = root.path().join("verum");
    let admitted = open(&exe).unwrap();
    fs::rename(root.path().join("stdlib"), root.path().join("old")).unwrap();
    assert!(open(&exe).is_err());
    fs::remove_dir_all(root.path().join("old")).unwrap();
    assert_eq!(admitted.archive.as_slice(), VBC);
    assert_eq!(admitted.metadata.as_slice(), METADATA);
    assert!(open(Path::new("verum")).is_err());
}

#[test]
fn admission_hashes_full_blocks_and_the_partial_tail() {
    let root = fixture();
    let exe = root.path().join("verum");
    let path = root.path().join("stdlib/runtime.vbca");
    const BOUNDARY: usize = 4 * 1024 * 1024;
    let mut bytes = verum_common::List::from_elem(0xa5u8, BOUNDARY + 17);
    let archive = expected(bytes.as_slice());
    let read = || Pack::open(&exe, archive, expected(METADATA));
    fs::write(&path, bytes.as_slice()).unwrap();
    assert_eq!(read().unwrap().archive.as_slice(), bytes.as_slice());

    for offset in [BOUNDARY - 1, BOUNDARY, bytes.len() - 1] {
        bytes[offset] ^= 1;
        fs::write(&path, bytes.as_slice()).unwrap();
        let error = read().err().unwrap();
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert!(error.to_string().contains("runtime.vbca"));
        bytes[offset] ^= 1;
    }
}

#[test]
fn either_missing_truncated_extended_or_mixed_file_rejects_the_pair() {
    for (name, bytes, other) in [
        ("runtime.vbca", VBC, METADATA),
        ("runtime.core_metadata", METADATA, VBC),
    ] {
        assert_eq!(bytes.len(), other.len());
        let root = fixture();
        let exe = root.path().join("verum");
        let path = root.path().join("stdlib").join(name);
        fs::remove_file(&path).unwrap();
        let missing = open(&exe).err().unwrap();
        assert_eq!(missing.kind(), io::ErrorKind::NotFound);
        assert!(missing.to_string().contains(name));
        for bad in [&bytes[..bytes.len() - 1], b"runtime archive!", other] {
            fs::write(&path, bad).unwrap();
            let error = open(&exe).err().unwrap();
            assert_eq!(error.kind(), io::ErrorKind::InvalidData);
            assert!(error.to_string().contains(name));
        }
        fs::remove_file(&path).unwrap();
        fs::create_dir(&path).unwrap();
        assert!(open(&exe).is_err());
    }
}

#[cfg(unix)]
#[test]
fn reject_redirected_pack_and_members_even_if_the_bytes_match() {
    use std::os::unix::fs::symlink;
    let source = fixture();
    let target = fixture();
    let exe = target.path().join("verum");
    let dir = target.path().join("stdlib");
    let file = dir.join("runtime.vbca");
    fs::remove_file(&file).unwrap();
    symlink(source.path().join("stdlib/runtime.vbca"), &file).unwrap();
    assert!(open(&exe).is_err());
    fs::remove_dir_all(&dir).unwrap();
    symlink(source.path().join("stdlib"), dir).unwrap();
    assert!(open(&exe).is_err());
}

#[test]
fn preflight_accepts_valid_pack_and_rejects_missing_resized_dir_and_symlinks() {
    let root = fixture();
    let exe = root.path().join("verum");
    assert!(Pack::preflight(&exe, expected(VBC), expected(METADATA)).is_ok());
    assert!(Pack::preflight(Path::new("verum"), expected(VBC), expected(METADATA)).is_err());

    // Wrong length rejected without reading bytes.
    let vbc_path = root.path().join("stdlib/runtime.vbca");
    fs::write(&vbc_path, b"short").unwrap();
    let err = Pack::preflight(&exe, expected(VBC), expected(METADATA)).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("runtime.vbca"));

    // Missing member rejected.
    fs::remove_file(&vbc_path).unwrap();
    let err = Pack::preflight(&exe, expected(VBC), expected(METADATA)).unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::NotFound);

    // Symlink member rejected even when pointing at valid bytes.
    #[cfg(unix)]
    {
        let other = fixture();
        std::os::unix::fs::symlink(other.path().join("stdlib/runtime.vbca"), &vbc_path).unwrap();
        assert!(Pack::preflight(&exe, expected(VBC), expected(METADATA)).is_err());
    }
}

#[cfg(feature = "stdlib-sidecar")]
#[test]
fn relocated_compiler_requires_both_exact_members_and_pins_them() {
    use std::process::Command;
    use verum_compiler::{embedded_stdlib_metadata as meta, embedded_stdlib_vbc as vbc};

    const CHILD: &str = "VERUM_TEST_STDLIB_SIDECAR_CHILD";
    if let Some(mode) = std::env::var_os(CHILD) {
        if mode != "accepted" {
            let err = vbc::prepare_runtime().unwrap_err().to_string();
            assert!(err.contains(mode.to_str().unwrap()), "{err}");
            assert!(err.contains(vbc::runtime_bake_identity().unwrap()), "{err}");
            return;
        }
        vbc::prepare_runtime().unwrap();
        let archive = vbc::get_runtime_archive().unwrap();
        let index = meta::get_runtime_metadata_index().unwrap();
        assert!(index.is_sharded());
        assert_eq!(index.loaded_shard_count(), 0);
        assert!(archive.module_count() > 0);
        assert!(index.type_count() > 0);
        assert!(std::ptr::eq(archive, vbc::get_runtime_archive().unwrap()));
        return;
    }

    let temp = tempfile::tempdir().unwrap();
    let bin = temp.path().join("relocated compiler");
    let exe = bin.join(format!("host{}", std::env::consts::EXE_SUFFIX));
    let members = [
        ("runtime.vbca", env!("STDLIB_RUNTIME_VBC_PATH")),
        (
            "runtime.core_metadata",
            env!("STDLIB_RUNTIME_CORE_METADATA_PATH"),
        ),
    ];
    for dir in [temp.path().join("stdlib"), bin.join("stdlib")] {
        fs::create_dir_all(&dir).unwrap();
        for (name, source) in members {
            fs::copy(source, dir.join(name)).unwrap();
        }
    }
    fs::copy(std::env::current_exe().unwrap(), &exe).unwrap();
    let run = |mode: &str| {
        let status = Command::new(&exe)
            .current_dir(temp.path())
            .args([
                "--exact",
                "relocated_compiler_requires_both_exact_members_and_pins_them",
            ])
            .env(CHILD, mode)
            .env("VERUM_ALLOW_STDLIB_SOURCE_FALLBACK", "1")
            .status()
            .unwrap();
        assert!(status.success(), "{mode}: {status}");
    };
    run("accepted");
    for (name, source) in members {
        // The CWD has a valid copy throughout. Neither that nor source
        // fallback may mask an invalid installation next to the host.
        let path = bin.join("stdlib").join(name);
        fs::remove_file(&path).unwrap();
        run(name);
        let mut bytes = fs::read(source).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        fs::write(&path, bytes).unwrap();
        run(name);
        fs::copy(source, path).unwrap();
    }
}
