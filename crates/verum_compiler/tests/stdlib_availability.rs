//! Build-only availability must follow the verified copy, including stale
//! opt-ins. A missing, stale or malformed summary is never a clean result.
#[allow(dead_code)]
#[path = "../build.rs"]
mod build_script;

use build_script::{
    availability::{self, Counts},
    availability_warning,
    bake_receipt::{self, Inputs},
    publish_availability,
};
use std::{fs, path::Path};

fn digest(bytes: &[u8]) -> [u8; 32] {
    *blake3::hash(bytes).as_bytes()
}

fn bundle(archive: &Path, body: &[u8]) -> Inputs<'static> {
    fs::write(archive, body).unwrap();
    fs::write(archive.with_extension("core_metadata"), b"metadata").unwrap();
    fs::write(archive.with_extension("symbol_graph"), b"symbols").unwrap();
    let inputs = Inputs {
        producer: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        target: "fixture",
        source: bake_receipt::source_digests([("mod.vr", b"source".as_slice())]),
    };
    inputs.record(archive, blake3::hash(body)).unwrap();
    inputs
}

#[test]
fn fresh_and_cached_counts_belong_to_the_verified_private_copy() {
    let root = tempfile::tempdir().unwrap();
    let archive = root.path().join("runtime.vbca");
    let staged = root.path().join("staged.vbca");
    let copy = root.path().join("private.vbca");
    let inputs = bundle(&staged, b"bake");
    let counts = Counts { operations: 7, modules: 2 };
    counts.stage(&staged, digest).unwrap();
    assert!(counts.stage(&staged, digest).is_err());
    inputs.verify_file(&staged).unwrap();
    assert!(publish_availability(&staged, &archive));
    assert!(!availability::path(&staged).exists());
    bundle(&archive, b"bake");
    bundle(&copy, b"bake");
    let expected = format!(
        "cargo:warning=Stdlib availability archive={} unavailable_operations=7 affected_modules=2",
        blake3::hash(b"bake")
    );
    let fresh = inputs.verify_copy(&archive, &copy).unwrap();
    let cached = inputs.verify_copy(&archive, &copy).unwrap();
    let stale = bake_receipt::verify_previous_copy(&archive, &copy, "fixture").unwrap();
    assert!(bake_receipt::verify_previous_copy(&archive, &copy, "other").is_err());
    fs::write(&copy, b"substituted").unwrap();
    assert!(inputs.verify_copy(&archive, &copy).is_err());
    // Reporting does not hash the archive again or reopen a shared receipt.
    fs::remove_file(&archive).unwrap();
    fs::remove_file(bake_receipt::path(&archive)).unwrap();
    for verified in [fresh, cached, stale] {
        assert_eq!(availability_warning(&archive, &verified, true).as_str(), expected);
    }
}

#[test]
fn unknown_is_not_zero_and_lost_publication_invalidates_even_an_identical_bake() {
    let root = tempfile::tempdir().unwrap();
    let archive = root.path().join("runtime.vbca");
    let inputs = bundle(&archive, b"same");
    let verified = inputs.verify_copy(&archive, &archive).unwrap();
    let unknown = || {
        let warning = availability_warning(&archive, &verified, true);
        assert!(warning.contains("unavailable_operations=unknown affected_modules=unknown"));
        assert!(!warning.contains("operations=0"));
    };
    unknown();
    Counts { operations: 0, modules: 0 }.stage(&archive, digest).unwrap();
    assert!(availability_warning(&archive, &verified, true).ends_with("unavailable_operations=0 affected_modules=0"));
    assert!(availability_warning(&archive, &verified, false).contains("operations=unknown"));
    assert!(!publish_availability(&root.path().join("missing.vbca"), &archive));
    unknown();
    inputs.verify_file(&archive).unwrap();
}

#[test]
fn partial_corrupt_or_impossible_counts_cannot_forge_readiness() {
    let root = tempfile::tempdir().unwrap();
    let archive = root.path().join("runtime.vbca");
    let inputs = bundle(&archive, b"original");
    let verified = inputs.verify_copy(&archive, &archive).unwrap();
    let sidecar = availability::path(&archive);
    let unknown = || {
        assert!(availability_warning(&archive, &verified, true).contains("operations=unknown"));
    };
    for (operations, modules) in [(0, 1), (7, 0), (3, 4)] {
        Counts { operations, modules }.stage(&archive, digest).unwrap();
        unknown();
        fs::remove_file(&sidecar).unwrap();
    }
    Counts { operations: 7, modules: 2 }.stage(&archive, digest).unwrap();
    let bytes = fs::read(&sidecar).unwrap();
    for index in 0..bytes.len() {
        let mut corrupt = bytes.clone();
        corrupt[index] ^= 1;
        fs::write(&sidecar, corrupt).unwrap();
        unknown();
    }
    fs::write(&sidecar, &bytes[..bytes.len() - 1]).unwrap();
    unknown();
    fs::write(&sidecar, [0; 49]).unwrap();
    unknown();
    inputs.verify_file(&archive).unwrap();
}

#[test]
fn counts_cannot_be_replayed_after_archive_or_metadata_replacement() {
    let root = tempfile::tempdir().unwrap();
    let archive = root.path().join("runtime.vbca");
    let inputs = bundle(&archive, b"old");
    Counts { operations: 0, modules: 0 }.stage(&archive, digest).unwrap();
    let original = inputs.verify_copy(&archive, &archive).unwrap();
    fs::write(archive.with_extension("core_metadata"), b"replacement").unwrap();
    assert!(inputs.verify_copy(&archive, &archive).is_err());
    inputs.record(&archive, original.archive).unwrap();
    let changed = inputs.verify_copy(&archive, &archive).unwrap();
    assert_eq!(original.archive, changed.archive);
    assert!(availability_warning(&archive, &changed, true).contains("operations=unknown"));
    bundle(&archive, b"other");
    let changed = inputs.verify_copy(&archive, &archive).unwrap();
    assert_ne!(original.archive, changed.archive);
    assert!(availability_warning(&archive, &changed, true).contains("operations=unknown"));
}

#[allow(dead_code)]
#[path = "../build_support/stdlib_cache.rs"]
mod stdlib_cache;

#[test]
fn build_script_reports_cached_counts_and_handles_legacy_or_source_only_inputs() {
    use std::process::Command;
    const CHILD: &str = "VERUM_AVAILABILITY_TEST_CHILD";
    if std::env::var_os(CHILD).is_some() {
        build_script::main();
        return;
    }

    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let manifest = root.join("crates/verum_compiler");
    let target = root.join("target");
    let cache = target.join("precompiled-stdlib");
    let archive = cache.join("runtime.vbca");
    let out = target.join("out");
    for dir in [&manifest, &cache, &out, &root.join("core"), &root.join(".cargo"),
        &root.join("crates/verum_stdlib_precompiler/src")] {
        fs::create_dir_all(dir).unwrap();
    }
    let package = "name = \"verum_stdlib_precompiler\"\nversion = \"0.0.0\"\n";
    fs::write(root.join("Cargo.toml"), "[workspace]\nmembers = [\"crates/verum_stdlib_precompiler\"]\n").unwrap();
    fs::write(root.join("Cargo.lock"), format!("version = 4\n[[package]]\n{package}")).unwrap();
    fs::write(root.join("crates/verum_stdlib_precompiler/Cargo.toml"), format!("[package]\n{package}")).unwrap();
    fs::write(root.join("crates/verum_stdlib_precompiler/src/main.rs"), "fn main() {}").unwrap();
    fs::write(root.join("rust-toolchain.toml"), "[toolchain]\nchannel = \"stable\"\n").unwrap();
    fs::write(root.join(".cargo/config.toml"), "").unwrap();
    fs::write(root.join("core/mod.vr"), "module core;").unwrap();
    let source = [("mod.vr", b"module core;".as_slice())];
    let state = stdlib_cache::producer_hasher(root, build_script::PRECOMPILE_SCHEMA_VERSION, |_| {}).unwrap();
    let producer = state.finalize().to_hex();
    let key = stdlib_cache::finish_archive_key(state, source);
    bundle(&archive, b"cached");
    Inputs {
        producer: producer.as_str(),
        target: "fixture",
        source: bake_receipt::source_digests(source),
    }.record(&archive, blake3::hash(b"cached")).unwrap();
    fs::write(archive.with_added_extension("checksum"), key.to_hex().as_str()).unwrap();

    let invoke = |disabled| {
        let mut command = Command::new(std::env::current_exe().unwrap());
        command.args(["--exact", "build_script_reports_cached_counts_and_handles_legacy_or_source_only_inputs", "--nocapture"])
            .env(CHILD, "1")
            .env("CARGO_MANIFEST_DIR", &manifest)
            .env("CARGO_TARGET_DIR", &target)
            .env("OUT_DIR", &out)
            .env("TARGET", "fixture")
            .env("PATH", &out)
            .env_remove("VERUM_NO_AUTO_PRECOMPILE")
            .env_remove("VERUM_ALLOW_STALE_STDLIB")
            .env_remove("VERUM_STDLIB_SEED_DIR")
            .env_remove("DOCS_RS");
        if disabled { command.env("VERUM_NO_AUTO_PRECOMPILE", "1"); }
        let output = command.output().unwrap();
        let stdout = String::from_utf8(output.stdout).unwrap();
        assert!(output.status.success(), "{stdout} {:?}", String::from_utf8_lossy(&output.stderr));
        stdout
    };
    let legacy = invoke(false);
    assert!(legacy.contains("Stdlib precompile cache HIT"), "{legacy}");
    assert!(legacy.contains("unavailable_operations=unknown affected_modules=unknown"));
    Counts { operations: 9, modules: 3 }.stage(&archive, digest).unwrap();
    let cached = invoke(false);
    assert_eq!(cached.matches("cargo:warning=Stdlib availability archive=").count(), 1);
    assert!(cached.contains("unavailable_operations=9 affected_modules=3"));
    assert_eq!(fs::read(out.join("stdlib_runtime.vbca")).unwrap(), b"cached");
    fs::remove_file(bake_receipt::path(&archive)).unwrap();
    let bootstrap = invoke(true);
    assert!(bootstrap.contains("Source-only stdlib bootstrap"));
    assert!(!bootstrap.contains("unavailable_operations="));
    assert!(fs::read(out.join("stdlib_runtime.vbca")).unwrap().is_empty());
}
