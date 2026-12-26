//! Automatic archive identity uses the actual build-script hash implementation.
//! Policy controls include a dependency-free Cargo fixture; none bake an archive.

#[allow(dead_code)]
#[path = "../build.rs"]
mod build_script;
#[path = "../build_support/stdlib_cache.rs"]
mod stdlib_cache;
use build_script::bake_receipt;

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};
use verum_common::{List, Set, Text};

const SCHEMA: &str = "unchanged-wire-schema";
const CORE: &[(&str, &[u8])] = &[("mod.vr", b"public type Identity<T> is T;")];
const PARSER_DECLARATIONS: &str = "crates/verum_fast_parser/src/decl.rs";
const PARSER_MANIFEST: &str = "crates/verum_fast_parser/Cargo.toml";
const PARSER_SOURCE: &str = include_str!("../../verum_fast_parser/src/decl.rs");

#[test]
fn dependency_graph_reports_every_serialized_edge() {
    // One module. The dotted call adds both its module and the full function.
    let expected = b"\x01\0\0\0\x09\0core.demo\x03\0\
                     \x00\x0a\0core.other\
                     \x01\x09\0core.data\
                     \x03\x0f\0core.other.read";
    for root in ["core", "super"] {
        let source = format!(
            "mount core.data.*;\nfn probe() -> Int {{ {root}.read(); {root}.other.read() }}\n"
        );
        let (graph, count) = build_script::build_dep_graph(&[("demo.vr".into(), source.into_bytes())]);
        assert_eq!(graph.as_slice(), expected, "root {root}");
        assert_eq!(count, 3);
    }
}

fn write(root: &Path, relative: &str, bytes: impl AsRef<[u8]>) {
    let path = root.join(relative);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, bytes).unwrap();
}

/// A real manifest/lock topology. These files describe the controlled producer;
/// no missing manifest is treated as an empty or successful dependency graph.
fn producer_fixture() -> tempfile::TempDir {
    let root = tempfile::tempdir().unwrap();
    let packages = ["verum_stdlib_precompiler", "verum_compiler", "verum_fast_parser",
        "verum_ast", "verum_vbc", "verum_types", "verum_modules"];
    let mut workspace = Text::from("[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\"]\n[workspace.dependencies]\n");
    let mut lock = Text::from("version = 4\n");
    for name in packages {
        workspace.push_str(&format!("{name} = {{ path = \"crates/{name}\" }}\n"));
        let mut manifest = Text::from(format!("[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\n"));
        lock.push_str(&format!("\n[[package]]\nname = \"{name}\"\nversion = \"0.0.0\"\n"));
        if name == "verum_stdlib_precompiler" {
            manifest.push_str("[dependencies]\n");
            lock.push_str("dependencies = [\n");
            for dependency in &packages[1..] {
                manifest.push_str(&format!("{dependency}.workspace = true\n"));
                lock.push_str(&format!("\"{dependency}\",\n"));
            }
            lock.push_str("]\n");
        }
        write(root.path(), &format!("crates/{name}/Cargo.toml"), manifest);
        write(root.path(), &format!("crates/{name}/src/lib.rs"), "// controlled producer source\n");
    }
    write(root.path(), "Cargo.toml", workspace);
    write(root.path(), "Cargo.lock", lock);
    write(root.path(), "rust-toolchain.toml", include_str!("../../../rust-toolchain.toml"));
    write(root.path(), ".cargo/config.toml", "");
    root
}

fn key(root: &Path, schema: &str, core: &[(&str, &[u8])]) -> (blake3::Hash, List<PathBuf>) {
    let mut dependencies = List::new();
    let key = stdlib_cache::compute_archive_key(root, schema, core.iter().copied(), |path| {
        dependencies.push(path.to_owned());
    });
    (key, dependencies)
}

#[test]
fn unchanged_inputs_keep_the_key_across_runs_and_checkout_roots() {
    let first = producer_fixture();
    let second = producer_fixture();
    for root in [first.path(), second.path()] {
        write(root, PARSER_DECLARATIONS, PARSER_SOURCE);
    }
    let expected = key(first.path(), SCHEMA, CORE).0;
    assert_eq!(expected, key(first.path(), SCHEMA, CORE).0);
    assert_eq!(expected, key(second.path(), SCHEMA, CORE).0);
}

#[test]
fn declaration_parameter_classification_changes_the_key_without_core_or_schema_changes() {
    let root = producer_fixture();
    let fixed = "let body = if is_alias_syntax || is_parameter_alias {";
    let previous = "let body = if is_alias_syntax {";
    assert_eq!(PARSER_SOURCE.matches(fixed).count(), 1);
    // This is the actual T1720 branch condition. Disabling that condition
    // classifies `Identity<T> is T` as a marker rather than a generic alias.
    // It is a semantic producer edit, not a core/source or wire-schema edit.
    write(
        root.path(),
        PARSER_DECLARATIONS,
        PARSER_SOURCE.replace(fixed, previous),
    );
    let before = key(root.path(), SCHEMA, CORE).0;
    write(root.path(), PARSER_DECLARATIONS, PARSER_SOURCE);
    let after = key(root.path(), SCHEMA, CORE).0;
    assert_ne!(
        before, after,
        "parser-only alias semantics must invalidate the archive"
    );
}

#[test]
fn dereference_copy_semantics_invalidate_the_archive_without_schema_changes() {
    const PATH: &str = "crates/verum_vbc/src/codegen/place_copies.rs";
    const SOURCE: &str = include_str!("../../verum_vbc/src/codegen/place_copies.rs");
    let root = producer_fixture();
    let with_copy = "TypeRef::Reference { inner, mutability, .. } => {";
    let without_copy = "TypeRef::Reference { inner: _, mutability: _, .. } => { return None;";
    assert_eq!(SOURCE.matches(with_copy).count(), 1);
    write(root.path(), PATH, SOURCE.replace(with_copy, without_copy));
    let before = key(root.path(), SCHEMA, CORE).0;
    write(root.path(), PATH, SOURCE);
    let (after, dependencies) = key(root.path(), SCHEMA, CORE);
    assert_ne!(before, after, "dereference-copy semantics are an archive producer input");
    assert_eq!(after, key(root.path(), SCHEMA, CORE).0);
    assert_eq!(dependencies.iter().filter(|path| **path == root.path().join(PATH)).count(), 1);
}

#[test]
fn forward_declaration_witnesses_invalidate_the_archive_without_schema_changes() {
    const PATH: &str = "crates/verum_vbc/src/codegen/declaration_interface.rs";
    const SOURCE: &str = include_str!("../../verum_vbc/src/codegen/declaration_interface.rs");
    let root = producer_fixture();
    let preserved = "descriptor.semantic_params = Some(semantic);";
    assert_eq!(SOURCE.matches(preserved).count(), 1);
    write(root.path(), PATH, SOURCE.replace(preserved, "descriptor.semantic_params = None;"));
    let before = key(root.path(), SCHEMA, CORE).0;
    write(root.path(), PATH, SOURCE);
    let (after, dependencies) = key(root.path(), SCHEMA, CORE);
    assert_ne!(before, after, "forward ownership witnesses are an archive producer input");
    assert_eq!(after, key(root.path(), SCHEMA, CORE).0);
    assert_eq!(dependencies.iter().filter(|path| **path == root.path().join(PATH)).count(), 1);
}

#[test]
fn ast_and_lowering_source_trees_invalidate_on_edits_additions_and_removals() {
    for (tree, file) in [
        ("crates/verum_ast/src", "visitor.rs"),
        ("crates/verum_vbc/src/codegen", "registers.rs"),
        ("crates/verum_vbc/src/codegen", "nested/new_lowering.rs"),
    ] {
        let root = producer_fixture();
        let (missing, watched) = key(root.path(), SCHEMA, CORE);
        assert!(watched.iter().any(|path| path.is_dir() && root.path().join(tree).starts_with(path)),
            "Cargo must detect future files in {tree}");
        let source = &format!("{tree}/{file}");
        write(root.path(), source, b"original");
        let (original, dependencies) = key(root.path(), SCHEMA, CORE);
        assert_ne!(original, missing, "adding {source}");
        assert_eq!(dependencies.iter().filter(|path| **path == root.path().join(source)).count(), 1);
        write(root.path(), source, b"changed");
        assert_ne!(key(root.path(), SCHEMA, CORE).0, original, "editing {source}");
        fs::remove_file(root.path().join(source)).unwrap();
        assert_eq!(key(root.path(), SCHEMA, CORE).0, missing, "removing {source}");
    }
}

#[test]
fn producer_content_cannot_impersonate_a_second_source_file() {
    let root = producer_fixture();
    let first = "crates/verum_ast/src/a.rs";
    let second = "crates/verum_ast/src/b.rs";
    write(root.path(), first, format!("first\0{second}\0last"));
    let single = key(root.path(), SCHEMA, CORE).0;
    write(root.path(), first, "first");
    write(root.path(), second, "last");
    assert_ne!(single, key(root.path(), SCHEMA, CORE).0);
}

#[test]
fn selection_ownership_semantics_invalidate_the_archive_without_schema_changes() {
    const PATH: &str = "crates/verum_vbc/src/codegen/select.rs";
    const SOURCE: &str = include_str!("../../verum_vbc/src/codegen/select.rs");
    let root = producer_fixture();
    let owned = "let owned = Self::future_is_owned(inner);";
    assert_eq!(SOURCE.matches(owned).count(), 1);
    write(root.path(), PATH, SOURCE.replace(owned, "let owned = false;"));
    let before = key(root.path(), SCHEMA, CORE).0;
    write(root.path(), PATH, SOURCE);
    let (after, dependencies) = key(root.path(), SCHEMA, CORE);
    assert_ne!(before, after, "selection ownership changes the baked program");
    assert_eq!(dependencies.iter().filter(|path| **path == root.path().join(PATH)).count(), 1);
}

#[test]
fn missing_parser_input_is_tracked_and_differs_from_an_empty_file() {
    let root = producer_fixture();
    let (missing, dependencies) = key(root.path(), SCHEMA, CORE);
    assert!(dependencies.contains(&root.path().join("crates/verum_fast_parser/src")));
    assert!(dependencies.iter().all(|path| path.exists()));
    write(root.path(), PARSER_DECLARATIONS, b"");
    assert_ne!(missing, key(root.path(), SCHEMA, CORE).0);
    fs::remove_file(root.path().join(PARSER_DECLARATIONS)).unwrap();
    assert_eq!(missing, key(root.path(), SCHEMA, CORE).0);
}

#[test]
fn parser_manifest_changes_invalidate_the_archive() {
    let root = producer_fixture();
    let package = fs::read_to_string(root.path().join(PARSER_MANIFEST)).unwrap();
    write(
        root.path(),
        PARSER_MANIFEST,
        format!("{package}[features]\nparser-policy = []\n"),
    );
    let before = key(root.path(), SCHEMA, CORE).0;
    write(
        root.path(),
        PARSER_MANIFEST,
        format!("{package}[features]\nparser-policy = [\"checked\"]\n"),
    );
    assert_ne!(before, key(root.path(), SCHEMA, CORE).0);
}

#[test]
fn wire_schema_and_core_contents_remain_independent_inputs() {
    let root = producer_fixture();
    let before = key(root.path(), SCHEMA, CORE).0;
    assert_ne!(before, key(root.path(), "next-wire-schema", CORE).0);
    assert_ne!(
        before,
        key(
            root.path(),
            SCHEMA,
            &[("mod.vr", b"public type Flag is On;")]
        )
        .0
    );
    assert_ne!(
        before,
        key(root.path(), SCHEMA, &[("other.vr", CORE[0].1)]).0
    );
}

#[test]
fn producer_closure_covers_every_fast_parser_source_and_reports_each_once() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let (_, dependencies) = key(root, SCHEMA, CORE);
    for dependency in &dependencies {
        assert!(dependency.exists(), "obsolete producer input keeps Cargo dirty: {}", dependency.display());
    }
    let reported: Set<_> = dependencies.iter().collect();
    assert_eq!(
        reported.len(),
        dependencies.len(),
        "duplicate producer paths"
    );
    let mut expected = Set::new();
    expected.insert(root.join(PARSER_MANIFEST));
    let mut pending = List::from_iter([root.join("crates/verum_fast_parser/src")]);
    while let Some(directory) = pending.pop() {
        for entry in fs::read_dir(directory).unwrap() {
            let entry = entry.unwrap();
            if entry.file_type().unwrap().is_dir() {
                pending.push(entry.path());
            } else if entry
                .path()
                .extension()
                .is_some_and(|extension| extension == "rs")
            {
                expected.insert(entry.path());
            }
        }
    }
    let parser_paths: Set<_> = dependencies
        .into_iter()
        .filter(|path| path.starts_with(root.join("crates/verum_fast_parser")))
        .collect();
    assert!(expected.iter().all(|path| parser_paths.contains(path)),
        "new parser files must join the producer closure");
}

struct OwnedChild(Child);

impl Drop for OwnedChild {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// The fixture always models the nested compiler, including when the
/// integration test itself is built with the external archive feature.
fn bootstrap_build() {
    // Keep libtest's single-threaded prefix off Cargo directive lines.
    println!();
    if cfg!(feature = "stdlib-sidecar") {
        build_script::build(false);
    } else {
        build_script::main();
    }
}

#[test]
fn no_auto_still_reports_parser_dependencies_without_refreshing() {
    const CHILD: &str = "VERUM_CACHE_IDENTITY_CHILD";
    if let Ok(mode) = std::env::var(CHILD) {
        if mode == "sidecar" {
            build_script::build(true);
        } else {
            bootstrap_build();
        }
        return;
    }
    // Exercise the actual build-script entry point in an isolated process.
    // An empty PATH also makes an accidental nested Cargo invocation fail
    // instead of allowing this control to bake or touch another target.
    for (flag, value, mode) in [
        ("VERUM_NO_AUTO_PRECOMPILE", "1", "bootstrap"),
        ("VERUM_NO_AUTO_PRECOMPILE", "0", "bootstrap"),
        ("DOCS_RS", "1", "bootstrap"),
        ("VERUM_NO_AUTO_PRECOMPILE", "1", "sidecar"),
    ] {
        let root = producer_fixture();
        let output = root.path().join("out");
        let target = root.path().join("target");
        let manifest = root.path().join("crates/verum_compiler");
        fs::create_dir_all(&output).unwrap();
        fs::create_dir_all(&manifest).unwrap();
        write(root.path(), "core/mod.vr", CORE[0].1);
        write(root.path(), PARSER_DECLARATIONS, PARSER_SOURCE);
        let stdout = root.path().join("stdout.log");
        let stderr = root.path().join("stderr.log");
        let child = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "no_auto_still_reports_parser_dependencies_without_refreshing",
                "--nocapture",
            ])
            .env_remove("VERUM_NO_AUTO_PRECOMPILE")
            .env_remove("DOCS_RS")
            .env_remove("VERUM_ALLOW_STALE_STDLIB")
            .env_remove("VERUM_STDLIB_SEED_DIR")
            .env(flag, value)
            .env(CHILD, mode)
            .env("TARGET", env!("VERUM_BAKE_TARGET"))
            .env("PATH", root.path().join("no-executables"))
            .env("OUT_DIR", &output)
            .env("CARGO_MANIFEST_DIR", &manifest)
            .env("CARGO_TARGET_DIR", &target)
            .current_dir(root.path())
            .stdout(Stdio::from(fs::File::create(&stdout).unwrap()))
            .stderr(Stdio::from(fs::File::create(&stderr).unwrap()))
            .spawn()
            .unwrap();
        let mut child = OwnedChild(child);
        let deadline = Instant::now() + Duration::from_secs(10);
        let status = loop {
            if let Some(status) = child.0.try_wait().unwrap() {
                break status;
            }
            assert!(
                Instant::now() < deadline,
                "build-script probe exceeded ten seconds"
            );
            std::thread::sleep(Duration::from_millis(10));
        };
        let stdout: Text = fs::read_to_string(stdout).unwrap().into();
        let stderr: Text = fs::read_to_string(stderr).unwrap().into();
        if mode == "sidecar" {
            assert!(!status.success());
            assert!(stderr.contains("stdlib-sidecar requires a matching verified bake"), "{stderr}");
            assert!(!output.join("stdlib_runtime.vbca").exists());
            continue;
        }
        assert!(
            status.success(),
            "{flag}={value}: {status}; {stdout}; {stderr}"
        );
        let dependency = format!(
            "cargo:rerun-if-changed={}",
            root.path().join(PARSER_DECLARATIONS).display()
        );
        assert!(
            stdout
                .lines()
                .iter()
                .any(|line| line.as_str() == dependency.as_str()),
            "{flag}={value}: {stdout}"
        );
        for policy in [
            "VERUM_NO_AUTO_PRECOMPILE",
            "DOCS_RS",
            "VERUM_PRECOMPILE_THREADS",
            "VERUM_STDLIB_SEED_DIR",
        ] {
            let dependency = format!("cargo:rerun-if-env-changed={policy}");
            assert!(stdout.lines().iter().any(|line| line.as_str() == dependency),
                "{flag}={value}: {stdout}");
        }
        let publication = format!(
            "cargo:rerun-if-changed={}",
            target.join("precompiled-stdlib").display()
        );
        assert!(
            stdout
                .lines()
                .iter()
                .any(|line| line.as_str() == publication.as_str())
        );
        assert!(!stdout.contains("Refreshing stdlib precompile"));
        assert!(!stdout.contains("Stdlib precompile cache HIT"));
        assert_eq!(fs::read_dir(&target).unwrap().count(), 1);
        assert_eq!(fs::read_dir(target.join("precompiled-stdlib")).unwrap().count(), 0,
            "disabled precompile may establish the watched directory, but must not bake or publish artifacts");
        assert!(output.join("stdlib_runtime.vbca").is_file());
        assert_eq!(
            fs::metadata(output.join("stdlib_runtime.vbca"))
                .unwrap()
                .len(),
            0
        );
    }
}

/// Cargo must observe flag-only changes. The archive bytes below are deliberate
/// sentinels: this verifies successful cache-hit/disabled policy selection, not
/// archive validity or a successful bake. The real build script runs in a child
/// of a dependency-free Cargo fixture; its empty PATH forbids a nested baker.
#[test]
fn cargo_rechecks_auto_precompile_policy_on_environment_changes() {
    const CHILD: &str = "VERUM_CACHE_POLICY_CHILD";
    if std::env::var_os(CHILD).is_some() {
        bootstrap_build();
        return;
    }
    let root = producer_fixture();
    let manifest = root.path().join("crates/verum_compiler/Cargo.toml");
    let target = root.path().join("target");
    write(root.path(), "core/mod.vr", CORE[0].1);
    write(root.path(), PARSER_DECLARATIONS, PARSER_SOURCE);
    write(root.path(), "crates/verum_ast/src/visitor.rs", b"// fixture AST traversal");
    write(root.path(), "crates/verum_vbc/src/codegen/mod.rs", b"// fixture lowering");
    write(root.path(), "crates/verum_compiler/Cargo.toml", b"[package]\nname = \"verum_compiler\"\nversion = \"0.0.0\"\nedition = \"2024\"\n[workspace]\n");
    write(
        root.path(),
        "crates/verum_compiler/Cargo.lock",
        b"version = 4\n\n[[package]]\nname = \"verum_compiler\"\nversion = \"0.0.0\"\n",
    );
    write(
        root.path(),
        "crates/verum_compiler/src/lib.rs",
        b"pub const PROBE: bool = true;\n",
    );
    // Only the wrapper is synthetic. It delegates to the already compiled
    // production entry point and forwards its exact Cargo dependency output.
    let wrapper = format!(
        r#"
use std::io::Write;
fn main() {{
    let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
    let output = std::process::Command::new({exe:?})
        .args(["--exact", "cargo_rechecks_auto_precompile_policy_on_environment_changes", "--nocapture"])
        // The bootstrap compiler is an embedded build nested below a
        // sidecar parent. The inherited environment describes the parent.
        .env("CARGO_FEATURE_STDLIB_SIDECAR", "1")
        .env("VERUM_CACHE_POLICY_CHILD", "1")
        .env("PATH", {empty_path:?})
        .output().expect("run actual build script");
    let mut counter = std::fs::OpenOptions::new().create(true).append(true)
        .open(out.join("policy-invocations.log")).unwrap();
    counter.write_all(b"run\n").unwrap();
    std::fs::write(out.join("policy-last.stdout"), &output.stdout).unwrap();
    std::fs::write(out.join("policy-last.stderr"), &output.stderr).unwrap();
    print!("{{}}", String::from_utf8_lossy(&output.stdout));
    eprint!("{{}}", String::from_utf8_lossy(&output.stderr));
    assert!(output.status.success(), "production build-script child failed");
}}
"#,
        exe = std::env::current_exe().unwrap(),
        empty_path = root.path().join("no-executables")
    );
    write(root.path(), "crates/verum_compiler/build.rs", wrapper);
    let expected_key = key(root.path(), build_script::PRECOMPILE_SCHEMA_VERSION, CORE).0;
    let cache = target.join("precompiled-stdlib");
    fs::create_dir_all(&cache).unwrap();
    for artifact in [
        "runtime.vbca",
        "runtime.core_metadata",
        "runtime.symbol_graph",
    ] {
        fs::write(
            cache.join(artifact),
            b"policy-control sentinel; not an archive",
        )
        .unwrap();
    }
    let producer = stdlib_cache::producer_hasher(root.path(), build_script::PRECOMPILE_SCHEMA_VERSION, |_| {})
        .expect("valid producer fixture").finalize().to_hex();
    let inputs = bake_receipt::Inputs {
        producer: producer.as_str(),
        target: env!("VERUM_BAKE_TARGET"),
        source: bake_receipt::source_digests(CORE.iter().copied()),
    };
    inputs.record(&cache.join("runtime.vbca"), blake3::hash(b"policy-control sentinel; not an archive")).unwrap();
    fs::write(
        cache.join("runtime.vbca.checksum"),
        expected_key.to_hex().as_str(),
    )
    .unwrap();
    fs::write(
        cache.join("runtime.vbca.schema"),
        build_script::PRECOMPILE_SCHEMA_VERSION,
    )
    .unwrap();
    let evidence = std::env::var_os("VERUM_CACHE_POLICY_EVIDENCE_DIR").map(PathBuf::from);
    if let Some(directory) = &evidence {
        fs::create_dir(directory).expect("policy evidence directory must be new");
    }
    #[derive(Clone, Copy, PartialEq)]
    enum CacheState { Present, Absent, WithoutChecksum, WithoutReceipt }
    let cache_files: List<_> = fs::read_dir(&cache).unwrap().map(|entry| {
        let entry = entry.unwrap();
        (entry.file_name(), fs::read(entry.path()).unwrap())
    }).collect();
    let mut states = List::from_iter([(None, None, CacheState::Present)]);
    for flag in ["VERUM_NO_AUTO_PRECOMPILE", "DOCS_RS"] {
        states.extend([
            (Some(flag), Some("1"), CacheState::Present),
            (Some(flag), Some("0"), CacheState::Present),
            (None, None, CacheState::Present),
        ]);
    }
    // Keep the environment fixed while cache membership changes. A disabled
    // bake must stay fresh with no cache, yet notice publication and removal.
    for state in [CacheState::Absent, CacheState::Present,
        CacheState::WithoutChecksum, CacheState::Present,
        CacheState::WithoutReceipt, CacheState::Present] {
        states.push((Some("VERUM_NO_AUTO_PRECOMPILE"), Some("1"), state));
    }
    let mut expected_runs = 0usize;
    let mut last_out = None;
    let mut previous_cache = CacheState::Present;
    for (step, (flag, value, cache_state)) in states.into_iter().enumerate() {
        if cache_state != previous_cache {
            if cache.exists() { fs::remove_dir_all(&cache).unwrap(); }
            if cache_state != CacheState::Absent {
                fs::create_dir_all(&cache).unwrap();
                for (name, bytes) in &cache_files { fs::write(cache.join(name), bytes).unwrap(); }
                match cache_state {
                    CacheState::WithoutChecksum => fs::remove_file(cache.join("runtime.vbca.checksum")).unwrap(),
                    CacheState::WithoutReceipt => fs::remove_file(bake_receipt::path(&cache.join("runtime.vbca"))).unwrap(),
                    _ => {},
                }
            }
            previous_cache = cache_state;
        }
        // Repeat every state without changing source, output paths or flags.
        // Creating the missing publication directory happens after Cargo's
        // build-start timestamp, so Cargo conservatively rechecks it once.
        // That initialization must settle; a missing-file dependency would
        // instead rerun forever. Existing directories settle on the first run.
        expected_runs += 1;
        let repeats = if cache_state == CacheState::Absent { 3 } else { 2 };
        for repeat in 0..repeats {
            if cache_state == CacheState::Absent && repeat == 1 { expected_runs += 1; }
            let label = format!("{step:02}-{repeat}-{}", flag.unwrap_or("automatic"));
            let stdout_path = root.path().join(format!("{label}.stdout"));
            let stderr_path = root.path().join(format!("{label}.stderr"));
            let mut command = Command::new(env!("CARGO"));
            command
                .args([
                    "build",
                    "--offline",
                    "--locked",
                    "--message-format=json",
                    "-vv",
                ])
                .arg("--manifest-path")
                .arg(&manifest)
                .arg("--target-dir")
                .arg(&target)
                // The production script gives this absolute environment
                // value precedence over OUT_DIR when locating its cache.
                .env("CARGO_TARGET_DIR", &target)
                .env("CARGO_BUILD_JOBS", "1")
                .env_remove("CARGO_MAKEFLAGS")
                .env_remove("MAKEFLAGS")
                .current_dir(manifest.parent().unwrap())
                .env_remove("VERUM_NO_AUTO_PRECOMPILE")
                .env_remove("DOCS_RS")
                .env_remove("VERUM_ALLOW_STALE_STDLIB")
                .env_remove("VERUM_STDLIB_SEED_DIR")
                .env("CARGO_LOG", "cargo::core::compiler::fingerprint=trace")
                .stdout(Stdio::from(fs::File::create(&stdout_path).unwrap()))
                .stderr(Stdio::from(fs::File::create(&stderr_path).unwrap()));
            if let (Some(flag), Some(value)) = (flag, value) {
                command.env(flag, value);
            }
            let mut child = OwnedChild(command.spawn().unwrap());
            // Only the first invocation compiles and launches a fresh wrapper
            // executable. Leave room for cold executable startup on busy hosts.
            // Every subsequent cache transition retains the short watchdog.
            let seconds = if step == 0 && repeat == 0 { 420 } else { 45 };
            let deadline = Instant::now() + Duration::from_secs(seconds);
            let status = loop {
                if let Some(status) = child.0.try_wait().unwrap() {
                    break status;
                }
                assert!(
                    Instant::now() < deadline,
                    "{label}: Cargo policy control exceeded {seconds} seconds"
                );
                std::thread::sleep(Duration::from_millis(10));
            };
            let stdout: Text = fs::read_to_string(&stdout_path).unwrap().into();
            let stderr: Text = fs::read_to_string(&stderr_path).unwrap().into();
            if let Some(directory) = &evidence {
                fs::copy(&stdout_path, directory.join(format!("{label}.stdout"))).unwrap();
                fs::copy(&stderr_path, directory.join(format!("{label}.stderr"))).unwrap();
            }
            assert!(status.success(), "{label}: {status}; {stdout}; {stderr}");
            for line in stdout.lines() {
                if let Ok(message) = serde_json::from_str::<serde_json::Value>(line.as_str())
                    && message["reason"] == "build-script-executed"
                {
                    last_out = Some(PathBuf::from(
                        message["out_dir"].as_str().expect("script output path"),
                    ));
                }
            }
            let output = last_out
                .as_ref()
                .expect("Cargo reported actual build-script execution");
            let runs = fs::read_to_string(output.join("policy-invocations.log"))
                .unwrap()
                .lines()
                .count();
            let policy: Text = fs::read_to_string(output.join("policy-last.stdout"))
                .unwrap()
                .into();
            if let Some(directory) = &evidence {
                fs::write(directory.join(format!("{label}.build-script.stdout")), policy.as_bytes()).unwrap();
            }
            assert_eq!(
                runs, expected_runs,
                "{label}: expected changed inputs to rerun once and identical state to stay fresh; {stderr}"
            );
            assert_eq!(
                policy.contains("Stdlib precompile cache HIT"),
                flag.is_none(),
                "{label}: {policy}"
            );
            assert!(
                !policy.contains("Refreshing stdlib precompile"),
                "sentinel cache must prevent baking: {policy}"
            );
            assert_eq!(
                expected_key,
                key(root.path(), build_script::PRECOMPILE_SCHEMA_VERSION, CORE).0,
                "the source/checksum inputs must stay unchanged across environment transitions"
            );
            if cache_state == CacheState::Present {
                assert_eq!(fs::read_to_string(cache.join("runtime.vbca.checksum")).unwrap(), expected_key.to_hex().as_str());
                assert_eq!(fs::read(cache.join("runtime.vbca")).unwrap(), b"policy-control sentinel; not an archive");
            }
            assert_eq!(policy.contains("Source-only stdlib bootstrap"), cache_state != CacheState::Present, "{label}: {policy}");
            assert!(
                !target.join("precompile-bootstrap").exists(),
                "no nested baker target may be created"
            );
            let private_raw = output.join("stdlib_runtime.core_metadata");
            let private_zst = output.join("stdlib_runtime.core_metadata.zst");
            let packed = fs::read(&private_zst).unwrap();
            let embedded = if cache_state == CacheState::Present {
                assert_eq!(
                    zstd::decode_all(packed.as_slice()).unwrap(),
                    fs::read(cache.join("runtime.core_metadata")).unwrap(),
                    "{label}: embedded declarations must match the verified sidecar"
                );
                assert!(!private_raw.exists(), "{label}: duplicate raw copy");
                private_zst
            } else {
                assert!(packed.is_empty(), "{label}: stale compressed metadata");
                assert!(fs::read(&private_raw).unwrap().is_empty());
                private_raw
            };
            let selection = format!(
                "cargo:rustc-env=STDLIB_RUNTIME_CORE_METADATA_PATH={}", embedded.display()
            );
            assert!(policy.as_str().lines().any(|line| line == selection),
                "{label}: wrong metadata selected for embedding");
            for (private, cached) in [
                ("stdlib_runtime.vbca", "runtime.vbca"),
                ("stdlib_runtime.symbol_graph", "runtime.symbol_graph"),
            ] {
                if cache_state == CacheState::Present {
                    assert_eq!(fs::read(output.join(private)).unwrap(), fs::read(cache.join(cached)).unwrap());
                } else {
                    assert!(fs::read(output.join(private)).unwrap().is_empty(), "stale {private} survived");
                }
            }
            eprintln!(
                "policy control {label}: runs={runs}, automatic={}",
                flag.is_none()
            );
        }
    }

    let output = last_out.unwrap();
    let build = |bootstrap: bool, allow_stale: bool| {
        let mut command = Command::new(std::env::current_exe().unwrap());
        command.args(["--exact", "cargo_rechecks_auto_precompile_policy_on_environment_changes", "--nocapture"])
            .env(CHILD, "1").env_remove("VERUM_NO_AUTO_PRECOMPILE")
            .env_remove("DOCS_RS").env_remove("VERUM_ALLOW_STALE_STDLIB")
            .env_remove("VERUM_STDLIB_SEED_DIR")
            .env("TARGET", env!("VERUM_BAKE_TARGET"))
            .env("CARGO_MANIFEST_DIR", manifest.parent().unwrap()).env("CARGO_TARGET_DIR", &target)
            .env("OUT_DIR", &output).env("PATH", root.path().join("no-executables"))
            .current_dir(root.path());
        if bootstrap { command.env("VERUM_NO_AUTO_PRECOMPILE", "1"); }
        if allow_stale { command.env("VERUM_ALLOW_STALE_STDLIB", "1"); }
        command.output().unwrap()
    };
    // Keep the previous receipt and all three payloads intact. A changed
    // producer requires a new bake, even with a matching source tree.
    write(root.path(), PARSER_DECLARATIONS, b"// changed producer");
    let schema = cache.join("runtime.vbca.schema");
    fs::write(&schema, "v115-closed-receiver-exchanges").unwrap();
    let old = build(false, true);
    let error = String::from_utf8_lossy(&old.stderr);
    assert!(!old.status.success(), "accepted an obsolete bake");
    assert!(error.contains("No previous bake with compatible schema"), "{error}");

    // The explicit development override still permits a matching schema.
    fs::write(schema, build_script::PRECOMPILE_SCHEMA_VERSION).unwrap();
    let current = build(false, true);
    assert!(current.status.success(), "{}", String::from_utf8_lossy(&current.stderr));
    assert!(String::from_utf8_lossy(&current.stdout).contains("Using STALE stdlib"));
    write(root.path(), PARSER_DECLARATIONS, PARSER_SOURCE);

    // A present but unrelated index must force a refresh. With the baker
    // unavailable, the ordinary build must fail before any bytes can be embedded.
    fs::write(cache.join("runtime.core_metadata"), b"another producer's metadata").unwrap();
    let bootstrap = build(true, false);
    assert!(bootstrap.status.success());
    assert!(String::from_utf8(bootstrap.stdout).unwrap().contains("Source-only stdlib bootstrap"));
    for file in [
        "stdlib_runtime.vbca",
        "stdlib_runtime.core_metadata",
        "stdlib_runtime.core_metadata.zst",
        "stdlib_runtime.symbol_graph",
    ] {
        assert!(fs::read(output.join(file)).unwrap().is_empty(), "stale {file} survived");
    }
    assert_eq!(fs::read(cache.join("runtime.core_metadata")).unwrap(), b"another producer's metadata");
    let rejected = build(false, false);
    assert!(!rejected.status.success());
    let failure = String::from_utf8_lossy(&rejected.stderr);
    assert!(failure.contains("verum_stdlib_precompiler invocation failed"), "{failure}");
    let log = String::from_utf8(rejected.stdout).unwrap();
    assert!(log.contains("Refreshing stdlib precompile artefacts"), "{log}");
    assert!(!log.contains("Stdlib precompile cache HIT"), "{log}");
}

#[test]
fn receipt_requires_the_producer_target_and_unambiguous_source_boundaries() {
    let root = tempfile::tempdir().unwrap();
    let archive = root.path().join("runtime.vbca");
    fs::write(&archive, b"archive bytes").unwrap();
    let inputs = |producer, target, merged| {
        let source = if merged {
            bake_receipt::source_digests([("a.vr", b"x\0b.vr\0y".as_slice())])
        } else {
            bake_receipt::source_digests([("a.vr", b"x".as_slice()), ("b.vr", b"y".as_slice())])
        };
        bake_receipt::Inputs {
            source,
            producer,
            target,
        }
    };
    let original = inputs("producer-a", "first-target", false);
    fs::write(archive.with_extension("core_metadata"), b"stable metadata").unwrap();
    fs::write(archive.with_extension("symbol_graph"), b"stable graph").unwrap();
    original.record(&archive, blake3::hash(b"archive bytes")).unwrap();
    original.verify_file(&archive).unwrap();
    let merged = inputs("producer-a", "first-target", true);
    assert_eq!(original.source.sdk, merged.source.sdk);
    let request = original.request();
    original.verify_request(&request).unwrap();
    for (field, mismatch) in [
        ("source", merged),
        ("producer", inputs("producer-b", "first-target", false)),
        ("target", inputs("producer-a", "second-target", false)),
    ] {
        let early = mismatch.verify_request(&request).unwrap_err().to_string();
        assert!(early.contains(&format!("mismatch in {field}")), "{early}");
        let late = mismatch.verify_file(&archive).unwrap_err().to_string();
        assert!(late.contains(&format!("mismatch in {field}")), "{late}");
    }
    for malformed in [request.trim_end(), &format!("{request}extra\n"), ""] {
        assert!(original.verify_request(malformed).is_err());
    }
    fs::write(&archive, b"different archive").unwrap();
    let error = original.verify_file(&archive).unwrap_err().to_string();
    assert!(error.contains("mismatch in archive"), "{error}");
}

#[test]
fn publication_excludes_other_writers_and_releases_the_lock_on_failure() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join(".bake.lock");
    fs::write(&path, "abandoned marker").unwrap();
    let owner = build_script::acquire_bake_lock(&path);
    let waiter = fs::OpenOptions::new().read(true).write(true).open(&path).unwrap();
    assert!(matches!(waiter.try_lock(), Err(fs::TryLockError::WouldBlock)));
    drop(owner);
    waiter.try_lock().expect("lock must be reusable without deleting the marker");
}

#[test]
fn sidecar_replacement_cannot_pass_cache_or_embedding_verification() {
    let root = tempfile::tempdir().unwrap();
    let source = root.path().join("runtime.vbca");
    let copy = root.path().join("embedded.vbca");
    let producer = blake3::hash(b"producer").to_hex();
    let inputs = bake_receipt::Inputs {
        producer: producer.as_str(),
        target: "target",
        source: bake_receipt::source_digests(CORE.iter().copied()),
    };
    for path in [&source, &copy] {
        fs::write(path, b"bytecode").unwrap();
        fs::write(path.with_extension("core_metadata"), b"metadata").unwrap();
        fs::write(path.with_extension("symbol_graph"), b"graph").unwrap();
    }
    inputs.record(&source, blake3::hash(b"bytecode")).unwrap();
    inputs.verify_copy(&source, &copy).unwrap();
    build_script::verify_previous_copy(&source, &copy, "target").unwrap();
    assert!(build_script::verify_previous_copy(&source, &copy, "another-target").is_err());
    for (ext, valid) in [("core_metadata", b"metadata".as_slice()), ("symbol_graph", b"graph")] {
        for path in [&source, &copy] {
            fs::write(path.with_extension(ext), b"from a different build").unwrap();
            assert!(inputs.verify_copy(&source, path).is_err());
            assert!(build_script::verify_previous_copy(&source, path, "target").is_err());
            fs::write(path.with_extension(ext), b"").unwrap();
            assert!(inputs.verify_copy(&source, path).is_err());
            fs::write(path.with_extension(ext), valid).unwrap();
        }
    }
    let receipt_path = bake_receipt::path(&source);
    let v2 = fs::read_to_string(&receipt_path).unwrap();
    let v1 = v2.split("metadata=").next().unwrap().replace("bake-v2", "bake-v1");
    fs::write(&receipt_path, v1).unwrap();
    assert!(inputs.verify_file(&source).is_err(), "unbound legacy sidecars");
}

#[test]
fn inference_and_admission_source_changes_invalidate_the_producer() {
    let root = producer_fixture();
    for (path, source) in [
        ("crates/verum_types/src/infer/expr.rs", include_str!("../../verum_types/src/infer/expr.rs")),
        ("crates/verum_types/src/unify.rs", include_str!("../../verum_types/src/unify.rs")),
        ("crates/verum_types/src/infer/source_declarations.rs", include_str!("../../verum_types/src/infer/source_declarations.rs")),
    ] {
        write(root.path(), path, source);
        let original = key(root.path(), SCHEMA, CORE).0;
        write(root.path(), path, format!("{source}\nconst PRODUCER_IDENTITY_CONTROL: bool = true;\n"));
        assert_ne!(original, key(root.path(), SCHEMA, CORE).0, "actual source not tracked: {path}");
    }
}

fn edit_document(root: &Path, path: &str, edit: impl FnOnce(&mut toml::Value)) {
    let mut document = toml::from_str(&fs::read_to_string(root.join(path)).unwrap()).unwrap();
    edit(&mut document);
    write(root, path, toml::to_string(&document).unwrap());
}

fn fixture_package(root: &Path, name: &str, directory: &str) {
    let package = format!("[package]\nname = \"{name}\"\nversion = \"0.0.0\"\nedition = \"2024\"\n");
    write(root, &format!("{directory}/Cargo.toml"), &package);
    write(root, &format!("{directory}/src/lib.rs"), "pub fn original() {}\n");
    let document: toml::Value = toml::from_str(&package).unwrap();
    edit_document(root, "Cargo.lock", |lock| {
        lock["package"].as_array_mut().unwrap().push(document["package"].clone());
    });
}

fn fixture_lock_edge(root: &Path, source: &str, dependency: &str) {
    edit_document(root, "Cargo.lock", |lock| {
        let package = lock["package"].as_array_mut().unwrap().iter_mut()
            .find(|package| package["name"].as_str() == Some(source)).unwrap();
        package.as_table_mut().unwrap().entry("dependencies")
            .or_insert_with(|| toml::Value::Array(Default::default()))
            .as_array_mut().unwrap().push(dependency.into());
    });
}

#[test]
fn local_dependency_branches_track_additions_resources_and_removal() {
    for kind in ["dependencies", "build-dependencies", "target.'cfg(unix)'.dependencies", "workspace"] {
        let root = producer_fixture();
        fixture_package(root.path(), "helper", "crates/helper");
        fixture_lock_edge(root.path(), "verum_types", "helper");
        let manifest_path = "crates/verum_types/Cargo.toml";
        let manifest = fs::read_to_string(root.path().join(manifest_path)).unwrap();
        let before = key(root.path(), SCHEMA, CORE).0;
        if kind == "workspace" {
            let workspace = fs::read_to_string(root.path().join("Cargo.toml")).unwrap();
            write(root.path(), "Cargo.toml", format!("{workspace}\nfixture_alias = {{ path = \"crates/helper\", package = \"helper\" }}\n"));
            write(root.path(), manifest_path, format!("{manifest}\n[dependencies]\nfixture_alias.workspace = true\n"));
        } else if kind == "build-dependencies" {
            write(root.path(), manifest_path,
                format!("{manifest}\n[{kind}]\nfixture_alias = {{ path = \"../helper\", package = \"helper\" }}\n"));
        } else {
            write(root.path(), manifest_path,
                format!("{manifest}\n[features]\ndefault = [\"fixture_alias\"]\n[{kind}]\nfixture_alias = {{ path = \"../helper\", package = \"helper\", optional = true }}\n"));
        }
        let linked = key(root.path(), SCHEMA, CORE).0;
        assert_ne!(before, linked, "dependency addition: {kind}");
        let resource = "crates/helper/data/dispatch.bin";
        write(root.path(), resource, b"first resource");
        let (first, watched) = key(root.path(), SCHEMA, CORE);
        assert_ne!(linked, first, "non-Rust resource addition: {kind}");
        assert!(watched.contains(&root.path().join(resource)));
        assert!(watched.contains(&root.path().join("crates/helper/data")));
        write(root.path(), resource, b"changed resource");
        assert_ne!(first, key(root.path(), SCHEMA, CORE).0);
        fs::remove_file(root.path().join(resource)).unwrap();
        assert_eq!(linked, key(root.path(), SCHEMA, CORE).0);
        // A dev-only edge may remain locked without belonging to the producer.
        write(root.path(), manifest_path,
            format!("{manifest}\n[dev-dependencies]\nhelper = {{ path = \"../helper\" }}\n"));
        let removed = key(root.path(), SCHEMA, CORE).0;
        assert_ne!(linked, removed, "dependency removal: {kind}");
        write(root.path(), "crates/helper/src/lib.rs", "pub fn changed() {}\n");
        assert_eq!(removed, key(root.path(), SCHEMA, CORE).0,
            "dev-only package content cannot rejoin the producer: {kind}");
    }
}

#[test]
fn external_transitive_path_patch_joins_the_local_input_closure() {
    let root = producer_fixture();
    fixture_package(root.path(), "patched", "vendor/patched");
    fixture_package(root.path(), "unused_patch", "vendor/unused");
    let workspace = fs::read_to_string(root.path().join("Cargo.toml")).unwrap();
    write(root.path(), "Cargo.toml", format!("{workspace}\n[patch.crates-io]\nrenamed_patch = {{ path = \"vendor/patched\", package = \"patched\" }}\nunused_patch = {{ path = \"vendor/unused\" }}\n"));
    let package: toml::Value = toml::from_str(&format!(
        "name = \"external\"\nversion = \"1.0.0\"\nsource = \"registry+https://example.invalid/index\"\nchecksum = \"{}\"\ndependencies = [\"patched\"]\n", "0".repeat(64))).unwrap();
    edit_document(root.path(), "Cargo.lock", |lock| {
        lock["package"].as_array_mut().unwrap().push(package);
    });
    fixture_lock_edge(root.path(), "verum_types", "external");
    let manifest = fs::read_to_string(root.path().join("crates/verum_types/Cargo.toml")).unwrap();
    write(root.path(), "crates/verum_types/Cargo.toml", format!("{manifest}\n[dependencies]\nexternal = \"1\"\n"));
    let original = key(root.path(), SCHEMA, CORE).0;
    write(root.path(), "vendor/unused/src/lib.rs", "pub fn unrelated() {}\n");
    assert_eq!(original, key(root.path(), SCHEMA, CORE).0);
    write(root.path(), "vendor/patched/src/lib.rs", "pub fn changed() {}\n");
    assert_ne!(original, key(root.path(), SCHEMA, CORE).0,
        "a patch reached only through an external crate must be tracked");
}

#[test]
fn build_scripts_declared_resources_toolchain_and_configuration_are_inputs() {
    let root = producer_fixture();
    let initial = key(root.path(), SCHEMA, CORE).0;
    write(root.path(), "crates/verum_types/build.rs", "fn main() {}\n");
    let with_build_script = key(root.path(), SCHEMA, CORE).0;
    assert_ne!(initial, with_build_script);
    let path = "crates/verum_types/Cargo.toml";
    let manifest = fs::read_to_string(root.path().join(path)).unwrap();
    write(root.path(), path, format!("{manifest}\n[package.metadata.verum]\nproducer-inputs = [\"../../shared/grammar.bin\"]\n"));
    write(root.path(), "shared/grammar.bin", b"declared shared resource");
    let with_resource = key(root.path(), SCHEMA, CORE).0;
    write(root.path(), "shared/grammar.bin", b"changed shared resource");
    assert_ne!(with_resource, key(root.path(), SCHEMA, CORE).0);
    let original = key(root.path(), SCHEMA, CORE).0;
    write(root.path(), "rust-toolchain.toml", "[toolchain]\nchannel = \"stable\"\n");
    let toolchain = key(root.path(), SCHEMA, CORE).0;
    assert_ne!(original, toolchain);
    write(root.path(), ".cargo/config.toml", "[build]\nrustflags = [\"-Copt-level=2\"]\n");
    assert_ne!(toolchain, key(root.path(), SCHEMA, CORE).0);
}

#[test]
fn unrelated_workspace_ui_and_documentation_do_not_invalidate_the_producer() {
    let root = producer_fixture();
    fixture_package(root.path(), "verum_workbench", "crates/verum_workbench");
    let original = key(root.path(), SCHEMA, CORE).0;
    for path in ["README.md", "docs/guide.md", "crates/verum_workbench/ui/editor.js",
        "crates/verum_workbench/src/lib.rs"] {
        write(root.path(), path, b"unrelated source edit");
        assert_eq!(original, key(root.path(), SCHEMA, CORE).0, "{path}");
    }
}

#[test]
fn incomplete_or_unsupported_inputs_cannot_supply_a_producer_key() {
    for mutation in 0..7 {
        let root = producer_fixture();
        match mutation {
            0 => write(root.path(), "Cargo.toml", "[broken"),
            1 => { fs::remove_file(root.path().join(PARSER_MANIFEST)).unwrap(); },
            2 => write(root.path(), "Cargo.lock", "version = 999\n"),
            3 => write(root.path(), ".cargo/config.toml", "paths = [\"../unchecked\"]\n"),
            4 => {
                let manifest = fs::read_to_string(root.path().join(PARSER_MANIFEST)).unwrap();
                write(root.path(), PARSER_MANIFEST, format!("{manifest}\n[package.metadata.verum]\nproducer-inputs = [\"absent.bin\"]\n"));
            },
            5 => {
                let manifest = fs::read_to_string(root.path().join(PARSER_MANIFEST)).unwrap();
                write(root.path(), PARSER_MANIFEST, format!("{manifest}\n[dependencies]\nunknown_dependency = \"1\"\n"));
            },
            6 => {
                let manifest = fs::read_to_string(root.path().join(PARSER_MANIFEST)).unwrap();
                write(root.path(), PARSER_MANIFEST, format!("{manifest}\n[package.metadata.verum]\nproducer-inputs = [\"../../../outside\"]\n"));
            },
            _ => unreachable!(),
        }
        assert!(stdlib_cache::producer_hasher(root.path(), SCHEMA, |_| {}).is_err(),
            "invalid input case {mutation} produced a cache identity");
    }
}

#[cfg(unix)]
#[test]
fn symlinked_local_inputs_are_refused_instead_of_becoming_unobserved_sources() {
    let root = producer_fixture();
    std::os::unix::fs::symlink(root.path().join("Cargo.lock"),
        root.path().join("crates/verum_types/src/indirect.rs")).unwrap();
    let error = stdlib_cache::producer_hasher(root.path(), SCHEMA, |_| {})
        .expect_err("symlinked producer input");
    assert!(error.to_string().contains("indirect.rs"), "{error}");
}

#[test]
fn inherited_paths_and_versions_use_the_declaring_workspace() {
    let root = producer_fixture();
    fixture_package(root.path(), "nested_member", "vendor/nested/member");
    fixture_package(root.path(), "nested_leaf", "vendor/nested/leaf");
    fixture_lock_edge(root.path(), "verum_types", "nested_member");
    fixture_lock_edge(root.path(), "nested_member", "nested_leaf");
    write(root.path(), "vendor/nested/Cargo.toml", "[workspace]\nmembers = [\"member\", \"leaf\"]\n[workspace.package]\nversion = \"0.0.0\"\n[workspace.dependencies]\nnested_leaf = { path = \"leaf\" }\n");
    write(root.path(), "vendor/nested/member/Cargo.toml", "[package]\nname = \"nested_member\"\nversion.workspace = true\n[dependencies]\nnested_leaf.workspace = true\n");
    let path = "crates/verum_types/Cargo.toml";
    let manifest = fs::read_to_string(root.path().join(path)).unwrap();
    write(root.path(), path, format!("{manifest}\n[dependencies]\nnested_member = {{ path = \"../../vendor/nested/member\" }}\n"));
    let original = key(root.path(), SCHEMA, CORE).0;
    write(root.path(), "vendor/nested/leaf/src/lib.rs", "pub fn changed() {}\n");
    assert_ne!(original, key(root.path(), SCHEMA, CORE).0);
}

#[cfg(unix)]
#[test]
fn a_literal_backslash_in_a_resource_name_is_not_a_directory_separator() {
    let root = producer_fixture();
    let literal = "crates/verum_types/data/shape\\item.bin";
    write(root.path(), literal, b"same resource bytes");
    let one_component = key(root.path(), SCHEMA, CORE).0;
    fs::remove_file(root.path().join(literal)).unwrap();
    write(root.path(), "crates/verum_types/data/shape/item.bin", b"same resource bytes");
    assert_ne!(one_component, key(root.path(), SCHEMA, CORE).0);
}


#[test]
fn parameter_abi_source_changes_invalidate_the_producer() {
    let root = producer_fixture();
    for (path, source) in [
        ("crates/verum_vbc/src/parameter_convention.rs", include_str!("../../verum_vbc/src/parameter_convention.rs")),
        ("crates/verum_vbc/src/format.rs", include_str!("../../verum_vbc/src/format.rs")),
        ("crates/verum_vbc/src/serialize.rs", include_str!("../../verum_vbc/src/serialize.rs")),
        ("crates/verum_vbc/src/deserialize.rs", include_str!("../../verum_vbc/src/deserialize.rs")),
    ] {
        write(root.path(), path, source);
        let original = key(root.path(), SCHEMA, CORE).0;
        write(root.path(), path, format!("{source}\nconst PRODUCER_IDENTITY_CONTROL: bool = true;\n"));
        assert_ne!(original, key(root.path(), SCHEMA, CORE).0, "actual ABI source not tracked: {path}");
    }
}

#[test]
fn crate_tests_benches_examples_docs_and_md_do_not_invalidate_producer() {
    let root = producer_fixture();
    let original = key(root.path(), SCHEMA, CORE).0;
    let non_production = [
        "crates/verum_types/tests/integration_a.rs",
        "crates/verum_types/benches/perf.rs",
        "crates/verum_types/examples/demo.rs",
        "crates/verum_types/fuzz/fuzz_target.rs",
        "crates/verum_types/docs/notes.md",
        "crates/verum_types/README.md",
        "crates/verum_types/.z3-trace",
        "crates/verum_types/.DS_Store",
        "crates/verum_vbc/tests/nested/suite.rs",
    ];
    for rel in non_production {
        write(root.path(), rel, b"// non-production file edit\n");
    }
    let (after, deps) = key(root.path(), SCHEMA, CORE);
    assert_eq!(original, after, "non-production crate files must not invalidate producer");
    for rel in non_production {
        assert!(
            !deps.contains(&root.path().join(rel)),
            "excluded non-production file was still watched: {rel}"
        );
    }
}

#[test]
fn disabled_optional_dependencies_do_not_enter_producer_closure() {
    let root = producer_fixture();
    fixture_package(root.path(), "opt_only", "crates/opt_only");
    fixture_lock_edge(root.path(), "verum_types", "opt_only");
    let manifest_path = "crates/verum_types/Cargo.toml";
    let base_manifest = fs::read_to_string(root.path().join(manifest_path)).unwrap();
    write(
        root.path(),
        manifest_path,
        format!("{base_manifest}\n[features]\nopt = [\"dep:opt_only\"]\n[dependencies]\nopt_only = {{ path = \"../opt_only\", optional = true }}\n"),
    );
    let (disabled_key, disabled_deps) = key(root.path(), SCHEMA, CORE);
    assert!(
        !disabled_deps.iter().any(|p| p.starts_with(root.path().join("crates/opt_only"))),
        "disabled optional dependency must not be watched"
    );
    write(root.path(), "crates/opt_only/src/lib.rs", "pub fn edited() {}\n");
    assert_eq!(
        disabled_key,
        key(root.path(), SCHEMA, CORE).0,
        "editing disabled optional dep must not invalidate producer"
    );

    // Enabling the optional feature brings the crate into the producer closure.
    write(
        root.path(),
        manifest_path,
        format!("{base_manifest}\n[features]\ndefault = [\"opt\"]\nopt = [\"dep:opt_only\"]\n[dependencies]\nopt_only = {{ path = \"../opt_only\", optional = true }}\n"),
    );
    let (enabled_key, enabled_deps) = key(root.path(), SCHEMA, CORE);
    assert_ne!(disabled_key, enabled_key);
    assert!(
        enabled_deps.contains(&root.path().join("crates/opt_only/src/lib.rs")),
        "enabled optional dependency must be watched"
    );
    write(root.path(), "crates/opt_only/src/lib.rs", "pub fn edited_again() {}\n");
    assert_ne!(
        enabled_key,
        key(root.path(), SCHEMA, CORE).0,
        "editing enabled optional dep must invalidate producer"
    );
}

#[test]
fn projected_cargo_manifests_ignore_dev_deps_and_unrelated_lock_entries() {
    let root = producer_fixture();
    fixture_package(root.path(), "unrelated_ui", "crates/unrelated_ui");
    let original = key(root.path(), SCHEMA, CORE).0;

    // Adding [dev-dependencies] and [[test]] to a visited crate must not invalidate.
    let manifest_path = "crates/verum_types/Cargo.toml";
    let base_manifest = fs::read_to_string(root.path().join(manifest_path)).unwrap();
    write(
        root.path(),
        manifest_path,
        format!(
            "{base_manifest}\n[dev-dependencies]\nunrelated_ui = {{ path = \"../unrelated_ui\" }}\n[[test]]\nname = \"smoke\"\npath = \"tests/smoke.rs\"\n"
        ),
    );
    assert_eq!(
        original,
        key(root.path(), SCHEMA, CORE).0,
        "dev-dependencies and [[test]] must not invalidate projected manifest"
    );

    // Adding an unused workspace dependency and bumping an unrelated lock package must not invalidate.
    let ws = fs::read_to_string(root.path().join("Cargo.toml")).unwrap();
    write(
        root.path(),
        "Cargo.toml",
        format!("{ws}\nunrelated_ui = {{ path = \"crates/unrelated_ui\" }}\n"),
    );
    edit_document(root.path(), "Cargo.lock", |lock| {
        for pkg in lock["package"].as_array_mut().unwrap() {
            if pkg["name"].as_str() == Some("unrelated_ui") {
                pkg["version"] = toml::Value::String("9.9.9".to_string());
            }
        }
    });
    assert_eq!(
        original,
        key(root.path(), SCHEMA, CORE).0,
        "unrelated workspace dependency and unvisited Cargo.lock package must not invalidate producer"
    );

    // Negative control: changing a visited package's [profile.release] DOES invalidate.
    let ws2 = fs::read_to_string(root.path().join("Cargo.toml")).unwrap();
    write(root.path(), "Cargo.toml", format!("{ws2}\n[profile.release]\nopt-level = 2\n"));
    assert_ne!(
        original,
        key(root.path(), SCHEMA, CORE).0,
        "changing [profile.release] must invalidate producer"
    );
}

#[test]
fn workspace_producer_closure_excludes_cvc5_llvm_and_non_production_trees() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let (_, dependencies) = key(root, SCHEMA, CORE);
    let file_count = dependencies.iter().filter(|p| p.is_file()).count();
    eprintln!("real workspace producer closure: {} total paths ({} files)", dependencies.len(), file_count);
    for forbidden_prefix in [
        "crates/cvc5-sys",
        "crates/verum_codegen",
        "crates/llvm",
        "crates/verum_smt",
        "crates/verum_verification",
    ] {
        let prefix = root.join(forbidden_prefix);
        assert!(
            !dependencies.iter().any(|p| p.starts_with(&prefix)),
            "producer closure must not depend on {forbidden_prefix}"
        );
    }
    for path in &dependencies {
        let Ok(rel) = path.strip_prefix(root) else { continue };
        let parts: Vec<&str> = rel.components().filter_map(|c| c.as_os_str().to_str()).collect();
        if parts.len() >= 3 && parts[0] == "crates" {
            let top = parts[2];
            assert!(
                !matches!(top, "tests" | "benches" | "examples" | "fuzz" | "docs"),
                "non-production crate tree entered producer closure: {}",
                rel.display()
            );
            if parts.len() == 3 {
                assert!(
                    !top.to_ascii_lowercase().ends_with(".md"),
                    "top-level markdown entered producer closure: {}",
                    rel.display()
                );
            }
        }
    }
    assert!(
        file_count < 2500,
        "expected slim producer closure (<2500 files, down from 11306), got {file_count}"
    );
}

#[test]
fn static_soundness_gate_no_production_include_or_path_escapes_into_excluded_dirs() {
    // Verify that no production Rust source file in the producer closure uses a
    // non-#[cfg(test)] #[path = "..."], include_str!(...), or include_bytes!(...)
    // reaching into tests/, benches/, examples/, fuzz/, docs/, or *.md.
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let (_, dependencies) = key(root, SCHEMA, CORE);
    let excluded_segments = ["tests/", "benches/", "examples/", "fuzz/", "docs/"];
    let mut violations: Vec<String> = Vec::new();
    for path in &dependencies {
        if !path.is_file() || path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let Ok(text) = fs::read_to_string(path) else { continue };
        let lines: Vec<&str> = text.lines().collect();
        let mut cfg_test_depth: usize = 0;
        let mut pending_cfg_test = false;
        let mut brace_depth: usize = 0;
        for (idx, raw) in lines.iter().enumerate() {
            let line = raw.trim();
            if line.starts_with("//") {
                continue;
            }
            if line.starts_with("#[cfg(") && line.contains("test") {
                pending_cfg_test = true;
            }
            let opens = line.bytes().filter(|&b| b == b'{').count();
            let closes = line.bytes().filter(|&b| b == b'}').count();
            if pending_cfg_test && opens > 0 && cfg_test_depth == 0 {
                cfg_test_depth = brace_depth + 1;
                pending_cfg_test = false;
            }
            let in_test = pending_cfg_test || cfg_test_depth > 0;
            if !in_test {
                for marker in ["#[path", "include_str!", "include_bytes!"] {
                    if let Some(pos) = line.find(marker) {
                        let rest = &line[pos..];
                        if let Some(q1) = rest.find('"')
                            && let Some(q2) = rest[q1 + 1..].find('"')
                        {
                            let target = &rest[q1 + 1..q1 + 1 + q2];
                            let bad_dir = excluded_segments.iter().any(|seg| target.contains(seg));
                            let bad_md = target.to_ascii_lowercase().ends_with(".md");
                            if bad_dir || bad_md {
                                violations.push(format!(
                                    "{}:{}: non-test `{marker}` references excluded path `{target}`",
                                    path.strip_prefix(root).unwrap_or(path).display(),
                                    idx + 1,
                                ));
                            }
                        }
                    }
                }
            }
            brace_depth = brace_depth.saturating_add(opens).saturating_sub(closes);
            if cfg_test_depth > 0 && brace_depth < cfg_test_depth {
                cfg_test_depth = 0;
            }
            if pending_cfg_test && line.ends_with(';') {
                pending_cfg_test = false;
            }
        }
    }
    assert!(
        violations.is_empty(),
        "production producer sources reference excluded non-production paths:\n{}",
        violations.join("\n")
    );
}

#[test]
fn seed_reuse_verifies_receipt_and_rejects_tampered_or_opted_out_seeds() {
    use build_script::availability::Counts;

    const CHILD: &str = "VERUM_SEED_REUSE_CHILD";
    if std::env::var_os(CHILD).is_some() {
        bootstrap_build();
        return;
    }

    let root = producer_fixture();
    let manifest = root.path().join("crates/verum_compiler");
    fs::create_dir_all(&manifest).unwrap();
    write(root.path(), "core/mod.vr", CORE[0].1);
    write(root.path(), PARSER_DECLARATIONS, PARSER_SOURCE);
    let source_files = [("mod.vr", CORE[0].1)];
    let target_triple = env!("VERUM_BAKE_TARGET");

    let producer_state = stdlib_cache::producer_hasher(
        root.path(),
        build_script::PRECOMPILE_SCHEMA_VERSION,
        |_| {},
    )
    .unwrap();
    let producer_hex = producer_state.finalize().to_hex();
    let expected_key = stdlib_cache::finish_archive_key(producer_state, source_files);

    let write_valid_seed = |dir: &Path, archive_bytes: &[u8], counts: Option<Counts>| {
        fs::create_dir_all(dir).unwrap();
        let archive = dir.join("runtime.vbca");
        let metadata = archive.with_extension("core_metadata");
        let symbols = archive.with_extension("symbol_graph");
        fs::write(&archive, archive_bytes).unwrap();
        fs::write(&metadata, b"VRMETA2\0seeded-metadata").unwrap();
        fs::write(&symbols, b"seeded-symbol-graph").unwrap();
        bake_receipt::Inputs {
            producer: producer_hex.as_str(),
            target: target_triple,
            source: bake_receipt::source_digests(source_files),
        }
        .record(&archive, blake3::hash(archive_bytes))
        .unwrap();
        if let Some(c) = counts {
            c.stage(&archive, |bytes| *blake3::hash(bytes).as_bytes())
                .unwrap();
        } else {
            let _ = fs::remove_file(build_script::availability::path(&archive));
        }
        fs::write(dir.join("runtime.vbca.checksum"), expected_key.to_hex().as_str()).unwrap();
    };

    // 1. Default workspace seed `<project_root>/target/precompiled-stdlib` seeds
    //    a distinct private `CARGO_TARGET_DIR` without invoking nested Cargo.
    let default_seed = root.path().join("target/precompiled-stdlib");
    write_valid_seed(
        &default_seed,
        b"workspace-seed-archive",
        Some(Counts { operations: 2, modules: 1 }),
    );
    let private_target = root.path().join("private-target");
    let private_out = root.path().join("private-out");
    fs::create_dir_all(&private_out).unwrap();
    let run_child = |target_dir: &Path, out_dir: &Path, seed_env: Option<&str>| {
        let mut cmd = Command::new(std::env::current_exe().unwrap());
        cmd.args([
            "--exact",
            "seed_reuse_verifies_receipt_and_rejects_tampered_or_opted_out_seeds",
            "--nocapture",
        ])
        .env(CHILD, "1")
        .env("TARGET", target_triple)
        .env("PATH", root.path().join("no-executables"))
        .env("OUT_DIR", out_dir)
        .env("CARGO_MANIFEST_DIR", &manifest)
        .env("CARGO_TARGET_DIR", target_dir)
        .env_remove("VERUM_NO_AUTO_PRECOMPILE")
        .env_remove("DOCS_RS")
        .env_remove("VERUM_ALLOW_STALE_STDLIB")
        .env_remove("VERUM_STDLIB_SEED_DIR")
        .current_dir(root.path());
        if let Some(val) = seed_env {
            cmd.env("VERUM_STDLIB_SEED_DIR", val);
        }
        cmd.output().unwrap()
    };

    let output = run_child(&private_target, &private_out, None);
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{stdout}\n{stderr}");
    assert!(stdout.contains("Stdlib precompile seeded from"), "{stdout}");
    assert!(!stdout.contains("Refreshing stdlib precompile"), "{stdout}");
    assert!(
        stdout.contains("unavailable_operations=2 affected_modules=1"),
        "{stdout}"
    );
    // Must NEVER emit cargo:rerun-if-changed for the foreign seed directory.
    let foreign_watch = format!("cargo:rerun-if-changed={}", default_seed.display());
    assert!(
        !stdout.lines().any(|line| line == foreign_watch),
        "must not watch foreign seed dir: {stdout}"
    );
    assert_eq!(
        fs::read(private_out.join("stdlib_runtime.vbca")).unwrap(),
        b"workspace-seed-archive"
    );
    assert_eq!(
        fs::read_to_string(private_target.join("precompiled-stdlib/runtime.vbca.schema")).unwrap(),
        build_script::PRECOMPILE_SCHEMA_VERSION
    );

    // 2. Explicit VERUM_STDLIB_SEED_DIR takes precedence over default seed,
    //    and deletes any stale destination availability summary when the seed has none.
    let explicit_seed = root.path().join("explicit-seed");
    write_valid_seed(&explicit_seed, b"explicit-seed-archive", None);
    let target2 = root.path().join("private-target-2");
    let out2 = root.path().join("private-out-2");
    fs::create_dir_all(target2.join("precompiled-stdlib")).unwrap();
    fs::create_dir_all(&out2).unwrap();
    fs::write(
        target2.join("precompiled-stdlib/runtime.vbca.availability"),
        b"stale-availability",
    )
    .unwrap();
    let output2 = run_child(&target2, &out2, Some(explicit_seed.to_str().unwrap()));
    let stdout2 = String::from_utf8(output2.stdout).unwrap();
    assert!(
        output2.status.success(),
        "{stdout2}\n{}",
        String::from_utf8_lossy(&output2.stderr)
    );
    assert_eq!(
        fs::read(out2.join("stdlib_runtime.vbca")).unwrap(),
        b"explicit-seed-archive"
    );
    assert!(
        stdout2.contains("unavailable_operations=unknown affected_modules=unknown"),
        "{stdout2}"
    );
    assert!(!target2.join("precompiled-stdlib/runtime.vbca.availability").exists());

    // 3. Negative controls: tampered metadata, wrong target, missing sibling,
    //    stale checksum, same-directory canonical skip, and empty-string opt-out
    //    all refuse seeding (empty PATH makes fallback cargo fail visibly).
    let inputs = bake_receipt::Inputs {
        producer: producer_hex.as_str(),
        target: target_triple,
        source: bake_receipt::source_digests(source_files),
    };
    // Same-dir canonical skip
    assert!(build_script::try_seed_from_dir(
        &default_seed,
        &default_seed,
        &default_seed.join("runtime.vbca"),
        &default_seed.join("runtime.vbca.checksum"),
        expected_key.to_hex().as_str(),
        &inputs,
    ).is_none());

    // Tampered metadata in explicit seed must fail receipt check
    fs::write(explicit_seed.join("runtime.core_metadata"), b"tampered").unwrap();
    let scratch_dest = root.path().join("dest-tampered/precompiled-stdlib");
    fs::create_dir_all(&scratch_dest).unwrap();
    assert!(build_script::try_seed_from_dir(
        &explicit_seed,
        &scratch_dest,
        &scratch_dest.join("runtime.vbca"),
        &scratch_dest.join("runtime.vbca.checksum"),
        expected_key.to_hex().as_str(),
        &inputs,
    ).is_none());
    assert_eq!(fs::read_dir(&scratch_dest).unwrap().count(), 0);

    // Wrong target triple in receipt must fail
    let wrong_target_inputs = bake_receipt::Inputs {
        producer: producer_hex.as_str(),
        target: "other-unknown-target",
        source: bake_receipt::source_digests(source_files),
    };
    assert!(build_script::try_seed_from_dir(
        &default_seed,
        &scratch_dest,
        &scratch_dest.join("runtime.vbca"),
        &scratch_dest.join("runtime.vbca.checksum"),
        expected_key.to_hex().as_str(),
        &wrong_target_inputs,
    ).is_none());

    // Empty VERUM_STDLIB_SEED_DIR="" opts out cleanly (fails to find cargo on empty PATH)
    let optout_target = root.path().join("optout-target");
    let optout_out = root.path().join("optout-out");
    fs::create_dir_all(&optout_out).unwrap();
    let optout = run_child(&optout_target, &optout_out, Some(""));
    assert!(!optout.status.success(), "empty VERUM_STDLIB_SEED_DIR must opt out of seeding");
    assert!(
        String::from_utf8_lossy(&optout.stdout).contains("Refreshing stdlib precompile"),
        "{}",
        String::from_utf8_lossy(&optout.stdout)
    );
}
