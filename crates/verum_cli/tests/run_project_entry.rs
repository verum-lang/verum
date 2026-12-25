//! Explicit file entry selection across cold and persistent interpreter runs.
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn run(cwd: &Path, home: &Path, file: &str) -> Output {
    run_with_flags(cwd, home, file, &[])
}

fn run_with_flags(cwd: &Path, home: &Path, file: &str, flags: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_verum"))
        .args(["run", "--tier", "interpret"])
        .args(flags)
        .arg(file)
        .env("HOME", home)
        .env("XDG_CACHE_HOME", home.join(".cache"))
        .current_dir(cwd)
        .output()
        .unwrap()
}

fn project(root: &Path, name: &str) -> std::path::PathBuf {
    let dir = root.join(name);
    fs::create_dir_all(dir.join("showcase")).unwrap();
    fs::write(
        dir.join("verum.toml"),
        format!("[cog]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2026\"\n"),
    )
    .unwrap();
    dir
}

#[test]
fn standalone_main_and_named_file_select_the_same_declared_entry() {
    let root = tempfile::tempdir().unwrap();
    let home = root.path().join("home");
    fs::create_dir(&home).unwrap();
    let source = "unsafe fn gated() {} fn main() { print(\"hello\"); }\n";
    for (index, file) in ["main.vr", "feature.vr"].into_iter().enumerate() {
        // Separate directories keep each entry independent of sibling discovery.
        let cwd = root.path().join(format!("isolated-{index}"));
        fs::create_dir(&cwd).unwrap();
        fs::write(cwd.join(file), source).unwrap();
        for cached in [false, true] {
            let output = run_with_flags(&cwd, &home, file, &["-Z", "safety.unsafe_allowed=true"]);
            assert!(output.status.success(), "{file}: {output:?}");
            assert_eq!(output.stdout, b"hello\n", "{file}: {output:?}");
            let stderr = std::str::from_utf8(&output.stderr).unwrap();
            assert_eq!(stderr.contains("(interpreter)"), !cached, "{file}: {output:?}");
            assert_eq!(stderr.contains("(cached VBC)"), cached, "{file}: {output:?}");
        }
        let denied = run_with_flags(&cwd, &home, file, &["-Z", "safety.unsafe_allowed=false"]);
        assert!(!denied.status.success() && denied.stdout.is_empty(), "{file}: {denied:?}");
        let stderr = std::str::from_utf8(&denied.stderr).unwrap();
        assert!(stderr.contains("unsafe fn gated"), "{file}: {denied:?}");
        assert!(!stderr.contains("(cached VBC)"), "{file}: {denied:?}");
    }
}

#[test]
fn explicit_files_select_their_own_main_even_from_a_shared_cache() {
    let root = tempfile::tempdir().unwrap();
    let home = root.path().join("home");
    fs::create_dir(&home).unwrap();
    let dir = project(root.path(), "twofile");
    for (file, header, label) in [
        ("aaa", "", "AAA"),
        ("bbb", "module twofile.showcase.bbb;", "BBB"),
        ("ccc", "", "CCC"),
        ("main", "", "QUALIFIED"),
    ] {
        fs::write(
            dir.join(format!("showcase/{file}.vr")),
            format!("{header}\nfn main() {{ print(\"I-AM-{label}\"); }}\n"),
        )
        .unwrap();
    }
    for (file, label, cached) in [
        ("bbb", "BBB", false),
        ("aaa", "AAA", false),
        ("ccc", "CCC", false),
        ("main", "QUALIFIED", false),
        ("aaa", "AAA", true),
        ("bbb", "BBB", true),
        ("ccc", "CCC", true),
        ("main", "QUALIFIED", true),
    ] {
        let output = run(&dir, &home, &format!("showcase/{file}.vr"));
        assert!(output.status.success(), "{output:?}");
        let text = std::str::from_utf8(&output.stdout).unwrap().trim();
        assert_eq!(text, format!("I-AM-{label}"), "{output:?}");
        assert_eq!(
            std::str::from_utf8(&output.stderr)
                .unwrap()
                .contains("cached VBC"),
            cached,
            "{output:?}"
        );
    }
    // The cached module contains several valid entry points. Neither a
    // fabricated selected sibling nor a request for anonymous discovery
    // may override the requested source file.
    let aaa = dir.join("showcase/aaa.vr").canonicalize().unwrap();
    let meta = fs::read_dir(home.join(".verum/script-cache"))
        .unwrap()
        .map(|entry| entry.unwrap().path().join("meta.toml"))
        .find(|path| {
            let data: toml::Table = toml::from_str(&fs::read_to_string(path).unwrap()).unwrap();
            data["source_path"].as_str() == aaa.to_str()
        })
        .expect("aaa cache entry");
    let clean = fs::read_to_string(&meta).unwrap();
    for override_field in [
        r#"entry_point = { Project = "twofile.showcase.bbb.main" }"#,
        r#"entry_point = "Discover""#,
    ] {
        fs::write(&meta, format!("{override_field}\n{clean}")).unwrap();
        let output = run(&dir, &home, "showcase/aaa.vr");
        assert!(output.status.success(), "{output:?}");
        assert!(
            std::str::from_utf8(&output.stderr)
                .unwrap()
                .contains("cached VBC"),
            "{output:?}"
        );
        assert_eq!(
            std::str::from_utf8(&output.stdout).unwrap().trim(),
            "I-AM-AAA"
        );
    }
    let sibling = project(root.path(), "other");
    // The source is byte-identical, but it does not own the first project's
    // compiled declaration or any of that project's sibling initializers.
    fs::copy(dir.join("showcase/aaa.vr"), sibling.join("showcase/aaa.vr")).unwrap();
    let output = run(&sibling, &home, "showcase/aaa.vr");
    assert!(output.status.success(), "{output:?}");
    assert!(
        !std::str::from_utf8(&output.stderr)
            .unwrap()
            .contains("cached VBC"),
        "{output:?}"
    );
}

#[test]
fn an_entry_file_without_main_must_not_run_a_sibling() {
    let root = tempfile::tempdir().unwrap();
    let dir = project(root.path(), "missing");
    fs::write(dir.join("showcase/empty.vr"), "fn helper() {}\n").unwrap();
    fs::write(
        dir.join("showcase/other.vr"),
        "fn main() { print(\"I-AM-STRAY\"); }\n",
    )
    .unwrap();
    let result = run(&dir, root.path(), "showcase/empty.vr");
    assert!(!result.status.success(), "{result:?}");
    assert!(result.stdout.is_empty(), "{result:?}");
    assert!(
        std::str::from_utf8(&result.stderr)
            .unwrap()
            .contains("No main function"),
        "{result:?}"
    );
}

#[cfg(unix)]
#[test]
fn file_aliases_keep_compiler_ownership_on_cold_and_cached_runs() {
    use std::os::unix::fs::symlink;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let home = root.join("home");
    fs::create_dir(&home).unwrap();
    let app = project(root, "aliases");
    let entry = app.join("showcase/target.vr");
    let outside = root.join("external.vr");
    fs::write(&entry, "fn main() { print(\"from project\"); }\n").unwrap();
    fs::write(app.join("showcase/other.vr"), "fn main() { print(\"wrong\"); }\n").unwrap();
    fs::write(&outside, "fn main() { print(\"standalone\"); }\n").unwrap();
    symlink(&entry, root.join("to_project.vr")).unwrap();
    let second = project(root, "invocation");
    symlink(&outside, second.join("showcase/from_project.vr")).unwrap();

    for (file, expected) in [
        ("to_project.vr", "from project"),
        ("invocation/showcase/from_project.vr", "standalone"),
    ] {
        for cached in [false, true] {
            let output = run(root, &home, file);
            assert!(output.status.success(), "{file}: {output:?}");
            assert_eq!(std::str::from_utf8(&output.stdout).unwrap().trim(), expected);
            let diagnostics = std::str::from_utf8(&output.stderr).unwrap();
            assert_eq!(diagnostics.contains("cached VBC"), cached, "{file}: {output:?}");
        }
    }
}

#[test]
fn directory_module_without_a_manifest_keeps_the_requested_main_on_replay() {
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().join("home");
    let root = tmp.path().join("duo");
    fs::create_dir(&home).unwrap();
    fs::create_dir(&root).unwrap();
    fs::write(root.join("mod.vr"), "module duo;\n").unwrap();
    for (file, header, output) in [
        ("first.vr", "module duo.first;", "FIRST"),
        ("second.vr", "module duo.second;", "SECOND"),
        ("third.vr", "", "THIRD"),
    ] {
        fs::write(
            root.join(file),
            format!("{header}\nfn main() {{ print(\"{output}\"); }}\n"),
        )
        .unwrap();
    }
    for cached in [false, true] {
        for (file, expected) in [
            ("first.vr", "FIRST"),
            ("second.vr", "SECOND"),
            ("third.vr", "THIRD"),
        ] {
            let result = run(&root, &home, file);
            assert!(result.status.success(), "{file}: {result:?}");
            assert_eq!(result.stdout, format!("{expected}\n").as_bytes(), "{result:?}");
            let detail = std::str::from_utf8(&result.stderr).unwrap();
            assert_eq!(detail.contains("(cached VBC)"), cached, "{result:?}");
        }
    }
}

#[cfg(unix)]
#[test]
fn a_symlink_is_not_a_root_module_or_an_implicit_package_marker() {
    use std::os::unix::fs::symlink;
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().join("home");
    let root = project(tmp.path(), "links");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir(&home).unwrap();
    let marker = root.join("mod.vr");
    let good = tmp.path().join("good.vr");
    let broken = tmp.path().join("broken.vr");
    fs::write(&good, "module links;\n").unwrap();
    fs::write(&broken, "fn broken(\n").unwrap();
    fs::write(root.join("src/main.vr"), "fn main() { print(\"ran\"); }\n").unwrap();

    let check = |cached: bool| {
        let output = run(&root, &home, "src/main.vr");
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"ran\n", "{output:?}");
        let detail = std::str::from_utf8(&output.stderr).unwrap();
        assert_eq!(detail.contains("(cached VBC)"), cached, "{output:?}");
    };
    check(false);
    symlink(&good, &marker).unwrap();
    check(true);
    fs::remove_file(&marker).unwrap();
    symlink(&broken, &marker).unwrap();
    check(true);
    // A cold compiler must skip the same symlink as the cache lookup.
    let cold_home = tmp.path().join("cold");
    fs::create_dir(&cold_home).unwrap();
    let cold = run(&root, &cold_home, "src/main.vr");
    assert!(cold.status.success(), "{cold:?}");
    assert_eq!(cold.stdout, b"ran\n", "{cold:?}");

    fs::remove_file(&marker).unwrap();
    fs::copy(&broken, &marker).unwrap();
    let rejected = run(&root, &home, "src/main.vr");
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(rejected.stdout.is_empty(), "{rejected:?}");

    let loose = tmp.path().join("loose");
    fs::create_dir(&loose).unwrap();
    fs::write(loose.join("main.vr"), "fn main() { print(\"solo\"); }\n").unwrap();
    fs::copy(&broken, loose.join("sibling.vr")).unwrap();
    symlink(&good, loose.join("mod.vr")).unwrap();
    let standalone = run(&loose, &home, "main.vr");
    assert!(standalone.status.success(), "{standalone:?}");
    assert_eq!(standalone.stdout, b"solo\n", "{standalone:?}");
}

#[test]
fn cached_runs_follow_project_additions_and_nested_package_boundaries() {
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().join("home");
    fs::create_dir(&home).unwrap();
    let root = project(tmp.path(), "growth");
    let nested = root.join("src/nested");
    fs::create_dir_all(&nested).unwrap();
    fs::write(root.join("src/main.vr"), "fn main() { print(\"ran\"); }\n").unwrap();
    fs::write(nested.join("helper.vr"), "fn answer() -> Int { 42 }\n").unwrap();
    let check = |cached: bool, success: bool| {
        let output = run(&root, &home, "src/main.vr");
        assert_eq!(output.status.success(), success, "{output:?}");
        let diagnostics = String::from_utf8_lossy(&output.stderr);
        assert_eq!(diagnostics.contains("(cached VBC)"), cached, "{output:?}");
        if success {
            assert_eq!(output.stdout, b"ran\n", "{output:?}");
        } else {
            assert!(output.stdout.is_empty(), "{output:?}");
        }
    };
    check(false, true);
    check(true, true);
    // The new file is deliberately malformed. The pre-existing files
    // have identical bytes, but the compiler now rejects this project.
    let extra = root.join("src/new.vr");
    fs::write(&extra, "fn broken(\n").unwrap();
    check(false, false);
    fs::remove_file(extra).unwrap();
    check(true, true);
    // An unchanged helper is no longer part of the enclosing package.
    let boundary = nested.join("verum.toml");
    fs::write(&boundary, "[cog]\nname = \"child\"\nversion = \"0.1.0\"\n").unwrap();
    check(false, true);
    fs::write(nested.join("helper.vr"), "fn broken(\n").unwrap();
    check(true, true);
    fs::remove_file(boundary).unwrap();
    check(false, false);
}
