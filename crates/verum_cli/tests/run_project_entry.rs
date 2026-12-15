//! Explicit file entry selection across cold and persistent interpreter runs.
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn run(cwd: &Path, home: &Path, file: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_verum"))
        .args(["run", "--tier", "interpret", file])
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
fn explicit_files_select_their_own_main_even_from_a_shared_cache() {
    let root = tempfile::tempdir().unwrap();
    let home = root.path().join("home");
    fs::create_dir(&home).unwrap();
    let dir = project(root.path(), "twofile");
    for (file, header, label) in [
        ("aaa", "", "AAA"),
        ("bbb", "module twofile.showcase.bbb;", "BBB"),
        ("ccc", "", "CCC"),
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
        ("aaa", "AAA", true),
        ("bbb", "BBB", true),
        ("ccc", "CCC", true),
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
    // The cached module contains all three valid entry points. Neither a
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
