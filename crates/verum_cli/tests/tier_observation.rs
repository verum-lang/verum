//! T6114. Exercise the actual CLI and a fresh home for each scenario.
//! Keep the native invocations in one sequential test.

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

#[path = "../src/commands/diff_tiers/streams.rs"]
mod streams;

#[test]
fn stdout_is_opaque_even_when_it_looks_like_progress() {
    use streams::difference;

    for prefix in [
        "Running ",
        "Binary ",
        "Building ",
        "Compiling ",
        "Finished ",
    ] {
        let left = format!("same\n{prefix}A\n");
        let right = format!("same\n{prefix}B\n");
        assert_eq!(
            difference(left.as_bytes(), right.as_bytes()),
            Some((5 + prefix.len(), 2))
        );
    }
    assert_eq!(difference(b"ok\n", b"ok"), Some((2, 1)));
    assert_eq!(difference(b"ok\r\n", b"ok\n"), Some((2, 1)));
    assert_eq!(difference(b"ok\n", b"ok\n\0"), Some((3, 2)));
    assert_eq!(difference(b"\xff", b"\xfe"), Some((0, 1)));
    assert_eq!(difference(b"\0\xff", b"\0\xff"), None);
}

fn run(root: &Path, args: &[&str]) -> Output {
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(root)
        .env("HOME", &home)
        .env("USERPROFILE", &home)
        .env("XDG_CACHE_HOME", home.join(".cache"))
        .env("NO_COLOR", "1")
        .args(args)
        .output()
        .unwrap()
}

fn judge(root: &Path, entry: &str, exit: i32) -> Value {
    let output = run(root, &["diff-tiers", "--json", entry]);
    assert_eq!(output.status.code(), Some(exit), "{output:?}");
    serde_json::from_slice(&output.stdout).unwrap_or_else(|e| panic!("{e}: {output:?}"))
}

#[test]
fn observed_project_uses_the_manifest_and_keeps_stdout_clean() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Verum.toml"),
        "[cog]\nname = \"tier_probe\"\nversion = \"0.1.0\"\n[codegen]\ntier = \"interpret\"\n",
    )
    .unwrap();
    fs::write(
        root.join("src/main.vr"),
        "fn main() { println(\"Binary project\"); }\n",
    )
    .unwrap();
    let output = run(root, &["run", "--timings", "."]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Binary project\n");
    let detail = std::str::from_utf8(&output.stderr).unwrap();
    assert!(detail.contains("Run route ProjectInterpreter"), "{detail}");
    assert!(detail.contains("through VM execution"), "{detail}");
}

#[test]
fn real_tiers_require_two_successes_and_keep_the_native_fast_path() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // A parser rejection on both sides used to count as agreement.
    fs::write(root.join("bad.vr"), "fn main() { let x = ; }\n").unwrap();
    let failed = judge(root, "bad.vr", 3);
    assert_eq!(failed["verdict"], "DIVERGENT");
    assert_eq!(failed["reason"], "execution_failed");
    for tier in ["tier0", "tier1"] {
        assert_eq!(failed[tier]["exit"], "101", "{failed}");
        assert!(failed[tier]["stderr"].as_str().unwrap().contains("E041"));
        assert!(failed[tier]["route"].is_null());
    }

    // The frontmatter requests AOT. An explicit interpreter selector wins
    // even after the native script is cached.
    fs::write(
        root.join("entry.vr"),
        "// /// script\n// [profile]\n// tier = 1\n// ///\n\
         println(\"Running user\");\nprintln(\"Binary user\");\n",
    )
    .unwrap();
    let expected = "Running user\nBinary user\n";
    let first = judge(root, "entry.vr", 0);
    assert_eq!(first["verdict"], "identical");
    assert_eq!(first["tier0"]["route"], "interpreter");
    assert_eq!(first["tier1"]["route"], "compiled_aot");
    assert_eq!(first["tier0"]["stdout"], expected);
    assert_eq!(first["tier1"]["stdout"], expected);

    let second = judge(root, "entry.vr", 0);
    assert_eq!(second["tier0"]["route"], "cached_vbc");
    assert_eq!(second["tier1"]["route"], "fast_cached_aot");
    assert_eq!(second["tier0"]["stdout"], expected);
    assert_eq!(second["tier1"]["stdout"], expected);

    for flags in [
        &["run", "--timings", "entry.vr"][..],
        &["run", "--aot", "--timings", "entry.vr"],
    ] {
        let timed = run(root, flags);
        assert!(timed.status.success(), "{timed:?}");
        assert_eq!(timed.stdout, expected.as_bytes());
        let detail = std::str::from_utf8(&timed.stderr).unwrap();
        assert!(detail.contains("Run route FastCachedAot"), "{detail}");
        assert!(detail.contains("before LLVM initialization"), "{detail}");
        assert!(!detail.contains("Compilation Timings"), "{detail}");
    }

    let interp = run(
        root,
        &["run", "--tier", "interpret", "--timings", "entry.vr"],
    );
    assert!(interp.status.success(), "{interp:?}");
    assert_eq!(interp.stdout, expected.as_bytes());
    let detail = std::str::from_utf8(&interp.stderr).unwrap();
    assert!(detail.contains("through VM execution"), "{detail}");
    assert!(!detail.contains("native handoff"), "{detail}");

    fs::write(root.join("nonzero.vr"), "fn main() -> Int { return 9; }\n").unwrap();
    let rejected = judge(root, "nonzero.vr", 3);
    assert_eq!(rejected["reason"], "execution_failed");
    assert_eq!(rejected["tier0"]["exit"], "9");
    assert_eq!(rejected["tier1"]["exit"], "9");
    assert_eq!(rejected["tier0"]["route"], "interpreter");
    assert_eq!(rejected["tier1"]["route"], "compiled_aot");
}
