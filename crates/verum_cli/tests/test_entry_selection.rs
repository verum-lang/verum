//! Exercise the real test runner. Each panic labels the only body that may run.
use serde_json::Value;
use std::process::Command;
use tempfile::TempDir;
use verum_common::List;

fn suite() -> TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("verum.toml"),
        "[cog]\nname=\"selection\"\nversion=\"0.1.0\"\n[features]\ndefault=[\"enabled\"]\nenabled=[]\n",
    )
    .unwrap();
    std::fs::create_dir(dir.path().join("tests")).unwrap();
    dir
}

fn run(dir: &TempDir, extra: &[&str], success: bool) -> List<Value> {
    run_tier(dir, "--interp", extra, success)
}

fn run_tier(dir: &TempDir, tier: &str, extra: &[&str], success: bool) -> List<Value> {
    let out = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .args([
            "test",
            tier,
            "--test-threads",
            "1",
            "--format",
            "json",
        ])
        .args(extra)
        .env_remove("VERUM_TEST_INTERP_CHILD")
        .env_remove("VERUM_TEST_NO_ISOLATE")
        .output()
        .unwrap();
    assert_eq!(out.status.success(), success, "{out:?}");
    std::str::from_utf8(&out.stdout)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).expect("one JSON object per stdout line"))
        .collect()
}

fn summary(rows: &[Value], passed: usize, failed: usize) {
    let total = passed + failed;
    assert_eq!(rows.len(), total + 2, "{rows:?}");
    assert_eq!(rows[0]["event"], "suite");
    assert_eq!(rows[0]["selected"], total);
    assert_eq!(rows[0]["total"], total);
    assert_eq!(rows[total + 1]["event"], "summary");
    assert_eq!(rows[total + 1]["total"], total);
    assert_eq!(rows[total + 1]["passed"], passed);
    assert_eq!(rows[total + 1]["failed"], failed);
}

#[test]
fn discovery_and_execution_select_the_same_cfg_body() {
    let dir = suite();
    std::fs::write(
        dir.path().join("tests/selection.vr"),
        r#"module selection;
@cfg(feature = "disabled") @test fn target_fn() {}
@cfg(feature = "enabled") @test fn target_fn() { panic("selected test body"); }
@cfg(test) @test fn positive() {}
@cfg(unknown_flag) @test fn unknown() { panic("unknown"); }
@cfg(feature = "disabled") @property fn prop(n: Int) { panic("disabled"); }
@cfg(debug) @property(runs = 1) fn prop(n: Int) {}
fn main() {}
"#,
    )
    .unwrap();
    let list = run(&dir, &["--list"], true);
    assert_eq!(list.len(), 3, "{list:?}");
    assert_eq!(list[0]["name"], "selection::target_fn");
    assert_eq!(list[1]["name"], "selection::positive");
    assert_eq!(list[2]["name"], "selection::prop");
    let rows = run(&dir, &[], false);
    summary(&rows, 2, 1);
    assert_eq!(rows[1]["name"], "selection::target_fn");
    assert_eq!(rows[1]["outcome"], "failed");
    assert!(
        rows[1]["error"]
            .as_str()
            .unwrap()
            .contains("selected test body"),
        "{rows:?}"
    );
    assert_eq!(rows[2]["outcome"], "ok");
    assert_eq!(rows[3]["outcome"], "ok");
}

#[test]
fn disabled_declarations_do_not_become_main_tests() {
    let dir = suite();
    summary(&run(&dir, &[], true), 0, 0);
    std::fs::write(
        dir.path().join("tests/disabled.vr"),
        r#"@cfg(feature = "io") @test fn gated() { panic("unreachable"); }
fn main() { panic("unexpected main"); }
"#,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("tests/header.vr"),
        "@cfg(unknown_flag) module header;\n@test fn hidden() {}\n",
    )
    .unwrap();
    assert!(run(&dir, &["--list"], true).is_empty());
    summary(&run(&dir, &[], true), 0, 0);
    summary(
        &run(&dir, &["--exact", "--filter", "disabled::gated"], true),
        0,
        0,
    );
}

#[test]
fn missing_and_ambiguous_test_bodies_are_compile_errors() {
    let dir = suite();
    for (source, reason) in [
        ("@test @should_panic fn invalid();", "missing source body"),
        (
            "@test fn invalid() {}\n@test fn invalid() { panic(\"second\"); }",
            "ambiguous",
        ),
    ] {
        std::fs::write(
            dir.path().join("tests/invalid.vr"),
            format!("{source}\nfn main() {{}}\n"),
        )
        .unwrap();
        let rows = run(&dir, &[], false);
        summary(&rows, 0, 1);
        assert_eq!(rows[1]["name"], "invalid::invalid");
        assert_eq!(rows[1]["outcome"], "compile-error");
        assert!(
            rows[1]["error"].as_str().unwrap().contains(reason),
            "{rows:?}"
        );
    }
}

#[test]
fn independent_test_files_can_each_own_main_and_private_helpers() {
    let dir = suite();
    std::fs::write(
        dir.path().join("tests/first.vr"),
        "@test fn selected() { assert_eq(value(), 7); }\nfn value() -> Int { 7 }\nfn main() { panic(\"not the test\"); }\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("tests/second.vr"),
        "fn value() -> Int { 11 }\nfn main() { assert_eq(value(), 11); }\n",
    )
    .unwrap();
    for application in [false, true] {
        if application {
            std::fs::create_dir(dir.path().join("src")).unwrap();
            std::fs::write(
                dir.path().join("src/main.vr"),
                "fn main() { panic(\"application main\"); }\n",
            )
            .unwrap();
        }
        let rows = run(&dir, &[], true);
        summary(&rows, 2, 0);
        assert_eq!(rows[1]["name"], "first::selected");
        assert_eq!(rows[2]["name"], "second");
    }
}

#[test]
fn test_without_its_own_main_keeps_application_declarations() {
    let dir = suite();
    std::fs::create_dir(dir.path().join("src")).unwrap();
    std::fs::write(
        dir.path().join("src/main.vr"),
        "fn answer() -> Int { 42 }\nfn main() { panic(\"application main\"); }\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("tests/use_root.vr"),
        "@test fn uses_root() { assert_eq(answer(), 42); }\n",
    )
    .unwrap();
    let rows = run(&dir, &[], true);
    summary(&rows, 1, 0);
    assert_eq!(rows[1]["name"], "use_root::uses_root");
}

#[test]
fn whole_file_uses_its_own_main_and_workers_keep_the_release_selection() {
    let dir = suite();
    std::fs::write(
        dir.path().join("tests/script.vr"),
        "fn script() {}\nfn main() { panic(\"whole file main\"); }\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("tests/worker.vr"),
        "@cfg(debug) @test fn debug_only() { panic(\"debug\"); }\n@cfg(release) @test fn release_only() {}\n",
    )
    .unwrap();
    let rows = run(&dir, &["--release"], false);
    summary(&rows, 1, 1);
    assert_eq!(rows[1]["name"], "script");
    assert_eq!(rows[1]["outcome"], "failed");
    assert!(
        rows[1]["error"]
            .as_str()
            .unwrap()
            .contains("whole file main"),
        "{rows:?}"
    );
    assert_eq!(rows[2]["name"], "worker::release_only");
    assert_eq!(rows[2]["outcome"], "ok");
}

#[test]
fn malformed_cfg_is_a_discovery_error() {
    let dir = suite();
    std::fs::write(
        dir.path().join("tests/bad.vr"),
        "@cfg(1) @test fn rejected() {}\nfn main() {}\n",
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .args(["test", "--interp", "--format", "json"])
        .output()
        .unwrap();
    assert!(!out.status.success(), "{out:?}");
    assert!(
        std::str::from_utf8(&out.stderr)
            .unwrap()
            .contains("invalid @cfg"),
        "{out:?}"
    );
    assert!(out.stdout.is_empty(), "{out:?}");
}

#[test]
fn parameter_rows_select_the_annotated_function_without_a_second_marker() {
    let dir = suite();
    let path = dir.path().join("tests/rows.vr");
    std::fs::write(
        &path,
        r#"
@cfg(feature = "disabled") @test_case(10)
fn unused(n: Int) { panic("disabled"); }
@test_case(7)
@test_case(-8)
fn number(n: Int) { if n < 0 { panic("negative row"); } }
fn main() { panic("unexpected main"); }
"#,
    )
    .unwrap();
    let rows = run(&dir, &[], false);
    summary(&rows, 1, 1);
    assert_eq!(rows[1]["name"], "rows::number[0]");
    assert_eq!(rows[2]["name"], "rows::number[1]");
    assert!(
        rows[2]["error"].as_str().unwrap().contains("negative row"),
        "{rows:?}"
    );
    std::fs::write(
        &path,
        r#"
@cfg(feature = "disabled") @test_case(10)
fn unused(n: Int) { panic("disabled"); }
fn main() { panic("unexpected main"); }
"#,
    )
    .unwrap();
    summary(&run(&dir, &[], true), 0, 0);
}

#[test]
fn malformed_rows_and_syntax_point_into_the_checked_source() {
    for (source, location, message) in [
        (
            "// первая строка\n@test_case(1, value)\nfn row(n: Int, k: Int) {}\n",
            "bad.vr:2:",
            "literal",
        ),
        (
            "// bounds\n@test_case(9223372036854775808)\nfn row(n: Int) {}\n",
            "bad.vr:2:",
            "64-bit",
        ),
        (
            "// bounds\n@test_case(-9223372036854775809)\nfn row(n: Int) {}\n",
            "bad.vr:2:",
            "64-bit",
        ),
        (
            "// строки\n@test_case(1)\nfn row(n: Int, k: Int) {}\n",
            "bad.vr:2:",
            "expected 2",
        ),
        (
            "// первая строка\n@cfg(1) @test fn row() {}\n",
            "bad.vr:2:",
            "invalid @cfg",
        ),
        (
            "// первая строка\n@test fn broken() { let n = ; }\n",
            "bad.vr:2:",
            "error",
        ),
    ] {
        let dir = suite();
        std::fs::write(dir.path().join("tests/bad.vr"), source).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(dir.path())
            .args(["test", "--interp", "--format", "json"])
            .output()
            .unwrap();
        let error = std::str::from_utf8(&out.stderr).unwrap();
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        assert!(
            error.contains(location) && error.contains(message),
            "{error}"
        );
        assert!(
            !error.contains("Span {") && !error.contains("ParseError("),
            "{error}"
        );
    }
}

#[test]
fn interpreter_preserves_source_positions_across_direct_warnings() {
    let dir = suite();
    let source = r#"type Key is { n: Int };
@test
fn mixed() {
    print("🐱й"); let before: Bool = 41;
    let left = Key { n: 1 };
    let right = Key { n: 2 };
    assert(left < right);
    print("ёж"); let after: Bool = 42;
}
"#;
    std::fs::write(dir.path().join("tests/проверка.vr"), source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .args(["test", "--interp", "--test-threads", "1", "--filter", "mixed", "--format", "json"])
        .env("NO_COLOR", "1")
        .output()
        .unwrap();
    assert!(!output.status.success());
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    let event = stdout.lines().map(|line| serde_json::from_str::<Value>(line).unwrap())
        .find(|event| event["event"] == "test").unwrap();
    assert_eq!(event["outcome"], "compile-error");
    for message in [stderr.as_str(), event["error"].as_str().unwrap()] {
        assert!(!message.contains("<file:"), "{message}");
        let locations: List<_> = message.lines()
            .filter_map(|line| line.trim_start().strip_prefix("--> "))
            .map(|location| location.rsplit(['/', '\\']).next().unwrap())
            .collect();
        // Columns count Unicode scalars, including the supplementary character.
        assert_eq!(locations.as_slice(), ["проверка.vr:4:37", "проверка.vr:7:12", "проверка.vr:8:36"], "{message}");
        assert_eq!(message.matches("error<E400>").count(), 2);
        assert_eq!(message.matches("warning<W0506>").count(), 1);
        assert!(message.contains("4 │     print(\"🐱й\"); let before: Bool = 41;"));
        assert!(message.contains("8 │     print(\"ёж\"); let after: Bool = 42;"));
    }
}

#[test]
fn native_selection_preserves_helpers_and_enters_only_the_requested_body() {
    let dir = suite();
    let path = dir.path().join("tests/entry.vr");
    std::fs::write(
        &path,
        r#"module selection;
type Holder is { value: Int };
implement Holder { fn main(&self) -> Int { self.value } }
fn verum_test_entry_0() -> Int { 1 }
fn main() -> Int { 41 }
@cfg(feature = "disabled") fn main() { invalid_disabled_call(); }
@test @ignore fn inactive() { let brace = "{"; invalid_ignored_call(); }
@test fn active() {
    let item = Holder { value: 1 };
    assert_eq(main() + item.main(), 42);
    assert_eq(verum_test_entry_0(), 1);
}
@test @ignore @test_case(5)
fn selected(value: Int) { assert_eq(main() + value, 46); }
"#,
    )
    .unwrap();
    for tier in ["--interp", "--aot"] {
        for (mode, case) in [("--exact", "entry::active"), ("--ignored", "entry::selected[0]")] {
            let rows = run_tier(&dir, tier, &[mode, "--filter", case], true);
            summary(&rows, 1, 0);
            assert_eq!(rows[1]["name"], case);
            assert_eq!(rows[1]["outcome"], "ok");
        }
    }
}

#[test]
fn native_test_does_not_run_the_application_entry_or_mask_real_collisions() {
    let dir = suite();
    std::fs::create_dir(dir.path().join("src")).unwrap();
    std::fs::write(
        dir.path().join("src/main.vr"),
        "fn answer() -> Int { 42 } fn main() { panic(\"wrong entry\"); }",
    )
    .unwrap();
    let path = dir.path().join("tests/entry.vr");
    std::fs::write(&path, "@test fn selected() { assert_eq(answer(), 42); }").unwrap();
    summary(&run_tier(&dir, "--aot", &[], true), 1, 0);
    std::fs::write(&path, "fn main() { assert(true); }").unwrap();
    summary(&run_tier(&dir, "--aot", &[], true), 1, 0);
    std::fs::write(&path, "fn main() {} fn main() {} @test fn selected() {}").unwrap();
    for tier in ["--interp", "--aot"] {
        let rows = run_tier(&dir, tier, &[], false);
        summary(&rows, 0, 1);
        assert_eq!(rows[1]["outcome"], "compile-error");
        assert!(rows[1]["error"].as_str().unwrap().contains("main"), "{rows:?}");
    }
}
