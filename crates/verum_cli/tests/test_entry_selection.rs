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

fn run_tier(
    dir: impl AsRef<std::path::Path>,
    tier: &str,
    extra: &[&str],
    success: bool,
) -> List<Value> {
    let out = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir)
        .args([
            "test",
            tier,
            "--test-threads",
            "1",
            "--format",
            "json",
        ])
        .args(extra)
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
fn interpreter_tests_and_properties_receive_the_compiled_target() {
    let dir = suite();
    // Compare against the compiler's selection without assuming a CPU family.
    let session = verum_compiler::session::Session::new(Default::default());
    let target = session.target_settings().unwrap().capabilities().unwrap();
    let neon = target.has_feature("neon");
    let avx2 = target.has_feature("avx2");
    let atomic32 = target.max_atomic_bits >= 32;
    std::fs::write(
        dir.path().join("tests/features.vr"),
        format!(
            r#"module features;
@test fn selected_cpu() {{
    assert(@intrinsic("target_has_feature", "neon") == {neon});
    assert(!@intrinsic("target_has_feature", "verum-unknown-feature"));
}}
@property(runs = 2) fn selected_target(n: Int) {{
    assert(@intrinsic("target_has_feature", "avx2") == {avx2});
    assert(@intrinsic("target_has_atomic", UInt32) == {atomic32});
    assert(!@intrinsic("target_has_atomic", Text));
}}
"#,
        ),
    )
    .unwrap();
    let rows = run(&dir, &[], true);
    summary(&rows, 2, 0);
    assert_eq!(rows[1]["name"], "features::selected_cpu");
    assert_eq!(rows[2]["name"], "features::selected_target");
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
fn text_rows_pass_the_decoded_literal_payload() {
    let dir = suite();
    std::fs::write(
        dir.path().join("tests/text_rows.vr"),
        r#"
@test_case("", 0)
@test_case("Null", 1)
@test_case("\"inner\"", 2)
@test_case("line\nbreak", 3)
@test_case("""raw\nliteral""", 4)
@test_case("Привет", 5)
fn decoded(input: Text, index: Int) {
    let expected: Text = match index {
        0 => "",
        1 => "Null",
        2 => "\"inner\"",
        3 => "line\nbreak",
        4 => "raw\\nliteral",
        5 => "Привет",
        _ => panic("unknown row"),
    };
    assert_eq(input, expected);
}

@test_case("Null")
fn delimiters_are_not_data(input: Text) {
    assert_eq(input, "\"Null\"");
}
"#,
    )
    .unwrap();
    let rows = run(&dir, &[], false);
    summary(&rows, 6, 1);
    for (index, event) in rows.as_slice()[1..7].iter().enumerate() {
        assert_eq!(event["name"], format!("text_rows::decoded[{index}]"));
        assert_eq!(event["outcome"], "ok", "{event:?}");
    }
    assert_eq!(rows[7]["name"], "text_rows::delimiters_are_not_data[0]");
    assert_eq!(rows[7]["outcome"], "failed");
    assert!(rows[7]["error"].as_str().unwrap().contains("AssertionFailed"));
}

#[test]
fn scalar_rows_reach_the_checked_call_without_overwriting_an_existing_entry() {
    let dir = suite();
    std::fs::write(
        dir.path().join("tests/widths.vr"),
        r#"
fn verum_test_entry_0() -> Int { 17 }

@test_case(255, -128, 3, true, 1.5)
fn limits(b: Byte, s: Int8, u: UInt64, flag: Bool, value: Float64) {
    assert_eq(verum_test_entry_0(), 17);
    assert_eq(b, 255);
    assert_eq(s, -128);
    assert_eq(u, 3);
    assert(flag);
    assert_eq(value, 1.5);
}

@test_case(1)
@test_case(1)
fn repeated(n: Int) { assert_eq(n, 1); }
"#,
    )
    .unwrap();
    let rows = run(&dir, &[], true);
    summary(&rows, 3, 0);
    assert_eq!(rows[1]["name"], "widths::limits[0]");
    assert_eq!(rows[2]["name"], "widths::repeated[0]");
    assert_eq!(rows[3]["name"], "widths::repeated[1]");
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
            "@test_case(\"ok\")\nfn row(s: &Text) {}\n",
            "bad.vr:1:",
            "value parameter",
        ),
        (
            "@test_case(true)\nfn row(s: Text) {}\n",
            "bad.vr:1:",
            "Text literal",
        ),
        (
            "@test_case(256)\nfn row(n: Byte) {}\n",
            "bad.vr:1:",
            "range of Byte",
        ),
        (
            "@test_case(-1)\nfn row(n: UInt64) {}\n",
            "bad.vr:1:",
            "range of UInt64",
        ),
        (
            "@test_case(18446744073709551616u64)\nfn row(n: UInt64) {}\n",
            "bad.vr:1:",
            "does not fit in type",
        ),
        (
            "@test_case(256u8)\nfn row(n: UInt64) {}\n",
            "bad.vr:1:",
            "does not fit in type",
        ),
        (
            "@test_case(1.0e100)\nfn row(x: Float32) {}\n",
            "bad.vr:1:",
            "finite range of Float32",
        ),
        (
            "@test_case(-1.0e100f32)\nfn row(x: Float64) {}\n",
            "bad.vr:1:",
            "finite range of Float32",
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

#[test]
fn selected_rows_preserve_unsigned_width_and_checked_narrow_floats() {
    let dir = suite();
    std::fs::write(
        dir.path().join("tests/unsigned.vr"),
        r#"
@test_case(9223372036854775808_u64, 1.5f32)
fn upper(value: UInt64, small: Float32) {
    assert_eq(value, 9223372036854775808u64);
    assert_eq(small, 1.5f32);
}
@test_case(18446744073709551615u64)
fn maximum(value: UInt64) { assert_eq(value, 18446744073709551615u64); }
"#,
    )
    .unwrap();
    for tier in ["--interp", "--aot"] {
        summary(&run_tier(&dir, tier, &[], true), 2, 0);
    }
}

#[test]
fn only_selected_rows_create_calls_in_both_tiers() {
    let dir = suite();
    std::fs::write(
        dir.path().join("tests/scope.vr"),
        r#"type Cell is { n: Int };

@test
fn good() {}

@test_case(1)
fn bad(x: Cell) {}

@test_case(5)
fn good_row(x: Int) { assert_eq(x, 5); }
"#,
    )
    .unwrap();
    for tier in ["--interp", "--aot"] {
        let rows = run_tier(&dir, tier, &["--filter", "good"], true);
        summary(&rows, 2, 0);
        assert_eq!(rows[1]["name"], "scope::good");
        assert_eq!(rows[2]["name"], "scope::good_row[0]");
        let bad = run_tier(&dir, tier, &["--filter", "bad"], false);
        summary(&bad, 0, 1);
        assert_eq!(bad[1]["name"], "scope::bad[0]");
        assert_eq!(bad[1]["outcome"], "compile-error");
        assert!(bad[1]["error"].as_str().unwrap().contains("Cell"), "{bad:?}");
    }
    let all = run(&dir, &[], false);
    summary(&all, 2, 1);
    assert_eq!(all[2]["name"], "scope::bad[0]");
    assert_eq!(all[2]["outcome"], "compile-error");

    std::fs::write(dir.path().join("tests/second.vr"), "@test fn good() {}").unwrap();
    let rows = run(&dir, &["--filter", "good"], true);
    summary(&rows, 3, 0);
}

#[test]
fn malformed_ignored_rows_fail_listing_and_selection_only() {
    let dir = suite();
    std::fs::write(
        dir.path().join("tests/pins.vr"),
        "@test fn live() {}\n@ignore @test_case(1 + 1) fn held(n: Int) {}",
    )
    .unwrap();
    let rows = run(&dir, &["--filter", "live"], true);
    summary(&rows, 1, 0);
    for args in [
        &["--list"][..],
        &["--ignored", "--filter", "held"],
        &["--exact", "--filter", "pins::held[0]"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(dir.path())
            .args(["test", "--interp", "--format", "json"])
            .args(args)
            .output()
            .unwrap();
        assert!(!output.status.success() && output.stdout.is_empty(), "{output:?}");
        let error = std::str::from_utf8(&output.stderr).unwrap();
        assert!(error.contains("pins.vr:2:") && error.contains("literal"), "{error}");
    }
}

#[test]
fn t7024_only_the_stdlib_package_collects_sibling_core_tests() {
    use std::fs::{create_dir_all, write};

    // Even the pre-fix binary can see only this miniature sibling roster.
    let tree = tempfile::tempdir().unwrap();
    let app = tree.path().join("app");
    let core = tree.path().join("core");
    let sibling = tree.path().join("core-tests");
    let manifest = "[cog]\nname=\"core\"\nversion=\"0.1.0\"\n";
    for file in [
        app.join("tests/member.vr"),
        app.join("core-tests/local.vr"),
        sibling.join("sentinel.vr"),
    ] {
        create_dir_all(file.parent().unwrap()).unwrap();
        write(file, "@test fn selected() {}\nfn main() {}\n").unwrap();
    }
    let list = |dir: &std::path::Path| run_tier(dir, "--interp", &["--list"], true);

    // A matching manifest and module in another directory are insufficient.
    write(app.join("Verum.toml"), manifest).unwrap();
    write(app.join("mod.vr"), "module core;\n").unwrap();
    let names = list(&app);
    assert_eq!(names.len(), 2, "{names:?}");
    assert_eq!(names[0]["name"], "local::selected");
    assert_eq!(names[1]["name"], "member::selected");
    let rows = run_tier(&app, "--interp", &[], true);
    summary(&rows, 2, 0);
    assert_eq!(rows[1]["name"], names[0]["name"]);
    assert_eq!(rows[2]["name"], names[1]["name"]);

    create_dir_all(&core).unwrap();
    write(core.join("verum.toml"), manifest).unwrap();
    assert!(list(&core).is_empty());
    write(core.join("mod.vr"), "module core;\n").unwrap();
    write(core.join("verum.toml"), manifest.replace("core", "other")).unwrap();
    assert!(list(&core).is_empty());
    write(core.join("verum.toml"), manifest).unwrap();
    let names = list(&core);
    assert_eq!(names.len(), 1, "{names:?}");
    assert_eq!(names[0]["name"], "sentinel::selected");
    let rows = run_tier(&core, "--interp", &[], true);
    summary(&rows, 1, 0);
    assert_eq!(rows[1]["name"], names[0]["name"]);
}

#[test]
fn discovery_separates_nested_package_outputs_from_test_sources() {
    let dir = suite();
    let tests = dir.path().join("tests");
    for (package, manifest) in [("upper", "Verum.toml"), ("lower", "verum.toml")] {
        let nested = tests.join(package);
        let output = nested.join("target/debug");
        std::fs::create_dir_all(&output).unwrap();
        std::fs::copy(dir.path().join("verum.toml"), nested.join(manifest)).unwrap();
        std::fs::write(
            output.join("bundle.vr"),
            "# Verum Interpreted Module Bundle\n",
        )
        .unwrap();
        std::fs::write(output.join("old.vr"), "@test fn obsolete() {}").unwrap();
        std::fs::write(nested.join("current.vr"), "@test fn active() {}").unwrap();
    }
    let module = tests.join("target");
    std::fs::create_dir(&module).unwrap();
    std::fs::write(
        module.join("ordinary.vr"),
        "@ignore(\"waiting for a test service\") @test fn deferred() {}",
    )
    .unwrap();

    let rows = run(&dir, &["--list"], true);
    assert_eq!(rows.len(), 3, "{rows:?}");
    for package in ["upper", "lower"] {
        assert!(
            rows.iter()
                .any(|row| row["name"] == format!("{package}/current::active")
                    && row["ignored"] == false),
            "{rows:?}"
        );
    }
    assert!(
        rows.iter()
            .any(|row| row["name"] == "target/ordinary::deferred" && row["ignored"] == true),
        "{rows:?}"
    );

    // A malformed file in the source directory must still fail discovery.
    std::fs::write(tests.join("upper/broken.vr"), "fn broken(").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(dir.path())
        .args(["test", "--list", "--format", "json"])
        .output()
        .unwrap();
    assert!(!output.status.success(), "{output:?}");
    assert!(
        std::str::from_utf8(&output.stderr)
            .unwrap()
            .contains("broken.vr")
    );
}

#[test]
fn conflicting_callable_declarations_report_both_physical_locations_in_both_tiers() {
    let dir = suite();
    std::fs::create_dir(dir.path().join("src")).unwrap();
    std::fs::write(
        dir.path().join("src/main.vr"),
        "fn helper() -> Int { 10 }\nfn main() { panic(\"application main\"); }\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("tests/conflict_test.vr"),
        "// α\n  fn helper() -> Int { 20 }\n@test fn conflicts_with_app_helper() { assert_eq(helper(), 20); }\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("tests/uses_app_test.vr"),
        "@test fn uses_sole_app_helper() { assert_eq(helper(), 10); }\n",
    )
    .unwrap();

    for tier in ["--interp", "--aot"] {
        let rows = run_tier(&dir, tier, &[], false);
        summary(&rows, 1, 1);

        let passing = rows
            .iter()
            .find(|row| row["event"] == "test" && row["name"] == "uses_app_test::uses_sole_app_helper")
            .unwrap_or_else(|| panic!("{tier}: missing passing test row in {rows:?}"));
        assert_eq!(passing["outcome"], "ok", "{tier}: {passing:?}");

        let conflict = rows
            .iter()
            .find(|row| row["event"] == "test" && row["name"] == "conflict_test::conflicts_with_app_helper")
            .unwrap_or_else(|| panic!("{tier}: missing conflict test row in {rows:?}"));
        assert_eq!(conflict["outcome"], "compile-error", "{tier}: {conflict:?}");
        let raw_error = conflict["error"]
            .as_str()
            .expect("compile-error JSON event must include error string");
        let normalized = raw_error.replace('\\', "/");
        assert!(
            normalized.contains("conflicting callable declarations"),
            "{tier}: missing conflict heading: {normalized}"
        );
        assert!(
            normalized.contains("src/main.vr:1:4"),
            "{tier}: missing first physical location src/main.vr:1:4: {normalized}"
        );
        assert!(
            normalized.contains("tests/conflict_test.vr:2:6"),
            "{tier}: missing second physical location tests/conflict_test.vr:2:6: {normalized}"
        );
        assert!(
            !normalized.contains("FunctionId(") && !normalized.contains("Some("),
            "{tier}: diagnostic must not expose raw FunctionId or Option debug formatting: {normalized}"
        );
        // The qualified callable name must appear once, never repeated twice.
        let helper_mentions = normalized.matches("`").count();
        assert_eq!(
            helper_mentions, 2,
            "{tier}: expected single backtick-quoted callable name (2 backticks), got {helper_mentions} in: {normalized}"
        );

        // Pretty human CLI output must also surface both physical locations.
        let pretty = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(dir.path())
            .args([
                "test",
                tier,
                "--test-threads",
                "1",
                "--filter",
                "conflict_test",
            ])
            .env("NO_COLOR", "1")
            .env_remove("VERUM_TEST_NO_ISOLATE")
            .output()
            .unwrap();
        assert!(!pretty.status.success(), "{tier}: pretty test run must fail");
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&pretty.stdout),
            String::from_utf8_lossy(&pretty.stderr),
        )
        .replace('\\', "/");
        assert!(
            combined.contains("src/main.vr:1:4") && combined.contains("tests/conflict_test.vr:2:6"),
            "{tier}: pretty output missing both locations:\n{combined}"
        );
    }
}
