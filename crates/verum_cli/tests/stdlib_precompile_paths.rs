//! T2279: actual CLI option routing must reach producer validation outside a workspace.
//! Fixtures exercise the producer on small source trees outside the checkout.
use std::process::Command;
use tempfile::TempDir;

fn unavailable_report(log: &str) -> Option<serde_json::Value> {
    let mut reports = log.lines().filter_map(|s| s.strip_prefix("[stdlib-unavailable] "));
    let value = serde_json::from_str(reports.next()?).expect("JSON report");
    assert!(reports.next().is_none(), "{log}");
    Some(value)
}

#[test]
fn published_archive_reports_each_unavailable_site_even_with_tracing_off() {
    let root = TempDir::new().unwrap();
    let core = root.path().join("core");
    std::fs::create_dir(&core).unwrap();
    std::fs::write(core.join("mod.vr"), "module core; public module sample;").unwrap();
    let source = r#"module core.sample;
        public fn first(n: Int) -> Int { @intrinsic("test.no_such_op", n) }
        public fn second(n: Int) -> Int { @intrinsic("test.no_such_op", n) }"#;
    std::fs::write(core.join("sample.vr"), source).unwrap();
    let archive = root.path().join("runtime.vbca");
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .env("RUST_LOG", "off")
        .env("NO_COLOR", "1")
        .args(["stdlib", "precompile", "--verbose", "--stdlib-path"])
        .arg(&core)
        .arg("--out")
        .arg(&archive)
        .current_dir(root.path())
        .output()
        .unwrap();
    let log = verum_common::Text::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{log}");
    let summary = verum_common::Text::from_utf8_lossy(&output.stdout);
    assert!(summary.as_str().lines().any(|s| s.trim() == "Modules with unavailable operations 1"), "{summary}");
    assert!(archive.with_added_extension("receipt").is_file());
    let report = unavailable_report(&log).expect("verbose publication report");
    assert_eq!(report["affected_modules"], 1);
    let sites = report["operations"].as_array().unwrap();
    assert_eq!(sites.len(), 2);
    for ((site, (offset, _)), name) in sites.iter().zip(source.match_indices('@')).zip(["first", "second"]) {
        assert_eq!(site["module"], "core.sample");
        assert_eq!(site["function"].as_str().unwrap().rsplit('.').next(), Some(name));
        assert_eq!(site["offset"], offset);
        assert_eq!(site["operation"], r#"@intrinsic("test.no_such_op")"#);
    }
}

#[test]
fn worker_budget_preserves_production_success_and_refusal() {
    let root = TempDir::new().unwrap();
    let core = root.path().join("core");
    std::fs::create_dir(&core).unwrap();
    std::fs::write(core.join("mod.vr"), "module core; public module value; public module consumer;").unwrap();
    std::fs::write(core.join("value.vr"), "module core.value; public fn answer() -> Int { 73 }").unwrap();
    let consumer = core.join("consumer.vr");
    for valid in [true, false] {
        std::fs::write(&consumer, if valid {
            "module core.consumer; mount core.value.answer; public fn result() -> Int { answer() }"
        } else {
            "module core.consumer; mount core.value.answer; public fn result() -> Bool { answer() }"
        }).unwrap();
        for threads in ["1", "3"] {
            let archive = root.path().join(format!("{valid}-{threads}.vbca"));
            let output = Command::new(env!("CARGO_BIN_EXE_verum"))
                .env_remove("RUST_MIN_STACK")
                .env("NO_COLOR", "1")
                .args(["stdlib", "precompile", "--stdlib-path"]).arg(&core)
                .arg("--out").arg(&archive).args(["--threads", threads])
                .args((threads == "3").then_some("--verbose"))
                .current_dir(root.path()).output().unwrap();
            let error = verum_common::Text::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(if valid { 0 } else { 1 }), "{error}");
            let summary = verum_common::Text::from_utf8_lossy(&output.stdout);
            assert_eq!(summary.as_str().lines().any(|s| s.trim() == "Modules with unavailable operations 0"), valid, "{summary}");
            let expected = (valid && threads == "3")
                .then(|| serde_json::json!({"affected_modules": 0, "operations": []}));
            assert_eq!(unavailable_report(&error), expected, "{error}");
            for artifact in [&archive, &archive.with_extension("core_metadata"),
                &archive.with_extension("symbol_graph"), &archive.with_added_extension("receipt")] {
                assert_eq!(artifact.exists(), valid, "{}: {error}", artifact.display());
            }
            if !valid { assert!(error.contains("core.consumer") && error.contains("Type mismatch"), "{error}"); }
        }
    }
}

#[test]
fn worker_budget_rejects_zero_and_non_integer_counts() {
    let root = TempDir::new().unwrap();
    for count in ["0", "many", "1.5"] {
        let output = Command::new(env!("CARGO_BIN_EXE_verum"))
            .args(["stdlib", "precompile", "--threads", count])
            .current_dir(root.path()).output().unwrap();
        assert_eq!(output.status.code(), Some(2));
        let error = verum_common::Text::from_utf8_lossy(&output.stderr);
        assert!(error.contains("--threads") && error.contains("invalid value"), "{error}");
        assert!(!root.path().join("target").exists());
    }
}

#[test]
fn explicit_absolute_paths_reach_source_validation_outside_workspace() {
    let cwd = TempDir::new().unwrap();
    let source = cwd.path().join("missing-core");
    let archive = cwd.path().join("explicit.vbca");
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .args(["stdlib", "precompile", "--stdlib-path"])
        .arg(&source)
        .arg("--out")
        .arg(&archive)
        .current_dir(cwd.path())
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(
        error.contains("stdlib precompile failed: stdlib path is not a directory"),
        "{error}"
    );
    assert!(error.contains(&source.display().to_string()), "{error}");
    assert!(
        !error.contains("failed to resolve workspace root"),
        "{error}"
    );
    assert!(!archive.exists());
}

#[test]
fn explicit_source_without_output_reaches_root_validation() {
    let cwd = TempDir::new().unwrap();
    let source = cwd.path().join("empty-core");
    std::fs::create_dir(&source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .args(["stdlib", "precompile", "--stdlib-path"])
        .arg(&source)
        .current_dir(cwd.path())
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(
        error.contains("stdlib precompile failed: stdlib path missing mod.vr"),
        "{error}"
    );
    assert!(
        !error.contains("failed to resolve workspace root"),
        "{error}"
    );
    assert!(!cwd.path().join("target").exists());
}

#[test]
fn output_alone_does_not_replace_implicit_source_discovery() {
    let cwd = TempDir::new().unwrap();
    let archive = cwd.path().join("explicit.vbca");
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .args(["stdlib", "precompile", "--out"])
        .arg(&archive)
        .current_dir(cwd.path())
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(
        error.contains("failed to resolve workspace root from cwd"),
        "{error}"
    );
    assert!(!archive.exists());
}

#[test]
fn check_selects_owners_and_bodies_for_the_requested_target_without_publishing() {
    let cwd = TempDir::new().unwrap();
    let core = cwd.path().join("core");
    std::fs::create_dir(&core).unwrap();
    std::fs::write(
        core.join("mod.vr"),
        r#"module core;
        @cfg(target_os = "linux") public module penguin;
        @cfg(target_os = "macos") public module fruit;
        public module shared;
        "#,
    ).unwrap();
    for owner in ["penguin", "fruit"] {
        std::fs::write(core.join(format!("{owner}.vr")), format!("module core.{owner};")).unwrap();
    }
    std::fs::write(
        core.join("shared.vr"),
        r#"module core.shared;
        @cfg(target_os = "linux") public fn answer() -> Int { 42 }
        @cfg(target_os = "macos") public fn answer() -> Int { false }
        "#,
    ).unwrap();
    let run = |target: &str, owner: &str| {
        let result = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(cwd.path())
            .args(["stdlib", "check", "--stdlib-path", "core", "--threads", "1", "--target", target, owner])
            .env("NO_COLOR", "1")
            .output()
            .unwrap();
        let log = format!("{}{}", verum_common::Text::from_utf8_lossy(&result.stdout),
            verum_common::Text::from_utf8_lossy(&result.stderr));
        assert!(log.contains(target), "{log}");
        assert!(!cwd.path().join("target").exists());
        assert!(!core.join("runtime.vbca").exists());
        (result.status.success(), log)
    };
    let linux = "x86_64-unknown-linux-gnu";
    let darwin = "aarch64-apple-darwin";
    for (target, included, excluded) in [(linux, "core.penguin", "core.fruit"), (darwin, "core.fruit", "core.penguin")] {
        let (ok, log) = run(target, included);
        assert!(ok && log.contains(included), "{log}");
        let (ok, log) = run(target, excluded);
        assert!(!ok && log.contains("absent from the selected target") && log.contains(excluded), "{log}");
    }
    let (ok, log) = run(linux, "core.shared");
    assert!(ok, "{log}");
    let (ok, log) = run(darwin, "core.shared");
    assert!(!ok && log.contains("core.shared") && log.contains("E400"), "{log}");
    let (ok, log) = run("x86_64-unknown-linuz", "core.shared");
    assert!(!ok && log.contains("invalid stdlib check target"), "{log}");
}
