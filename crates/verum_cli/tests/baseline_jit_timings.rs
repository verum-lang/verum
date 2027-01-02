//! T6929. A cache hit reuses bytecode. JIT permission and native transitions
//! are observations of the current invocation.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};
use verum_cli::script::cache::ScriptCache;
use verum_vbc::{
    interpreter::InterpreterImage,
    jit::{CompiledScalarRegion, JitCompileError, JitPolicy, exec_mem::ExecMemError},
};

const SCRIPT: &str = r#"#!/usr/bin/env verum
fn twice_for_probe(n: Int) -> Int { n * 2 }
println("Baseline JIT guest");
println(twice_for_probe(21));
"#;

#[derive(Debug, serde::Deserialize)]
struct Report<'a> {
    policy: &'a str,
    status: &'a str,
    cache: bool,
    cache_verified_functions: usize,
    typed_facts: usize,
    code_bytes: usize,
    returned: u64,
    deoptimized: u64,
    runtime_diagnostics: bool,
    count_instructions: bool,
    cancel_flag: bool,
    timeout_ms: u64,
    max_instructions: u64,
    run_ok: bool,
}

fn command(root: &Path, enabled: bool, timings: bool) -> Command {
    let home = root.join("home");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_verum"));
    for (name, _) in std::env::vars_os() {
        if name
            .to_string_lossy()
            .to_ascii_uppercase()
            .starts_with("VERUM_")
        {
            cmd.env_remove(name);
        }
    }
    cmd.current_dir(root)
        .env("HOME", &home)
        .env("USERPROFILE", &home)
        .env("XDG_CACHE_HOME", home.join(".cache"))
        .env("VERUM_HOME", home.join(".verum"))
        .env("NO_COLOR", "1")
        .env("VERUM_BASELINE_JIT", if enabled { "1" } else { "0" })
        .args(["run", "--interp"]);
    if timings {
        cmd.arg("--timings");
    }
    cmd
}

fn run(root: &Path, enabled: bool, timings: bool) -> Output {
    let out = command(root, enabled, timings)
        .arg("probe.vr")
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"Baseline JIT guest\n42\n", "{out:?}");
    out
}

fn snapshot(stderr: &str) -> Report<'_> {
    let mut snapshots = stderr
        .lines()
        .filter_map(|s| s.trim_start().strip_prefix("Baseline JIT "));
    let json = snapshots.next().unwrap_or_else(|| panic!("{stderr}"));
    assert_eq!(snapshots.next(), None, "{stderr}");
    let report: Report<'_> = serde_json::from_str(json).unwrap();
    assert!(!report.cancel_flag, "{report:?}");
    assert_eq!((report.timeout_ms, report.max_instructions), (0, 0), "{report:?}");
    report
}

// Probe the actual pruned scalar body. An architecture name alone says
// nothing about executable memory permissions or the installed emitter.
fn scalar_available(cache: &ScriptCache) -> bool {
    let entries = cache.list().unwrap();
    assert_eq!(entries.len(), 1);
    let bytes = cache.lookup(entries[0].0).unwrap().unwrap().vbc;
    let image = InterpreterImage::decode_cache(&bytes).unwrap();
    let module = image.module();
    let id = module.find_function_by_name("twice_for_probe").unwrap();
    match CompiledScalarRegion::compile(JitPolicy::AllowNative, module, id, &module.typed_facts) {
        Ok(_) => true,
        Err(JitCompileError::ExecMem(
            ExecMemError::UnsupportedTarget(_) | ExecMemError::HostPermissionDenied(_),
        )) => false,
        Err(error) => panic!("unexpected scalar rejection: {error}"),
    }
}

#[test]
fn script_timings_follow_invocation_policy_across_cache_hits() {
    for initial in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let cache = ScriptCache::at(root.join("home/.verum/script-cache")).unwrap();
        fs::write(root.join("probe.vr"), SCRIPT).unwrap();

        for (enabled, route) in [
            (initial, "Interpreter"),
            (!initial, "CachedVbc"),
            (initial, "CachedVbc"),
        ] {
            let out = run(root, enabled, true);
            let stderr = std::str::from_utf8(&out.stderr).unwrap();
            let mut routes = stderr
                .lines()
                .filter_map(|s| s.trim_start().strip_prefix("Run route "));
            assert_eq!(
                routes.next().and_then(|s| s.split_whitespace().next()),
                Some(route),
                "{stderr}"
            );
            assert_eq!(routes.next(), None, "{stderr}");
            let report = snapshot(stderr);
            assert!(report.run_ok && report.typed_facts > 0, "{report:?}");
            assert!(!report.runtime_diagnostics && !report.count_instructions);
            assert_eq!(
                report.policy,
                if enabled { "AllowNative" } else { "Disabled" }
            );
            assert_eq!(report.cache, enabled, "{report:?}");
            assert_eq!(report.cache_verified_functions > 0, enabled, "{report:?}");
            if enabled && scalar_available(&cache) {
                assert_eq!(report.status, "returned", "{report:?}");
                assert!(report.code_bytes > 0 && report.returned > 0, "{report:?}");
            } else {
                assert_eq!(
                    report.status,
                    if enabled { "cache_no_exit" } else { "disabled" },
                    "{report:?}"
                );
                assert_eq!(
                    (report.returned, report.deoptimized, report.code_bytes),
                    (0, 0, 0),
                    "{report:?}"
                );
            }
        }

        let quiet = run(root, true, false);
        let stderr = std::str::from_utf8(&quiet.stderr).unwrap();
        assert!(!stderr.contains("Baseline JIT "), "{stderr}");
    }
}

#[test]
fn vm_failure_reports_once_and_later_execution_recovers() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = ScriptCache::at(root.join("home/.verum/script-cache")).unwrap();
    fs::write(
        root.join("probe.vr"),
        r#"mount core.base.env.args_count;
fn twice_for_probe(n: Int) -> Int { n * 2 }
fn main() {
    println(twice_for_probe(21));
    if args_count() > 1 { panic("deliberate VM failure"); }
    println("completed");
}
"#,
    )
    .unwrap();

    // Same source and HOME. The failed cold call must not publish VBC.
    // A native return from the helper cannot turn the subsequent panic into success.
    for (cached, enabled, fail) in [
        (false, true, true),
        (false, false, false),
        (true, false, true),
        (true, true, false),
    ] {
        let receipt = root.join(format!("route-{cached}-{fail}"));
        let mut cmd = command(root, enabled, true);
        cmd.arg("--execution-receipt").arg(&receipt).arg("probe.vr");
        if fail {
            cmd.args(["--", "fail"]);
        }
        let out = cmd.output().unwrap();
        let stderr = std::str::from_utf8(&out.stderr).unwrap();
        assert_eq!(stderr.contains("(cached VBC)"), cached, "{out:?}");
        let report = snapshot(stderr);
        assert_eq!(
            report.policy,
            if enabled { "AllowNative" } else { "Disabled" }
        );
        assert_eq!(report.run_ok, !fail, "{out:?}");
        if fail {
            assert_eq!(out.status.code(), Some(1), "{out:?}");
            assert_eq!(out.stdout, b"42\n", "{out:?}");
            assert!(stderr.contains("deliberate VM failure"), "{out:?}");
            assert!(!receipt.exists(), "{out:?}");
            assert!(!stderr.contains("Run route "), "{out:?}");
        } else {
            assert!(out.status.success(), "{out:?}");
            assert_eq!(out.stdout, b"42\ncompleted\n", "{out:?}");
            assert!(!stderr.contains("deliberate VM failure"), "{out:?}");
            assert_eq!(report.cache, enabled, "{report:?}");
            let route = fs::read_to_string(receipt).unwrap();
            let name: &str = serde_json::from_str(&route).unwrap();
            assert_eq!(name, if cached { "cached_vbc" } else { "interpreter" });
        }
        assert_eq!(cache.list().unwrap().len(), usize::from(cached || !fail));
    }
}

#[test]
fn receipt_io_failure_preserves_the_completed_vm_observation() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("probe.vr"), SCRIPT).unwrap();
    let receipt = root.join("already-present");
    fs::write(&receipt, b"keep").unwrap();

    let out = command(root, false, true)
        .arg("--execution-receipt")
        .arg(&receipt)
        .arg("probe.vr")
        .output()
        .unwrap();
    let stderr = std::str::from_utf8(&out.stderr).unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert_eq!(out.stdout, b"Baseline JIT guest\n42\n", "{out:?}");
    assert_eq!(fs::read(receipt).unwrap(), b"keep");
    assert!(stderr.contains("Run route Interpreter "), "{out:?}");
    // The VM succeeded. The CLI still fails on the caller's occupied receipt.
    assert!(snapshot(stderr).run_ok, "{out:?}");
}
