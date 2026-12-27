//! T6114. Exercise the actual CLI and a fresh home for each scenario.
//! Keep the native invocations in one sequential test.

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::{Command, Output, Stdio};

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

fn command(root: &Path, args: &[&str]) -> Command {
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_verum"));
    command
        .current_dir(root)
        .env("HOME", &home)
        .env("USERPROFILE", &home)
        .env("XDG_CACHE_HOME", home.join(".cache"))
        .env("NO_COLOR", "1")
        .args(args);
    command
}

fn run(root: &Path, args: &[&str]) -> Output {
    command(root, args).output().unwrap()
}

#[test]
fn plain_cached_execution_does_not_request_a_target_machine() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("plain.vr"), "fn main() { print(\"ready\"); }\n").unwrap();
    let args = ["run", "--interp", "plain.vr"];
    let cold = command(root, &args)
        .env_remove("VERUM_TRACE_PHASES")
        .output()
        .unwrap();
    assert!(cold.status.success(), "{cold:?}");
    assert_eq!(cold.stdout, b"ready\n");
    let stderr = std::str::from_utf8(&cold.stderr).unwrap();
    assert!(!stderr.contains("[startup]"), "{stderr}");
    let hit = command(root, &args)
        .env("VERUM_TRACE_PHASES", "1")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&hit.stderr);
    assert!(hit.status.success(), "{stderr}");
    assert_eq!(hit.stdout, cold.stdout);
    assert!(stderr.contains("plain.vr (cached VBC)"), "{stderr}");
    assert!(
        stderr.contains("[vm] execution target requested=false"),
        "{stderr}"
    );
    assert!(!stderr.contains("[startup]"), "{stderr}");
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

fn assert_profile_run(output: Output, route: &str) {
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"snapshot\n");
    let detail = std::str::from_utf8(&output.stderr).unwrap();
    assert!(detail.contains(&format!("Run route {route} ")), "{detail}");
}

// T6370. Check the actual producer against the benchmark's boundary order.
// Equal timestamps are possible on coarse clocks.
#[test]
fn startup_trace_follows_the_interpreted_route_and_exit() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let check = |args: &[&str], route: &str, expected: &str| {
        let output = command(root, args)
            .env("VERUM_TRACE_PHASES", "startup")
            .output()
            .unwrap();
        let detail = std::str::from_utf8(&output.stderr).unwrap();
        assert_eq!(detail.matches("Run route ").count(), 1, "{detail}");
        let mut names = expected.split_ascii_whitespace();
        let mut previous = 0;
        for line in detail.lines().filter(|line| line.starts_with("[startup]")) {
            let (name, ns) = line
                .strip_prefix("[startup] ")
                .and_then(|row| row.split_once(' '))
                .unwrap_or_else(|| panic!("malformed boundary: {line}"));
            assert_eq!(Some(name), names.next(), "{detail}");
            assert!(ns.bytes().all(|b| b.is_ascii_digit()), "{line}");
            let now = ns.parse::<u128>().unwrap();
            assert!(now >= previous, "{detail}");
            previous = now;
        }
        assert_eq!(names.next(), None, "{detail}");
        assert_profile_run(output, route);
    };

    let start = "main arguments_begin arguments_end runtime_begin runtime_ready \
                 worker_spawn worker_start lookup_begin";
    let vm = "vm_begin constructors_begin entry_call entry_return";
    let publish = "compiled_return publication_begin publication_end";
    let normal = "worker_return main_return";
    let disk = ["run", "--interp", "--timings", "trace.vr"];
    // Changing only the return contract must invalidate the first image.
    // Returning Int 0 exits from the worker despite the same status and stdout.
    for (source, end) in [
        ("fn main() { println(\"snapshot\"); }\n", normal),
        (
            "fn main() -> Int { println(\"snapshot\"); return 0; }\n",
            "script_exit",
        ),
    ] {
        fs::write(root.join("trace.vr"), source).unwrap();
        check(
            &disk,
            "Interpreter",
            &format!("{start} lookup_end admission_end {vm} {publish} {end}"),
        );
        check(
            &disk,
            "CachedVbc",
            &format!(
                "{start} lookup_end admission_end dispatch_begin dispatch_ready \
                 {vm} cached_return {end}"
            ),
        );
    }
    check(
        &[
            "run",
            "--interp",
            "--timings",
            "-e",
            "println(\"snapshot\");",
        ],
        "Interpreter",
        &format!("{start} lookup_skipped admission_end {vm} {publish} {normal}"),
    );
}

// The pipeline asks for a version stamp before phase_load_source. Use that
// point to change a file after selection, without sleeps or scheduler races.
#[cfg(unix)]
fn replace_input_during_compile(root: &Path, entry: &Path, args: &[&str]) -> Output {
    use std::os::unix::fs::PermissionsExt;
    let tools = root.join("tools");
    fs::create_dir_all(&tools).unwrap();
    let git = tools.join("git");
    fs::write(
        &git,
        r#"#!/bin/sh
if [ -L "$TEST_ENTRY" ]; then
    ln -sf "$TEST_ENTRY.changed" "$TEST_ENTRY"
else
    printf '%s\n' '#!/usr/bin/env verum' 'println("changed");' > "$TEST_ENTRY"
fi
exit 1
"#,
    )
    .unwrap();
    fs::set_permissions(&git, fs::Permissions::from_mode(0o755)).unwrap();
    let path = std::env::var_os("PATH").unwrap_or_default();
    let path =
        std::env::join_paths(std::iter::once(tools).chain(std::env::split_paths(&path))).unwrap();
    let out = command(root, args)
        .env("TEST_ENTRY", entry)
        .env("PATH", path)
        .output()
        .unwrap();
    assert!(
        fs::read_to_string(entry).unwrap().contains("changed"),
        "{out:?}"
    );
    out
}

#[cfg(unix)]
fn check_retargeted_entry(root: &Path) {
    use std::os::unix::fs::symlink;
    let target = root.join("original.vr");
    let entry = root.join("alias.vr");
    let other = root.join("alias.vr.changed");
    fs::write(&target, "#!/usr/bin/env verum\nprintln(\"snapshot\");\n").unwrap();
    fs::write(&other, "#!/usr/bin/env verum\nprintln(\"changed\");\n").unwrap();

    for (tier, cold, warm) in [
        ("--interp", "Interpreter", "CachedVbc"),
        ("--aot", "CompiledAot", "FastCachedAot"),
    ] {
        let args = ["run", tier, "--timings", entry.to_str().unwrap()];
        symlink(&target, &entry).unwrap();
        let rejected = replace_input_during_compile(root, &entry, &args);
        assert_eq!(fs::read_link(&entry).unwrap(), other);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert!(rejected.stdout.is_empty(), "{rejected:?}");
        let detail = std::str::from_utf8(&rejected.stderr).unwrap();
        assert!(detail.contains("source entry target changed"), "{detail}");
        assert!(!detail.contains("Run route "), "{detail}");

        // Neither tier may publish the replacement under the original key.
        fs::remove_file(&entry).unwrap();
        symlink(&target, &entry).unwrap();
        assert_profile_run(run(root, &args), cold);
        assert_profile_run(run(root, &args), warm);
        fs::remove_file(&entry).unwrap();
    }
}

// Hold the reader at the disk entry, before dispatch to the VM worker.
// Compare against the wait we impose, never an upper bound on machine speed.
#[cfg(unix)]
#[test]
fn cached_script_timer_includes_reading_the_entry() {
    use std::io::Write;
    use std::os::unix::fs::OpenOptionsExt;
    use std::time::{Duration, Instant};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let entry = root.join("slow.vr");
    let source = "#!/usr/bin/env verum\nprintln(\"snapshot\");\n";
    let args = ["run", "--interp", "--timings", "slow.vr"];
    fs::write(&entry, source).unwrap();
    let first = run(root, &args);
    let diagnostic = std::str::from_utf8(&first.stderr).unwrap();
    let (_, after) = diagnostic.split_once("Run route Interpreter ").unwrap();
    assert!(after.contains("Script cache after execution: prepare "), "{diagnostic}");
    assert!(after.contains("publish and prune "), "{diagnostic}");
    assert_profile_run(first, "Interpreter");
    let original = root.join("original");
    fs::rename(&entry, &original).unwrap();
    assert!(Command::new("mkfifo").arg(&entry).status().unwrap().success());

    let mut child = command(root, &args)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(30);
    let mut writer = loop {
        match fs::OpenOptions::new()
            .write(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(&entry)
        {
            Ok(file) => break file,
            Err(error) if error.raw_os_error() == Some(libc::ENXIO) => {
                if child.try_wait().unwrap().is_some() || Instant::now() >= deadline {
                    let _ = child.kill();
                    panic!("entry was never opened: {:?}", child.wait_with_output());
                }
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(error) => panic!("open writer: {error}"),
        }
    };
    // Restore the regular file while the reader still holds the descriptor.
    fs::rename(original, &entry).unwrap();
    std::thread::sleep(Duration::from_millis(250));
    writer.write_all(source.as_bytes()).unwrap();
    drop(writer);
    let output = child.wait_with_output().unwrap();
    let detail = std::str::from_utf8(&output.stderr).unwrap();
    assert!(!detail.contains("Script cache after execution"), "{detail}");
    let mut routes = detail.lines().filter(|line| line.contains("Run route "));
    let ms: f64 = routes
        .next()
        .unwrap()
        .strip_suffix(" ms")
        .unwrap()
        .rsplit_once(' ')
        .unwrap()
        .1
        .parse()
        .unwrap();
    assert!(routes.next().is_none(), "{detail}");
    assert!(ms >= 250.0, "{detail}");
    assert_profile_run(output, "CachedVbc");
}

fn check_full_profile_on_disk(root: &Path) {
    // The profile closes before byte 8192, but that prefix ends in the
    // middle of a UTF-8 code point in a subsequent comment.
    let start = "// /// script\n// [profile]\n// tier = 1\n// ///\n// ";
    let split = format!(
        "{start}{}界\nprintln(\"snapshot\");\n",
        "x".repeat(8191 - start.len())
    );
    assert!(!split.is_char_boundary(8192));

    // A valid TOML comment can also put the profile itself past the old limit.
    let long = format!(
        "#!/usr/bin/env verum\n// /// script\n// # {}\n// [profile]\n\
         // tier = 1\n// verify = \"runtime\"\n// ///\nprintln(\"snapshot\");\n",
        "x".repeat(9000)
    );
    let entry = root.join("profile.vr");
    for body in [&split, &long] {
        fs::write(&entry, body).unwrap();
        let native = ["run", "--timings", entry.to_str().unwrap()];
        let interp = ["run", "--interp", "--timings", entry.to_str().unwrap()];
        #[cfg(unix)]
        let first = replace_input_during_compile(root, &entry, &native);
        #[cfg(not(unix))]
        let first = run(root, &native);
        assert_profile_run(first, "CompiledAot");
        // Reopen the original key. Even while the file was edited, only
        // native code for this snapshot should have been published.
        fs::write(&entry, body).unwrap();
        assert_profile_run(run(root, &native), "FastCachedAot");
        assert_profile_run(run(root, &interp), "Interpreter");
        assert_profile_run(run(root, &interp), "CachedVbc");
    }

    // Do not turn a malformed or invalid profile into default execution.
    for (bad, expected) in [
        ("verify = \"bogus\"", "Invalid verify mode"),
        ("tier = [", "frontmatter"),
    ] {
        let body = long.replace("verify = \"runtime\"", bad);
        fs::write(root.join("profile.vr"), body).unwrap();
        let output = run(root, &["run", "--timings", "profile.vr"]);
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        let detail = std::str::from_utf8(&output.stderr).unwrap();
        assert!(detail.contains(expected), "{detail}");
        assert!(!detail.contains("Run route "), "{detail}");
    }
}

#[test]
fn stdin_keeps_the_supplied_buffer_and_explicit_interpreter() {
    use std::io::Write;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("profile.vr"),
        "fn main() { println(\"disk\"); }\n",
    )
    .unwrap();
    let mut child = command(
        root,
        &[
            "run",
            "--interp",
            "--timings",
            "--stdin-filepath",
            "profile.vr",
            "-",
        ],
    )
    .stdin(Stdio::piped())
    .stdout(Stdio::piped())
    .stderr(Stdio::piped())
    .spawn()
    .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(
            b"#!/usr/bin/env verum\n// /// script\n// [profile]\n// tier = 1\n// ///\nprintln(\"snapshot\");\n",
        )
        .unwrap();
    assert_profile_run(child.wait_with_output().unwrap(), "Interpreter");
}

#[test]
fn real_tiers_require_two_successes_and_keep_the_native_fast_path() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    check_full_profile_on_disk(root);
    #[cfg(unix)]
    check_retargeted_entry(root);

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
