//! The preliminary shebang probe must never authorize different source bytes.
use super::{Invocation, probe_shebang};
use crate::commands::file::FileRun;
use crate::error::CliError;
use std::ffi::OsString;
use std::fs;
use std::path::Path;

fn args(path: &Path) -> [OsString; 3] {
    ["verum".into(), path.as_os_str().to_owned(), "--aot".into()]
}

#[test]
fn one_probe_drives_both_advisory_and_rewrite() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("script.VR");
    let argv = args(&path);
    for (source, expected) in [
        ("#!", Invocation::Shebang),
        ("\u{feff}#!/usr/bin/env verum\n", Invocation::Shebang),
        ("fn main() {}\n", Invocation::MissingShebang),
        ("#", Invocation::MissingShebang),
    ] {
        fs::write(&path, source).unwrap();
        let mut probes = 0;
        let mode = Invocation::classify_with(&argv, &[], |candidate| {
            probes += 1;
            probe_shebang(candidate)
        });
        assert_eq!(mode, expected);
        // Drop the path before consuming either result. Neither can probe again.
        fs::remove_file(&path).unwrap();
        let advice = mode.advisory(&argv);
        let rewritten = mode.rewrite(argv.to_vec());
        if expected == Invocation::Shebang {
            assert!(advice.is_none());
            assert_eq!(rewritten[1], "run");
            assert_eq!(rewritten[2], argv[1]);
            assert_eq!(rewritten[3], "--");
            assert_eq!(rewritten[4], "--aot");
        } else {
            assert!(advice.unwrap().contains("verum run"));
            assert_eq!(rewritten, argv);
        }
        assert_eq!(probes, 1);
    }
}

#[test]
fn commands_flags_and_stdin_do_not_probe() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("alias");
    fs::write(&path, "#!\n").unwrap();
    let name = path.to_str().unwrap();
    for (first, expected) in [
        (name, Invocation::Command),
        ("run", Invocation::Command),
        ("--version", Invocation::Command),
        ("-", Invocation::Stdin),
        ("--eval=42", Invocation::Eval),
        ("-e", Invocation::Eval),
    ] {
        let argv = ["verum".into(), first.into(), "--".into(), "-q".into()];
        let mode = Invocation::classify_with(&argv, &["run", name], |_| {
            panic!("unexpected probe for {first}");
        });
        assert_eq!(mode, expected);
        let rewritten = mode.rewrite(argv.to_vec());
        if mode == Invocation::Command {
            assert_eq!(rewritten, argv);
        } else {
            assert_eq!(rewritten[1], "run");
            assert_eq!(rewritten[2..], argv[1..]);
        }
    }
}

fn read(path: &Path, mode: Invocation) -> Result<FileRun, CliError> {
    FileRun::read(
        path.to_str().unwrap(),
        mode,
        false,
        None,
        None,
        &Default::default(),
        None,
    )
}

#[test]
fn replacement_must_be_a_script_before_tier_or_cache_selection() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("script.vr");
    fs::write(&path, "#!/usr/bin/env verum\n").unwrap();
    let mode = Invocation::classify(&args(&path), &[]);
    assert_eq!(mode, Invocation::Shebang);
    let plain = b"fn main() {}\n";
    fs::write(&path, plain).unwrap();
    assert!(matches!(
        read(&path, mode),
        Err(CliError::InvalidArgument(msg)) if msg.contains("shebang")
    ));
    let explicit = read(&path, Invocation::Command).unwrap();
    fs::write(&path, "\u{feff}#!/usr/bin/env verum\n").unwrap();
    let script = read(&path, mode).unwrap();
    fs::remove_file(&path).unwrap();
    fs::create_dir(&path).unwrap();
    assert_eq!(explicit.source(), plain);
    assert!(script.source().starts_with(b"\xef\xbb\xbf#!"));
    assert!(!mode.is_project_directory(&path));
    assert!(Invocation::Command.is_project_directory(&path));
    assert!(read(&path, mode).is_err());
}

#[cfg(unix)]
#[test]
fn retargeted_extensionless_symlink_cannot_admit_a_plain_source() {
    use std::os::unix::fs::symlink;
    let dir = tempfile::tempdir().unwrap();
    let link = dir.path().join("start");
    fs::write(dir.path().join("a"), "#!/usr/bin/env verum\n").unwrap();
    fs::write(dir.path().join("b"), "fn main() {}\n").unwrap();
    symlink("a", &link).unwrap();
    let mode = Invocation::classify(&args(&link), &[]);
    assert_eq!(mode, Invocation::Shebang);
    fs::remove_file(&link).unwrap();
    symlink("b", &link).unwrap();
    assert!(matches!(
        read(&link, mode),
        Err(CliError::InvalidArgument(msg)) if msg.contains("shebang")
    ));
}

#[cfg(unix)]
fn execute_prepared(run: FileRun) -> Result<(), CliError> {
    crate::commands::file::run_prepared(
        run,
        verum_common::List::new(),
        &crate::tier::RunObservation::with_timings(true),
        Default::default(),
        None,
    )
}

#[cfg(unix)]
#[test]
fn prepared_runs_reject_retargeting_and_preserve_the_selected_manifest() {
    // Keep cache discovery local to the child. A mistaken native handoff
    // could replace this process, so require an explicit completion marker.
    const CHILD: &str = "VERUM_TEST_PREPARED_ENTRY";
    if std::env::var_os(CHILD).is_none() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        let (_, module) = module_path!().split_once("::").unwrap();
        let test = format!(
            "{module}::prepared_runs_reject_retargeting_and_preserve_the_selected_manifest"
        );
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &test, "--nocapture", "--test-threads=1"])
            .current_dir(&root)
            .env("HOME", &root)
            .env("XDG_CACHE_HOME", root.join(".cache"))
            .env(CHILD, &root)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        assert!(stdout.contains("PREPARED_CHECKED"), "{output:?}");
        assert_eq!(stdout.matches("selected\n").count(), 2, "{output:?}");
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        let routes: verum_common::List<_> = stderr
            .lines()
            .filter_map(|line| line.trim_start().strip_prefix("Run route "))
            .map(|route| route.split_whitespace().next().unwrap())
            .collect();
        assert_eq!(
            routes.as_slice(),
            ["Interpreter", "CachedVbc"],
            "{output:?}"
        );
        return;
    }

    let root = std::env::current_dir().unwrap();
    assert_eq!(
        root.as_os_str(),
        std::env::var_os(CHILD).unwrap().as_os_str()
    );
    reject_retargeted_entry(&root);
    replay_selected_manifest(&root);
    println!("PREPARED_CHECKED");
}

#[cfg(unix)]
fn reject_retargeted_entry(root: &Path) {
    use crate::tier::Tier;
    use std::os::unix::fs::symlink;

    let entry = root.join("alias.vr");
    let replacement = root.join("replacement");
    let source = b"#!/usr/bin/env verum\nprintln(\"snapshot\");\n";
    fs::write(root.join("original.vr"), source).unwrap();
    fs::write(
        root.join("other.vr"),
        "#!/usr/bin/env verum\nprintln(\"changed\");\n",
    )
    .unwrap();
    for (selector, tier) in [
        (0, Tier::Interpret),
        #[cfg(feature = "embedded-aot")]
        (1, Tier::Aot),
    ] {
        symlink("original.vr", &entry).unwrap();
        let run = FileRun::read(
            entry.to_str().unwrap(),
            Invocation::Command,
            false,
            Some(selector),
            None,
            &Default::default(),
            Some(std::time::Instant::now()),
        )
        .unwrap();
        assert_eq!(run.tier, tier);
        assert_eq!(run.source(), source);

        // FileRun has already checked the link. Switch it atomically before
        // the worker creates its Session and asks for the source snapshot.
        symlink("other.vr", &replacement).unwrap();
        fs::rename(&replacement, &entry).unwrap();
        assert_eq!(entry.canonicalize().unwrap(), root.join("other.vr"));
        let error = execute_prepared(run).unwrap_err();
        let detail = match (tier, error) {
            (Tier::Interpret, CliError::RuntimeError(detail))
            | (Tier::Aot, CliError::CompilationFailed(detail)) => detail,
            (_, other) => panic!("unexpected rejection for {tier:?}: {other:?}"),
        };
        assert_eq!(
            detail,
            format!(
                "source entry target changed during preparation: {}",
                entry.display()
            )
        );
        fs::remove_file(&entry).unwrap();
    }
}

#[cfg(unix)]
fn replay_selected_manifest(root: &Path) {
    let project = root.join("project");
    let entry = project.join("src/probe.vr");
    let path = project.join("Verum.toml");
    fs::create_dir_all(entry.parent().unwrap()).unwrap();
    fs::write(&entry, "fn main() { print(\"selected\"); }\n").unwrap();
    let original = b"[cog]\nname = \"original\"\nversion = \"0.1.0\"\nedition = \"2026\"\n";
    let changed = b"[cog]\nname = \"changed\"\nversion = \"0.1.0\"\nedition = \"2026\"\n";
    let prepare = || {
        FileRun::read(
            entry.to_str().unwrap(),
            Invocation::Command,
            false,
            Some(0),
            None,
            &Default::default(),
            Some(std::time::Instant::now()),
        )
        .unwrap()
    };
    fs::write(&path, original).unwrap();
    let prepared = prepare();
    fs::write(&path, changed).unwrap();
    execute_prepared(prepared).unwrap();
    assert_eq!(fs::read(&path).unwrap(), changed);

    // A fresh preflight must reuse the entry under its original identity.
    fs::write(&path, original).unwrap();
    execute_prepared(prepare()).unwrap();
}
