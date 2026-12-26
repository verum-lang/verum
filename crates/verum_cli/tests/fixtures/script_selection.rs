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
