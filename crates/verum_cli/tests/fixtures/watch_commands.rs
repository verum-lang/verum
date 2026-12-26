//! Exercise the child command directly, independent of OS watcher timing.
use super::{run_command, script_command};
use std::path::Path;

#[test]
fn unresolved_launcher_fails_before_watching() {
    let root = tempfile::tempdir().unwrap();
    let missing = root.path().join("missing");
    assert!(run_command(&missing).is_err());
    assert!(script_command(&missing, Path::new("entry.vr"), false, &[]).is_err());
}

#[cfg(unix)]
#[test]
fn retargeting_the_launcher_does_not_change_future_runs() {
    use std::fs;
    use std::os::unix::fs::{PermissionsExt, symlink};

    let root = tempfile::tempdir().unwrap();
    let real = root.path().join("installed verum");
    let replacement = root.path().join("another install");
    let launcher = root.path().join("verum");
    fs::write(&real, "#!/bin/sh\nprintf '%s\\n' \"$@\"\nexit 23\n").unwrap();
    fs::write(&replacement, "#!/bin/sh\nexit 42\n").unwrap();
    for path in [&real, &replacement] {
        fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
    }
    symlink(&real, &launcher).unwrap();
    let script = Path::new("project files/entry.vr");
    let args = ["--aot".into(), "two words".into(), "".into()];
    let mut probes = [
        (run_command(&launcher).unwrap(), "run\n"),
        (
            script_command(&launcher, script, false, &args).unwrap(),
            "run\n--interp\nproject files/entry.vr\n--\n--aot\ntwo words\n\n",
        ),
        (
            script_command(&launcher, script, true, &[]).unwrap(),
            "run\n--aot\nproject files/entry.vr\n",
        ),
    ];
    for iteration in 0..2 {
        if iteration == 1 {
            fs::remove_file(&launcher).unwrap();
            symlink(&replacement, &launcher).unwrap();
        }
        for (command, expected) in &mut probes {
            let output = command.output().unwrap();
            assert_eq!(output.status.code(), Some(23), "{output:?}");
            assert_eq!(output.stdout, expected.as_bytes());
        }
    }
    // Removing the pinned binary must not fall back to the new link target.
    fs::remove_file(&real).unwrap();
    for (mut command, _) in probes {
        assert_eq!(
            command.status().unwrap_err().kind(),
            std::io::ErrorKind::NotFound
        );
    }
}
