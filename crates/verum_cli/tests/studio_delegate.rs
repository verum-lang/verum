//! The modular launcher only executes the installed sibling. These process
//! probes isolate the directory containing the CLI without altering it.
#![cfg(not(feature = "embedded-studio"))]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link_or_copy(source: &Path, destination: &Path) {
    if fs::hard_link(source, destination).is_err() {
        fs::copy(source, destination).unwrap();
    }
}

struct Install {
    _tmp: tempfile::TempDir,
    runtime: PathBuf,
    studio: PathBuf,
    project: PathBuf,
}

impl Install {
    fn new() -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let bin = tmp.path().join("Verum tools");
        let project = tmp.path().join("workspace");
        fs::create_dir(&bin).unwrap();
        fs::create_dir(&project).unwrap();
        let original = Path::new(env!("CARGO_BIN_EXE_verum"));
        let runtime = bin.join(original.file_name().unwrap());
        link_or_copy(original, &runtime);
        let library = original.parent().unwrap().join("stdlib");
        if library.is_dir() {
            fs::create_dir(bin.join("stdlib")).unwrap();
            for name in ["runtime.core_metadata", "runtime.vbca"] {
                if library.join(name).is_file() {
                    link_or_copy(&library.join(name), &bin.join("stdlib").join(name));
                }
            }
        }
        let studio = bin.join(format!("verum-studio{}", std::env::consts::EXE_SUFFIX));
        Self {
            _tmp: tmp,
            runtime,
            studio,
            project,
        }
    }

    fn command(&self) -> Command {
        let mut command = Command::new(&self.runtime);
        command
            .arg("studio")
            .arg(&self.project)
            .current_dir(&self.project)
            .env("HOME", self._tmp.path())
            .env("USERPROFILE", self._tmp.path())
            .env("PATH", &self.project)
            .env_remove("VERUM_STUDIO_TOKEN")
            .env_remove("VERUM_STUDIO_HOST")
            .env_remove("VERUM_STUDIO_PUBLIC_ORIGIN");
        command
    }
}

#[test]
fn does_not_search_for_studio_in_the_workspace_or_path() {
    let install = Install::new();
    let impostor = install.project.join(install.studio.file_name().unwrap());
    link_or_copy(&install.runtime, &impostor);
    for invalid in [false, true] {
        if invalid {
            fs::create_dir(&install.studio).unwrap();
        }
        let output = install.command().output().unwrap();
        let error = std::str::from_utf8(&output.stderr).unwrap();
        assert!(
            !output.status.success() && output.stdout.is_empty(),
            "{output:?}"
        );
        assert!(
            error.contains("verum-studio") && error.contains("Verum tools"),
            "{error}"
        );
        assert!(!error.contains("unexpected argument"), "{error}");
    }
    #[cfg(unix)]
    {
        fs::remove_dir(&install.studio).unwrap();
        std::os::unix::fs::symlink(&impostor, &install.studio).unwrap();
        let output = install.command().output().unwrap();
        assert!(!output.status.success() && output.stdout.is_empty());
        assert!(
            std::str::from_utf8(&output.stderr)
                .unwrap()
                .contains("no links")
        );
    }
}

#[cfg(unix)]
#[test]
fn preserves_options_and_exit_code_without_exposing_the_credential() {
    use std::os::unix::fs::PermissionsExt;
    let install = Install::new();
    fs::write(
        &install.studio,
        r#"#!/bin/sh
set -eu
test "${VERUM_STUDIO_TOKEN+x}${VERUM_STUDIO_HOST+x}${VERUM_STUDIO_PUBLIC_ORIGIN+x}" = ""
test "$1" = "--from-verum-v1"
test "$4" = "24"
test "$5" = "--verum"
test "$6" = "$EXPECTED_RUNTIME"
# read returns nonzero on EOF without a final newline.
token=''
IFS= read -r token || :
test "$token" = '0123456789abcdefghijklmn'
printf '%s\n' "$@"
exit 37
"#,
    )
    .unwrap();
    fs::set_permissions(&install.studio, fs::Permissions::from_mode(0o700)).unwrap();
    let token = "0123456789abcdefghijklmn";
    let output = install
        .command()
        .env("EXPECTED_RUNTIME", &install.runtime.canonicalize().unwrap())
        .env(
            "VERUM_STUDIO_TOKEN",
            "wrong-env-credential-not-for-the-worker",
        )
        .env("VERUM_STUDIO_PUBLIC_ORIGIN", "https://unexpected.example")
        .args([
            "--token",
            token,
            "--host",
            "127.0.0.1",
            "--port",
            "4321",
            "--codex",
            "my codex",
            "--agy",
            "my agy",
            "--proof",
            "my proof",
            "--public-origin",
            "https://first.example,https://second.example",
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(37));
    let args = std::str::from_utf8(&output.stdout).unwrap();
    assert!(!args.contains(token));
    assert!(!args.contains("unexpected.example"));
    for pair in [
        "--port\n4321\n",
        "--host\n127.0.0.1\n",
        "--codex\nmy codex\n",
        "--agy\nmy agy\n",
        "--proof\nmy proof\n",
        "--public-origin\nhttps://first.example\n--public-origin\nhttps://second.example\n",
    ] {
        assert!(args.contains(pair));
    }
}
