//! The portable launcher only delegates verification/proof commands to the
//! installed sibling `verum-verify`. These process probes isolate the directory
//! containing the CLI without altering it (T6608).
#![cfg(not(feature = "embedded-verify"))]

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
    verify: PathBuf,
    project: PathBuf,
}

impl Install {
    fn new() -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let bin = tmp.path().join("Verum portable");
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
        let verify = bin.join(format!("verum-verify{}", std::env::consts::EXE_SUFFIX));
        Self {
            _tmp: tmp,
            runtime,
            verify,
            project,
        }
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(&self.runtime);
        command
            .args(args)
            .current_dir(&self.project)
            .env("HOME", self._tmp.path())
            .env("USERPROFILE", self._tmp.path())
            .env("PATH", &self.project);
        command
    }
}

#[test]
fn does_not_search_for_verify_worker_in_workspace_or_path_and_rejects_symlinks() {
    let install = Install::new();
    let impostor = install.project.join(install.verify.file_name().unwrap());
    link_or_copy(&install.runtime, &impostor);

    // Missing sibling or directory at sibling path must fail closed without
    // picking up the workspace/PATH impostor.
    for make_dir in [false, true] {
        if make_dir {
            fs::create_dir(&install.verify).unwrap();
        }
        let output = install.command(&["verify"]).output().unwrap();
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert!(!output.status.success(), "{output:?}");
        assert!(
            stderr.contains("verum-verify"),
            "expected actionable verum-verify diagnostic, got: {stderr}"
        );
    }

    #[cfg(unix)]
    {
        fs::remove_dir(&install.verify).unwrap();
        std::os::unix::fs::symlink(&impostor, &install.verify).unwrap();
        let output = install.command(&["verify"]).output().unwrap();
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert!(!output.status.success(), "{output:?}");
        assert!(
            stderr.contains("no links") || stderr.contains("verum-verify"),
            "expected symlink rejection, got: {stderr}"
        );
    }
}

#[test]
fn rejects_incoming_verify_handshake_on_portable_runtime_without_embedded_verify() {
    let install = Install::new();
    let output = install
        .command(&[
            "--verum-verify-v1=0000000000000000000000000000000000000000000000000000000000000000",
            "verify",
        ])
        .output()
        .unwrap();
    let stderr = std::str::from_utf8(&output.stderr).unwrap();
    assert!(!output.status.success());
    assert!(
        stderr.contains("verum-verify lacks embedded formal verification support"),
        "expected fail-closed capability error, got: {stderr}"
    );
}
