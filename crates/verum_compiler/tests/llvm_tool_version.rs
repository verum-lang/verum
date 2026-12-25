//! Host tool selection is independent of any LLVM installed on the test host.
#![cfg(unix)]
#[path = "../src/phases/linking/llvm_tool.rs"]
mod llvm_tool;
use std::{fs, io, os::unix::fs::PermissionsExt, path::Path};

fn tool(path: &Path, banner: &str, status: u8) {
    fs::write(
        path,
        format!("#!/bin/sh\nprintf '%s\\n' '{banner}'\nexit {status}\n"),
    )
    .unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

#[test]
fn stale_pin_never_falls_through_to_path() {
    let dir = tempfile::tempdir().unwrap();
    let pin = dir.path().join("sdk");
    fs::create_dir(&pin).unwrap();
    let search = dir.path().as_os_str();
    let lookup = || llvm_tool::resolve("llc", "23.1.8", Some(&pin), search);
    let good = dir.path().join("llc-23");
    tool(&good, "LLVM version 23.1.8", 0);
    assert_eq!(lookup().unwrap_err().kind(), io::ErrorKind::NotFound);
    for banner in [
        "LLVM version 21.1.8",
        "LLVM version 23.1.80",
        "LLVM version 23.1.8git",
        "23.1.8",
        "LLVM version 23.1.8\nLLVM version 21.1.8",
    ] {
        tool(&pin.join("llc"), banner, 0);
        assert_eq!(lookup().unwrap_err().kind(), io::ErrorKind::InvalidData);
    }
    tool(&pin.join("llc"), "LLVM version 23.1.8", 1);
    assert_eq!(lookup().unwrap_err().kind(), io::ErrorKind::InvalidData);
    assert_eq!(
        llvm_tool::resolve("llc", "23.1.8", None, search).unwrap(),
        good
    );
    tool(&pin.join("llc"), "  LLVM version 23.1.8", 0);
    assert_eq!(lookup().unwrap(), pin.join("llc"));
}
