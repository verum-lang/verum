//! Resolution of host tools that consume LLVM bitcode.
use std::{
    env::{consts::EXE_SUFFIX, split_paths},
    ffi::OsStr,
    io,
    path::{Path, PathBuf},
    process::Command,
};

fn reports_release(stdout: &[u8], expected: &str) -> bool {
    let Ok(text) = std::str::from_utf8(stdout) else {
        return false;
    };
    let mut versions = text.lines().filter_map(|line| {
        let (_, right) = line.split_once("LLVM version ")?;
        right.split_ascii_whitespace().next()
    });
    versions.next() == Some(expected) && versions.next().is_none()
}

pub(super) fn resolve(
    name: &str,
    expected: &str,
    pinned: Option<&Path>,
    search: &OsStr,
) -> io::Result<PathBuf> {
    let major = expected.split('.').next().unwrap_or(expected);
    let names = [
        format!("{name}{EXE_SUFFIX}"),
        format!("{name}-{major}{EXE_SUFFIX}"),
    ];
    let mut mismatch = None;
    let dirs = pinned
        .into_iter()
        .map(PathBuf::from)
        .chain(split_paths(search).filter(|p| pinned.is_none() && !p.as_os_str().is_empty()));
    for dir in dirs {
        for candidate in &names {
            let tool = dir.join(candidate);
            if !tool.is_file() {
                continue;
            }
            // A relative command name could be resolved again against a
            // different PATH once the invocation changes its working directory.
            let tool = std::path::absolute(tool)?;
            let output = Command::new(&tool).arg("--version").output();
            if let Ok(o) = output
                && o.status.success()
                && reports_release(&o.stdout, expected)
            {
                return Ok(tool);
            }
            mismatch.get_or_insert(tool);
        }
    }
    let source = pinned.map_or_else(|| "PATH".to_owned(), |d| d.display().to_string());
    match mismatch {
        Some(tool) => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "{} did not report LLVM {expected}. Install matching {name} in {source}",
                tool.display()
            ),
        )),
        None => Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!(
                "Missing {name} for LLVM {expected} in {source}. Set VERUM_LLVM_BIN_DIR to the matching bin directory"
            ),
        )),
    }
}
