//! Component lookup never consults the project, PATH or installer state.
use crate::error::{CliError, Result};
use std::path::Path;
use std::process::Command;

/// Only a real sibling of the resolved runtime can launch. The installation
/// directory itself is a trust boundary shared with the running executable.
pub(crate) fn sibling(runtime: &Path, name: &str) -> Result<Command> {
    if !runtime.is_absolute()
        || !matches!(name, "verum-studio" | "verum-aot" | "verum-verify")
    {
        return Err(CliError::Custom(
            "Invalid Verum component path or name".into(),
        ));
    }
    let runtime = runtime
        .canonicalize()
        .map_err(|e| CliError::Custom(format!("Cannot resolve the Verum executable: {e}")))?;
    let name = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    let path = runtime.with_file_name(&name);
    let metadata = path.symlink_metadata().map_err(|e| {
        CliError::Custom(format!(
            "Cannot find {name} at {}: {e}. Install the matching {name} beside Verum.",
            path.display()
        ))
    })?;
    if path == runtime || !metadata.is_file() || is_link(&metadata) {
        return Err(CliError::Custom(format!(
            "Expected a separate regular {name} executable at {} (no links)",
            path.display()
        )));
    }
    Ok(Command::new(path))
}

#[cfg(windows)]
fn is_link(meta: &std::fs::Metadata) -> bool {
    use std::os::windows::fs::MetadataExt;
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
    meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0
}

#[cfg(not(windows))]
fn is_link(meta: &std::fs::Metadata) -> bool {
    meta.is_symlink()
}
