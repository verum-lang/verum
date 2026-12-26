//! Private launcher protocol. Only the CLI decides the effective Studio
//! settings. Session credentials travel on stdin, never in delegated argv.
use anyhow::{Context, Result, ensure};
use std::ffi::OsString;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use verum_common::Text;
use verum_lsp::library_metadata::LibraryMetadata;

pub struct Host {
    token_bytes: usize,
}

impl Host {
    pub fn parse(args: &mut impl Iterator<Item = OsString>) -> Result<Self> {
        let version = args.next().context("Missing Verum launcher version")?;
        ensure!(
            version == env!("CARGO_PKG_VERSION"),
            "Verum and Studio versions differ. Install the matching verum-studio beside Verum."
        );
        let identity = args.next().context("Missing Verum SDK identity")?;
        ensure!(
            identity == bake_identity(),
            "Verum and Studio use different standard libraries. Install the matching verum-studio and SDK."
        );
        let token_bytes = args
            .next()
            .and_then(|s| s.to_str()?.parse::<usize>().ok())
            .context("Missing or invalid Studio credential length")?;
        ensure!(token_bytes <= 1024 * 1024, "Oversized Studio credential");
        Ok(Self { token_bytes })
    }

    pub fn token(&self) -> Result<Option<Text>> {
        if self.token_bytes == 0 {
            return Ok(None);
        }
        let mut bytes = vec![0; self.token_bytes];
        std::io::stdin()
            .lock()
            .read_exact(&mut bytes)
            .context("Incomplete Studio credential on private channel")?;
        Ok(Some(
            Text::from_utf8(bytes).context("Invalid Studio credential encoding")?,
        ))
    }

    pub fn runtime(&self, runtime: &Path) -> Result<PathBuf> {
        ensure!(
            runtime.is_absolute(),
            "Studio requires the launcher's absolute Verum runtime path"
        );
        let exe = std::env::current_exe()?.canonicalize()?;
        let runtime = runtime
            .canonicalize()
            .context("Cannot resolve the Verum runtime")?;
        ensure!(
            runtime.is_file() && runtime != exe && runtime.parent() == exe.parent(),
            "The Verum runtime must be a separate executable beside Studio"
        );
        Ok(runtime)
    }
}

pub fn default_runtime() -> Result<PathBuf> {
    let exe = std::env::current_exe()?.canonicalize()?;
    let runtime = exe.with_file_name(format!("verum{}", std::env::consts::EXE_SUFFIX));
    // The local language service also works without an installed CLI. Keep a
    // pinned path for external jobs so they cannot run a workspace impostor.
    match runtime.symlink_metadata() {
        Ok(meta) => ensure!(
            meta.is_file() && runtime != exe,
            "Invalid adjacent Verum runtime"
        ),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(e).context("Cannot inspect adjacent Verum runtime"),
    }
    Ok(runtime)
}

#[cfg(feature = "release-sdk")]
fn bake_identity() -> &'static str {
    verum_compiler::embedded_stdlib_vbc::runtime_bake_identity().unwrap_or("bootstrap")
}

#[cfg(not(feature = "release-sdk"))]
fn bake_identity() -> &'static str {
    "bootstrap"
}

#[cfg(feature = "release-sdk")]
pub fn library() -> Result<Option<Arc<LibraryMetadata>>> {
    use verum_compiler::embedded_stdlib::{get_embedded_stdlib, source_archive_bytes};
    verum_compiler::embedded_stdlib_vbc::prepare_runtime()?;
    LibraryMetadata::from_release(
        verum_compiler::embedded_stdlib_metadata::runtime_metadata_bytes(),
        verum_compiler::embedded_stdlib_vbc::get_runtime_archive,
        source_archive_bytes(),
        |path| get_embedded_stdlib()?.get_file(path),
    )
}

#[cfg(not(feature = "release-sdk"))]
pub fn library() -> Result<Option<Arc<LibraryMetadata>>> {
    Ok(None)
}
