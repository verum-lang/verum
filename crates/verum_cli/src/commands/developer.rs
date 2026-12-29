//! Developer-tool hand-off after CLI argument and project policy checks.
//! Only the launching CLI knows the path of the actual Verum executable.
//! No command here looks it up, re-parses argv, or exposes the Studio token.
#[cfg(feature = "embedded-ide")]
use super::{dap, lsp};
use super::studio;
use crate::error::Result;
use std::path::PathBuf;
use verum_common::{List, Maybe, Text};

#[cfg(feature = "embedded-ide")]
pub use verum_lsp::lsp_config::PinnedRuntime;

/// Resolved absolute path to the launching `verum` executable for portable
/// builds compiled without `verum_lsp` (T6608).
#[cfg(not(feature = "embedded-ide"))]
#[derive(Debug, Clone)]
pub struct PinnedRuntime(PathBuf);

#[cfg(not(feature = "embedded-ide"))]
impl PinnedRuntime {
    pub fn from_absolute(path: PathBuf) -> std::io::Result<Self> {
        if !path.is_absolute() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "runtime executable path must be absolute",
            ));
        }
        Ok(Self(path))
    }

    pub fn path(&self) -> &std::path::Path {
        &self.0
    }
}

pub enum DeveloperTool {
    Studio {
        runtime: PinnedRuntime,
        workspace: PathBuf,
        port: u16,
        codex: PathBuf,
        agy: PathBuf,
        proof: PathBuf,
        host: Text,
        public_origins: List<Text>,
        token: Maybe<Text>,
    },
    #[cfg(feature = "embedded-ide")]
    Lsp {
        transport: lsp::Transport,
        /// Existing clients configure their own tools. A host that supplies a
        /// runtime has exclusive authority over both formatting and linting.
        runtime: Maybe<PinnedRuntime>,
    },
    /// The debug adapter compiles to VBC directly and needs no child CLI.
    #[cfg(feature = "embedded-ide")]
    Dap(dap::Transport),
}

impl DeveloperTool {
    pub fn run(self) -> Result<()> {
        match self {
            #[cfg(feature = "embedded-ide")]
            Self::Dap(transport) => dap::execute(transport),
            #[cfg(feature = "embedded-ide")]
            Self::Lsp { transport, runtime } => lsp::serve(transport, runtime),
            Self::Studio {
                runtime,
                workspace,
                port,
                codex,
                agy,
                proof,
                host,
                public_origins,
                token,
            } => studio::launch(
                runtime, workspace, port, codex, agy, proof, host, public_origins, token,
            ),
        }
    }
}
