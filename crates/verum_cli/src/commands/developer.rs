//! In-process hand-off after CLI argument and project policy checks.
//! Only the launching CLI knows the path of the actual Verum executable.
//! No command here looks it up, re-parses argv, or exposes the Studio token.
use super::{dap, lsp};
use crate::error::{CliError, Result};
use std::path::PathBuf;
use verum_common::{List, Maybe, Text};
pub use verum_lsp::lsp_config::PinnedRuntime;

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
    Lsp {
        transport: lsp::Transport,
        /// Existing clients configure their own tools. A host that supplies a
        /// runtime has exclusive authority over both formatting and linting.
        runtime: Maybe<PinnedRuntime>,
    },
    /// The debug adapter compiles to VBC directly and needs no child CLI.
    Dap(dap::Transport),
}

impl DeveloperTool {
    pub fn run(self) -> Result<()> {
        match self {
            Self::Dap(transport) => dap::execute(transport),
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
            } => {
                let config = verum_workbench::Config {
                    workspace,
                    port,
                    codex,
                    proof,
                    verum: runtime.path().to_owned(),
                };
                let options = verum_workbench::server::ServeOptions {
                    host,
                    public_origins,
                    token,
                };
                tokio::runtime::Runtime::new()
                    .map_err(|e| CliError::Custom(e.to_string()))?
                    .block_on(verum_workbench::server::serve_with_options(
                        config,
                        lsp::release_library()?,
                        agy,
                        options,
                    ))
                    .map_err(|e| CliError::Custom(e.to_string()))
            }
        }
    }
}
