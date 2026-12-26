//! Developer-tool hand-off after CLI argument and project policy checks.
//! Only the launching CLI knows the path of the actual Verum executable.
//! No command here looks it up, re-parses argv, or exposes the Studio token.
use super::{dap, lsp, studio};
use crate::error::Result;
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
            } => studio::launch(
                runtime, workspace, port, codex, agy, proof, host, public_origins, token,
            ),
        }
    }
}
