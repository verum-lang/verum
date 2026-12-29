//! Whole-command boundary for the separately installed formal verification /
//! proof worker (`verum-verify`) (T6608).
//!
//! Mirrors `native_worker.rs`: when the portable runtime binary is built
//! without `embedded-verify` (so it carries zero solver/verification C++
//! libraries or `__mod_init_func` constructors), verification, proof, audit,
//! certificate-replay, and solver-backed commands delegate cleanly to the
//! sibling `verum-verify` executable with a BLAKE3 handshake binding
//! `(CARGO_PKG_VERSION, TARGET, runtime_bake_identity, command_kind)`.
//!
//! Component lookup never consults `PATH`, the project directory, or symlinks.

use crate::{CliError, Commands, Result};
use std::ffi::OsString;
use verum_common::{List, Maybe};

const PREFIX: &str = "--verum-verify-v1=";

pub(crate) struct VerifyRequest(Maybe<blake3::Hash>);

impl VerifyRequest {
    pub(crate) fn take(argv: &mut List<OsString>) -> Result<Self> {
        let Some(value) = argv
            .get(1)
            .and_then(|a| a.to_str())
            .and_then(|s| s.strip_prefix(PREFIX))
        else {
            return Ok(Self(None));
        };
        if !cfg!(feature = "embedded-verify") {
            return Err(CliError::Custom(
                "verum-verify lacks embedded formal verification support".into(),
            ));
        }
        let digest = blake3::Hash::from_hex(value)
            .map_err(|_| CliError::InvalidArgument("invalid verum-verify request".into()))?;
        argv.remove(1);
        Ok(Self(Some(digest)))
    }

    pub(crate) fn dispatch(&self, command: Option<&Commands>) -> Result<()> {
        let needs_verify = command.is_some_and(Self::command_requires_verify_worker);
        if !needs_verify {
            if self.0.is_some() {
                return Err(CliError::InvalidArgument(
                    "verum-verify request routed to non-verification command".into(),
                ));
            }
            return Ok(());
        }
        if cfg!(feature = "embedded-verify") && self.0.is_none() {
            return Ok(());
        }
        let receipt =
            verum_compiler::embedded_stdlib_vbc::runtime_bake_identity().ok_or_else(|| {
                CliError::Custom("verum-verify requires a verified standard library".into())
            })?;
        let mut digest = blake3::Hasher::new_derive_key("verum verify command v1");
        for field in [env!("CARGO_PKG_VERSION"), env!("TARGET"), receipt, "verify"] {
            digest.update(field.as_bytes());
            digest.update(&[0]);
        }
        let binding = digest.finalize();
        if let Some(expected) = self.0 {
            if binding != expected {
                return Err(CliError::InvalidArgument(
                    "verum-verify component or standard library identity changed".into(),
                ));
            }
            return Ok(());
        }
        let runtime = std::env::current_exe()?;
        let mut cmd = crate::commands::component::sibling(&runtime, "verum-verify")?;
        cmd.arg(format!("{PREFIX}{binding}"))
            .args(std::env::args_os().skip(1));
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            Err(CliError::Custom(format!(
                "cannot execute verum-verify: {}",
                cmd.exec()
            )))
        }
        #[cfg(not(unix))]
        {
            let status = cmd.status()?;
            std::process::exit(status.code().unwrap_or(1))
        }
    }

    fn command_requires_verify_worker(command: &Commands) -> bool {
        matches!(
            command,
            Commands::Verify { .. }
                | Commands::Audit { .. }
                | Commands::Export { .. }
                | Commands::ExportProofs { .. }
                | Commands::Extract { .. }
                | Commands::CertReplay { .. }
                | Commands::CacheClosure { .. }
                | Commands::ProofDraft { .. }
                | Commands::ProofRepl { .. }
                | Commands::Tactic { .. }
                | Commands::LlmTactic { .. }
                | Commands::DocRender { .. }
                | Commands::Cubical { .. }
                | Commands::ForeignImport { .. }
                | Commands::Benchmark { .. }
                | Commands::CogRegistry { .. }
                | Commands::SmtInfo { .. }
                | Commands::Lsp { .. }
                | Commands::Dap { .. }
                | Commands::Arch {
                    cmd: crate::ArchCommands::Explain { .. }
                        | crate::ArchCommands::Catalog { .. }
                        | crate::ArchCommands::Check { .. },
                }
        )
    }
}
