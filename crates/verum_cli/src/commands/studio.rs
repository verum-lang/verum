//! Studio is either linked directly, or installed beside the runtime.
//! Both paths receive the already parsed CLI policy and the real runtime.
use crate::error::{CliError, Result};
use std::path::PathBuf;
use verum_common::{List, Maybe, Text};
use verum_lsp::lsp_config::PinnedRuntime;

pub(super) fn launch(
    runtime: PinnedRuntime,
    workspace: PathBuf,
    port: u16,
    codex: PathBuf,
    agy: PathBuf,
    proof: PathBuf,
    host: Text,
    public_origins: List<Text>,
    token: Maybe<Text>,
) -> Result<()> {
    // The launcher protocol reserves zero bytes for an omitted credential.
    // Keep an explicit empty value distinct in both layouts. The server owns
    // all other token policy.
    if token.as_deref().is_some_and(|value| value.trim().is_empty()) {
        return Err(CliError::Custom(
            "Studio session token must not be empty. Omit --token and unset VERUM_STUDIO_TOKEN to generate one.".into(),
        ));
    }
    #[cfg(feature = "embedded-studio")]
    {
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
                super::lsp::release_library()?,
                agy,
                options,
            ))
            .map_err(|e| CliError::Custom(e.to_string()))
    }
    #[cfg(not(feature = "embedded-studio"))]
    {
        let mut command = super::component::sibling(runtime.path(), "verum-studio")?;
        command
            .arg("--from-verum-v1")
            .arg(env!("CARGO_PKG_VERSION"))
            .arg(
                verum_compiler::embedded_stdlib_vbc::runtime_bake_identity().unwrap_or("bootstrap"),
            )
            .arg(token.as_deref().map_or(0, str::len).to_string())
            .arg("--verum")
            .arg(runtime.path())
            .arg("--workspace")
            .arg(workspace)
            .arg("--port")
            .arg(port.to_string())
            .arg("--host")
            .arg(host.as_str())
            .arg("--codex")
            .arg(codex)
            .arg("--agy")
            .arg(agy)
            .arg("--proof")
            .arg(proof);
        for origin in public_origins {
            command.arg("--public-origin").arg(origin.as_str());
        }
        // Clap already merged the environment and explicit options. Never
        // append the default origins again or leak a token into child argv.
        command
            .env_remove("VERUM_STUDIO_TOKEN")
            .env_remove("VERUM_STUDIO_HOST")
            .env_remove("VERUM_STUDIO_PUBLIC_ORIGIN");
        delegated::run(command, token.as_deref())
    }
}

#[cfg(not(feature = "embedded-studio"))]
mod delegated {
    use super::*;
    use std::io::Write;
    use std::path::Path;
    use std::process::{Command, Stdio};

    fn launch_error(command: &Command, error: std::io::Error) -> CliError {
        CliError::Custom(format!(
            "Cannot start Verum Studio at {}: {error}",
            Path::new(command.get_program()).display()
        ))
    }

    #[cfg(unix)]
    pub(super) fn run(mut command: Command, token: Option<&str>) -> Result<()> {
        use std::os::fd::OwnedFd;
        use std::os::unix::{net::UnixStream, process::CommandExt};
        // Replace the launcher. Signals, PID, terminal, and exit status now
        // belong to Studio. The private stream has no name or disk backing.
        let input = if let Some(token) = token {
            let (reader, mut writer) = UnixStream::pair()?;
            writer.set_nonblocking(true)?;
            writer.write_all(token.as_bytes()).map_err(|e| {
                CliError::Custom(format!(
                    "Cannot pass Studio token over the private channel: {e}"
                ))
            })?;
            Stdio::from(OwnedFd::from(reader))
        } else {
            Stdio::null()
        };
        let error = command.stdin(input).exec();
        Err(launch_error(&command, error))
    }

    #[cfg(not(unix))]
    pub(super) fn run(mut command: Command, token: Option<&str>) -> Result<()> {
        // Keep the same console and forward the child's exit code on Windows.
        command.stdin(if token.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        });
        let mut child = command.spawn().map_err(|e| launch_error(&command, e))?;
        if let Some(token) = token {
            let mut input = child.stdin.take().expect("piped Studio input");
            if let Err(error) = input.write_all(token.as_bytes()) {
                drop(input);
                let _ = child.kill();
                let _ = child.wait();
                return Err(CliError::Custom(format!(
                    "Cannot pass Studio token over the private channel: {error}"
                )));
            }
        }
        let status = child.wait().map_err(|e| launch_error(&command, e))?;
        if !status.success() {
            std::process::exit(status.code().unwrap_or(1));
        }
        Ok(())
    }
}
