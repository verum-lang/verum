mod launch;

use anyhow::{Context, Result, bail, ensure};
use std::ffi::OsString;
use std::path::PathBuf;
use verum_common::Text;
use verum_workbench::{Config, server::ServeOptions};

fn text(value: OsString) -> Result<Text> {
    value
        .into_string()
        .map(Text::from)
        .map_err(|_| anyhow::anyhow!("Expected UTF-8 option value"))
}

#[tokio::main]
async fn main() -> Result<()> {
    let mut config = Config {
        workspace: std::env::current_dir()?,
        verum: PathBuf::new(),
        proof: PathBuf::from("verum-source-replay"),
        codex: PathBuf::from("codex"),
        port: 0,
    };
    let mut args = std::env::args_os().skip(1).peekable();
    let host = if args.next_if(|arg| arg == "--from-verum-v1").is_some() {
        Some(launch::Host::parse(&mut args)?)
    } else {
        None
    };
    let mut options = if let Some(host) = &host {
        ServeOptions {
            host: "127.0.0.1".into(),
            public_origins: Default::default(),
            token: host.token()?,
        }
    } else {
        ServeOptions::default()
    };
    let mut metadata = None;
    let mut agy = PathBuf::from("agy");
    while let Some(arg) = args.next() {
        let arg = arg.to_str().context("Expected UTF-8 option name")?;
        if host.is_none() && matches!(arg, "--help" | "-h") {
            println!(
                "Verum Studio\n\
                 verum-studio [--workspace DIR] [--host IP_OR_HOST] [--port PORT] [--public-origin ORIGIN]... [--token TOKEN] [--verum EXE] [--proof EXE] [--codex EXE] [--agy EXE] [--stdlib-metadata FILE]\n\
                 Defaults to --host 127.0.0.1 (local loopback). Pass --host 0.0.0.0, ::, or a LAN/Tailscale/WireGuard IP for remote-node hosting, with --public-origin https://... when fronted by an HTTPS reverse proxy.\n\
                 Environment: VERUM_STUDIO_HOST, VERUM_STUDIO_PUBLIC_ORIGIN (comma-separated), VERUM_STUDIO_TOKEN (>= 24 chars).\n\
                 Use the .core_metadata artifact from the matching Verum release for library analysis."
            );
            return Ok(());
        }
        let value = args.next().context("Option requires a value")?;
        match arg {
            "--workspace" => config.workspace = value.into(),
            "--verum" => {
                ensure!(!value.is_empty(), "Missing Verum executable");
                config.verum = value.into();
            }
            "--proof" => config.proof = value.into(),
            "--codex" => config.codex = value.into(),
            "--agy" => agy = value.into(),
            "--host" => options.host = text(value)?,
            "--port" => config.port = text(value)?.parse()?,
            "--public-origin" => options.public_origins.push(text(value)?),
            "--token" if host.is_none() => options.token = Some(text(value)?),
            "--stdlib-metadata" if host.is_none() => metadata = Some(PathBuf::from(value)),
            _ => bail!("Unknown option {arg}"),
        }
    }
    config.verum = if let Some(host) = host {
        host.runtime(&config.verum)?
    } else if config.verum.as_os_str().is_empty() {
        launch::default_runtime()?
    } else {
        std::path::absolute(&config.verum)?
    };
    let library = match metadata {
        Some(path) => Some(verum_lsp::library_metadata::LibraryMetadata::load(&path)?),
        None => launch::library()?,
    };
    verum_workbench::server::serve_with_options(config, library, agy, options).await
}
