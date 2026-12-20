use anyhow::{Context, Result, bail};
use std::path::PathBuf;
use verum_common::Text;
use verum_workbench::{Config, server::ServeOptions};

#[tokio::main]
async fn main() -> Result<()> {
    let mut config = Config {
        workspace: std::env::current_dir()?,
        verum: PathBuf::from("verum"),
        proof: PathBuf::from("verum-source-replay"),
        codex: PathBuf::from("codex"),
        port: 0,
    };
    let mut options = ServeOptions::default();
    let mut args = std::env::args().skip(1);
    let mut library = None;
    let mut agy = PathBuf::from("agy");
    while let Some(arg) = args.next() {
        if matches!(arg.as_str(), "--help" | "-h") {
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
        match arg.as_str() {
            "--workspace" => config.workspace = value.into(),
            "--verum" => config.verum = value.into(),
            "--proof" => config.proof = value.into(),
            "--codex" => config.codex = value.into(),
            "--agy" => agy = value.into(),
            "--host" => options.host = Text::from(value),
            "--port" => config.port = value.parse()?,
            "--public-origin" => options.public_origins.push(Text::from(value)),
            "--token" => options.token = Some(Text::from(value)),
            "--stdlib-metadata" => {
                library = Some(verum_lsp::library_metadata::LibraryMetadata::load(
                    std::path::Path::new(&value),
                )?)
            }
            _ => bail!("Unknown option {arg}"),
        }
    }
    verum_workbench::server::serve_with_options(config, library, agy, options).await
}
