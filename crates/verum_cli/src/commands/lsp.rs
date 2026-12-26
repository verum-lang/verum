// LSP (Language Server Protocol) command
// Provides IDE integration with real-time type checking, CBGR cost hints,
// refinement validation, and counterexample generation via SMT solver
//

// This module is a thin CLI wrapper that delegates to the verum_lsp crate for all LSP functionality.

mod endpoints;

use crate::error::{CliError, Result};
use crate::ui;

use tokio::io::{AsyncRead, AsyncWrite};
use tokio::net::TcpListener;
use tower_lsp::Server;
use tracing_subscriber::{layer::SubscriberExt, util::SubscriberInitExt};
use verum_lsp::lsp_config::PinnedRuntime;

fn build_verum_service(
    executable: Option<PinnedRuntime>,
) -> Result<(
    tower_lsp::LspService<verum_lsp::Backend>,
    tower_lsp::ClientSocket,
)> {
    Ok(verum_lsp::service::service_with_runtime(
        release_library()?,
        executable,
    ))
}

pub(crate) fn release_library()
-> Result<Option<std::sync::Arc<verum_lsp::library_metadata::LibraryMetadata>>> {
    static LIBRARY: std::sync::OnceLock<
        std::result::Result<
            Option<std::sync::Arc<verum_lsp::library_metadata::LibraryMetadata>>,
            String,
        >,
    > = std::sync::OnceLock::new();
    LIBRARY
        .get_or_init(|| {
            let bytes = verum_compiler::embedded_stdlib_metadata::runtime_metadata_bytes();
            if bytes.is_empty() {
                return Ok(None);
            }
            verum_lsp::library_metadata::LibraryMetadata::decode_static_with_archive(
                bytes,
                Some(verum_compiler::embedded_stdlib_vbc::get_runtime_archive),
            )
            .and_then(|library| {
                use verum_compiler::embedded_stdlib::{get_embedded_stdlib, source_archive_bytes};
                let bytes = source_archive_bytes();
                if bytes.is_empty() {
                    return Ok(library);
                }
                library.with_sources(verum_lsp::library_source::LibrarySources::new(
                    bytes,
                    |path| get_embedded_stdlib()?.get_file(path),
                ))
            })
            .map(Some)
            .map_err(|error| error.to_string())
        })
        .clone()
        .map_err(CliError::Custom)
}

/// LSP transport mode
#[derive(Debug, Clone, Copy)]
pub enum Transport {
    Stdio,
    Socket(u16),
    Pipe,
}

/// Start the selected transport with the host's runtime policy.
pub(super) fn serve(transport: Transport, executable: Option<PinnedRuntime>) -> Result<()> {
    ui::info("Starting Verum Language Server");

    // Surface inert manifest [lsp] section. The CLI's LspConfig
    // (in config.rs) carries `enable_cost_hints`, `validation_mode`,
    // `auto_import`, `format_on_save` from the [lsp] table in
    // verum.toml — but `verum_lsp` operates with its own
    // `verum_lsp::LspConfig` populated from `initializationOptions`
    // sent by the editor via LSP. The CLI's manifest [lsp] table
    // doesn't propagate to the running server today; embedders
    // setting `[lsp].format_on_save = true` in verum.toml saw zero
    // observable effect because format_on_save is an editor-side
    // preference in standard LSP clients.
    //

    // Surface the values via tracing::debug! at command entry,
    // gated on any non-default value, so the request is audible
    // until manifest [lsp] → verum_lsp::LspConfig integration
    // lands. A missing manifest is not an error — `verum lsp` can
    // run outside a Verum project for stand-alone IDE use.
    if let Ok(dir) = crate::config::Manifest::find_manifest_dir() {
        let path = crate::config::Manifest::manifest_path(&dir);
        if let Ok(manifest) = crate::config::Manifest::from_file(&path) {
            let cli_lsp = &manifest.lsp;
            if !cli_lsp.enable_cost_hints
                || cli_lsp.validation_mode.as_str() != "incremental"
                || !cli_lsp.auto_import
                || cli_lsp.format_on_save
            {
                tracing::debug!(
                    "manifest [lsp]: enable_cost_hints={}, validation_mode={:?}, \
                     auto_import={}, format_on_save={} — these fields land on the \
                     manifest but verum_lsp consults its own LspConfig populated \
                     from editor-sent initializationOptions; manifest → server \
                     propagation is forward-looking",
                    cli_lsp.enable_cost_hints,
                    cli_lsp.validation_mode.as_str(),
                    cli_lsp.auto_import,
                    cli_lsp.format_on_save,
                );
            }
        }
    }

    init_logging();
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()
        .map_err(|e| CliError::Custom(format!("Failed to create async runtime: {}", e)))?;
    match transport {
        Transport::Stdio => {
            ui::debug("Using stdio transport");
            runtime.block_on(run_lsp_server(executable))?;
        }
        Transport::Socket(port) => {
            ui::debug(&format!("Using TCP socket on port {}", port));
            runtime.block_on(run_lsp_server_socket(port, executable))?;
        }
        Transport::Pipe => {
            ui::debug("Using named pipe transport");
            runtime.block_on(run_lsp_server_pipe(executable))?;
        }
    }
    ui::info("Verum Language Server stopped");
    Ok(())
}

/// Initialize logging for the LSP server
fn init_logging() {
    // Log to a file since stdout/stderr are used by LSP protocol
    let log_file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open("/tmp/verum-lsp.log")
        .ok();

    if let Some(file) = log_file {
        let _ = tracing_subscriber::registry()
            .with(
                tracing_subscriber::fmt::layer()
                    .with_writer(std::sync::Arc::new(file))
                    .with_ansi(false),
            )
            .try_init();
    }
}

/// Run the LSP server asynchronously
async fn run_lsp_server(executable: Option<PinnedRuntime>) -> Result<()> {
    tracing::info!("Starting Verum Language Server via CLI");

    let (service, socket) = build_verum_service(executable)?;

    Server::new(tokio::io::stdin(), tokio::io::stdout(), socket)
        .serve(service)
        .await;

    tracing::info!("Verum Language Server stopped");
    Ok(())
}

fn endpoint_error(operation: &str, address: &str, error: std::io::Error) -> CliError {
    let message = format!("Failed to {operation} LSP endpoint {address}: {error}");
    tracing::error!("{message}");
    CliError::Io(std::io::Error::new(error.kind(), message))
}

fn retry_accept(error: &std::io::Error) -> bool {
    use std::io::ErrorKind;
    matches!(
        error.kind(),
        ErrorKind::Interrupted | ErrorKind::ConnectionAborted | ErrorKind::ConnectionReset
    )
}

async fn run_lsp_server_socket(port: u16, executable: Option<PinnedRuntime>) -> Result<()> {
    let listener = TcpListener::bind(("127.0.0.1", port))
        .await
        .map_err(|error| endpoint_error("bind", &format!("127.0.0.1:{port}"), error))?;
    let address = listener.local_addr()?.to_string();
    tracing::info!("LSP server listening on {address}");
    ui::info(&format!("LSP server listening on {address}"));
    loop {
        match listener.accept().await {
            Ok((stream, addr)) => {
                tracing::info!("Accepted connection from {addr}");
                serve_connection(stream, executable.clone());
            }
            Err(error) if retry_accept(&error) => continue,
            Err(error) => return Err(endpoint_error("accept on", &address, error)),
        }
    }
}

fn serve_connection<S>(stream: S, executable: Option<PinnedRuntime>)
where
    S: AsyncRead + AsyncWrite + Unpin + Send + 'static,
{
    tokio::spawn(async move {
        if let Err(error) = handle_lsp_connection(stream, executable).await {
            tracing::error!("Error handling LSP connection: {error}");
        }
    });
}

/// Handle a single LSP connection over a stream
async fn handle_lsp_connection<S>(
    stream: S,
    executable: Option<PinnedRuntime>,
) -> std::io::Result<()>
where
    S: AsyncRead + AsyncWrite + Unpin + Send + 'static,
{
    let (read, write) = tokio::io::split(stream);

    let (service, socket) = build_verum_service(executable).map_err(std::io::Error::other)?;

    Server::new(read, write, socket).serve(service).await;

    Ok(())
}

#[cfg(unix)]
async fn run_lsp_server_pipe(executable: Option<PinnedRuntime>) -> Result<()> {
    use tokio::signal::unix::{SignalKind, signal};
    const ADDRESS: &str = "/tmp/verum-lsp.sock";

    // Install the shutdown channels before publishing a socket in the filesystem.
    let mut interrupt = signal(SignalKind::interrupt())?;
    let mut terminate = signal(SignalKind::terminate())?;
    let listener = endpoints::UnixEndpoint::bind(std::path::Path::new(ADDRESS))
        .map_err(|error| endpoint_error("bind", ADDRESS, error))?;
    tracing::info!("LSP server listening on {ADDRESS}");
    ui::info(&format!("LSP server listening on {ADDRESS}"));

    let result = loop {
        tokio::select! {
            _ = interrupt.recv() => break Ok(()),
            _ = terminate.recv() => break Ok(()),
            accepted = listener.accept() => match accepted {
                Ok(stream) => serve_connection(stream, executable.clone()),
                Err(error) if retry_accept(&error) => continue,
                Err(error) => break Err(endpoint_error("accept on", ADDRESS, error)),
            }
        }
    };
    let cleanup = listener
        .close()
        .map_err(|error| endpoint_error("remove", ADDRESS, error));
    result.and(cleanup)
}

#[cfg(windows)]
async fn run_lsp_server_pipe(executable: Option<PinnedRuntime>) -> Result<()> {
    const ADDRESS: &str = r"\\.\pipe\verum-lsp";
    let mut listener = endpoints::WindowsEndpoint::bind(ADDRESS)
        .map_err(|error| endpoint_error("create", ADDRESS, error))?;
    tracing::info!("LSP server listening on {ADDRESS}");
    ui::info(&format!("LSP server listening on {ADDRESS}"));
    loop {
        let stream = listener
            .accept()
            .await
            .map_err(|error| endpoint_error("accept on", ADDRESS, error))?;
        serve_connection(stream, executable.clone());
    }
}
