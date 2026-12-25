// LSP (Language Server Protocol) command
// Provides IDE integration with real-time type checking, CBGR cost hints,
// refinement validation, and counterexample generation via SMT solver
//

// This module is a thin CLI wrapper that delegates to the verum_lsp crate for all LSP functionality.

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
            runtime.block_on(run_lsp_server_socket(port, executable));
        }
        Transport::Pipe => {
            ui::debug("Using named pipe transport");
            runtime.block_on(run_lsp_server_pipe(executable));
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

/// Run the LSP server asynchronously with TCP socket transport
async fn run_lsp_server_socket(port: u16, executable: Option<PinnedRuntime>) {
    tracing::info!("Starting Verum Language Server on TCP port {}", port);

    // Bind to localhost
    let listener = match TcpListener::bind(("127.0.0.1", port)).await {
        Ok(listener) => {
            tracing::info!("LSP server listening on 127.0.0.1:{}", port);
            ui::info(&format!("LSP server listening on 127.0.0.1:{}", port));
            listener
        }
        Err(e) => {
            tracing::error!("Failed to bind to port {}: {}", port, e);
            eprintln!("Error: Failed to bind to port {}: {}", port, e);
            return;
        }
    };

    loop {
        // Accept incoming connections
        let (stream, addr) = match listener.accept().await {
            Ok((stream, addr)) => {
                tracing::info!("Accepted connection from {}", addr);
                (stream, addr)
            }
            Err(e) => {
                tracing::error!("Failed to accept connection: {}", e);
                continue;
            }
        };

        // Handle each connection in a separate task
        let host = executable.clone();
        tokio::spawn(async move {
            tracing::info!("Handling LSP client from {}", addr);

            if let Err(e) = handle_lsp_connection(stream, host).await {
                tracing::error!("Error handling connection from {}: {}", addr, e);
            }

            tracing::info!("Client {} disconnected", addr);
        });
    }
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

/// Run the LSP server asynchronously with Unix domain socket (named pipe) transport
#[cfg(unix)]
async fn run_lsp_server_pipe(executable: Option<PinnedRuntime>) {
    use std::fs;
    use tokio::net::UnixListener;

    let socket_path = "/tmp/verum-lsp.sock";

    tracing::info!(
        "Starting Verum Language Server on Unix socket {}",
        socket_path
    );

    // Remove old socket file if it exists
    let _ = fs::remove_file(socket_path);

    // Bind to Unix domain socket
    let listener = match UnixListener::bind(socket_path) {
        Ok(listener) => {
            tracing::info!("LSP server listening on {}", socket_path);
            ui::info(&format!("LSP server listening on {}", socket_path));
            listener
        }
        Err(e) => {
            tracing::error!("Failed to bind to {}: {}", socket_path, e);
            eprintln!("Error: Failed to bind to {}: {}", socket_path, e);
            return;
        }
    };

    // Ensure socket is cleaned up on exit
    let socket_path_cleanup = socket_path.to_string();
    let cleanup = move || {
        let _ = fs::remove_file(&socket_path_cleanup);
    };

    // Register cleanup handler
    let cleanup_clone = cleanup.clone();
    if let Err(e) = ctrlc::set_handler(move || {
        cleanup_clone();
        std::process::exit(0);
    }) {
        tracing::warn!("Failed to set Ctrl-C handler: {}", e);
    }

    loop {
        // Accept incoming connections
        let (stream, addr) = match listener.accept().await {
            Ok((stream, addr)) => {
                tracing::info!("Accepted connection from {:?}", addr);
                (stream, addr)
            }
            Err(e) => {
                tracing::error!("Failed to accept connection: {}", e);
                continue;
            }
        };

        // Handle each connection in a separate task
        let host = executable.clone();
        tokio::spawn(async move {
            tracing::info!("Handling LSP client from {:?}", addr);

            if let Err(e) = handle_lsp_connection(stream, host).await {
                tracing::error!("Error handling connection from {:?}: {}", addr, e);
            }

            tracing::info!("Client {:?} disconnected", addr);
        });
    }
}

/// Run the LSP server asynchronously with Windows named pipe transport
#[cfg(windows)]
async fn run_lsp_server_pipe(executable: Option<PinnedRuntime>) {
    use tokio::net::windows::named_pipe::ServerOptions;

    let pipe_name = r"\\.\pipe\verum-lsp";

    tracing::info!("Starting Verum Language Server on named pipe {}", pipe_name);
    ui::info(&format!("LSP server listening on {}", pipe_name));

    loop {
        // Create named pipe server
        let server = match ServerOptions::new()
            .first_pipe_instance(true)
            .create(pipe_name)
        {
            Ok(server) => {
                tracing::info!("Created named pipe instance");
                server
            }
            Err(e) => {
                tracing::error!("Failed to create named pipe: {}", e);
                eprintln!("Error: Failed to create named pipe: {}", e);
                return;
            }
        };

        // Wait for client connection
        if let Err(e) = server.connect().await {
            tracing::error!("Failed to connect to client: {}", e);
            continue;
        }

        tracing::info!("Client connected to named pipe");

        // Handle the connection in a separate task
        let host = executable.clone();
        tokio::spawn(async move {
            if let Err(e) = handle_lsp_connection(server, host).await {
                tracing::error!("Error handling named pipe connection: {}", e);
            }

            tracing::info!("Named pipe client disconnected");
        });
    }
}
