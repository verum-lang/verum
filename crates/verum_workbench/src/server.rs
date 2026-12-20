use crate::{Config, Studio};
use anyhow::{Context, Result, ensure};
use futures::stream;
use http_body_util::{BodyExt, Full, Limited, StreamBody, combinators::BoxBody};
use hyper::{
    Request, Response, StatusCode,
    body::{Bytes, Frame, Incoming},
    service::service_fn,
};
use hyper_util::rt::TokioIo;
use serde_json::{Value, json};
use std::{
    convert::Infallible,
    net::{IpAddr, Ipv4Addr, SocketAddr},
    sync::Arc,
    time::Duration,
};
use tokio::net::TcpListener;
use tokio::sync::broadcast;
use verum_common::{List, Text};

/// Minimum length (bytes) accepted for an explicit `--token` / `VERUM_STUDIO_TOKEN`.
pub const MIN_EXPLICIT_TOKEN_LEN: usize = 24;

/// Network binding and access options for [`serve_with_options`].
#[derive(Clone, Debug)]
pub struct ServeOptions {
    /// Interface IP or hostname to bind (`127.0.0.1` by default).
    /// Supports loopback (`127.0.0.1`, `::1`, `localhost`), a specific LAN/VPN
    /// interface IP (e.g. Tailscale/WireGuard), or wildcard (`0.0.0.0`, `::`).
    pub host: Text,
    /// Explicit public origins accepted in `Origin` / `Host` headers when Studio
    /// is deployed on a remote node or behind an HTTPS reverse proxy
    /// (e.g. `https://studio.node1.example.com`).
    pub public_origins: List<Text>,
    /// Optional pre-shared session token (`>= 24` chars). When `None`, Studio
    /// reads `VERUM_STUDIO_TOKEN` if set or generates a fresh 256-bit token.
    pub token: Option<Text>,
}

impl Default for ServeOptions {
    fn default() -> Self {
        let host = std::env::var("VERUM_STUDIO_HOST")
            .ok()
            .filter(|v| !v.trim().is_empty())
            .unwrap_or_else(|| "127.0.0.1".to_string());
        let mut public_origins = List::new();
        if let Ok(raw) = std::env::var("VERUM_STUDIO_PUBLIC_ORIGIN") {
            for entry in raw.split(',') {
                let trimmed = entry.trim();
                if !trimmed.is_empty() {
                    public_origins.push(Text::from(trimmed));
                }
            }
        }
        let token = std::env::var("VERUM_STUDIO_TOKEN")
            .ok()
            .filter(|v| !v.trim().is_empty())
            .map(Text::from);
        Self {
            host: Text::from(host),
            public_origins,
            token,
        }
    }
}

/// Resolved request access policy enforcing Bearer auth, `Host` header hygiene,
/// and same-origin / public-origin allowlisting for local and remote Studio nodes.
#[derive(Clone, Debug)]
pub struct AccessPolicy {
    bind_authority: Text,
    is_loopback: bool,
    is_wildcard: bool,
    allowed_origins: List<Text>,
    allowed_authorities: List<Text>,
}

impl AccessPolicy {
    /// Strict loopback policy matching the single-host local default.
    pub fn loopback(bind_authority: impl Into<Text>) -> Self {
        let authority: Text = bind_authority.into();
        let lower = Text::from(authority.as_str().to_ascii_lowercase());
        let mut allowed_authorities = List::new();
        allowed_authorities.push(lower);
        Self {
            bind_authority: authority,
            is_loopback: true,
            is_wildcard: false,
            allowed_origins: List::new(),
            allowed_authorities,
        }
    }

    /// Build a validated policy from a resolved listener socket address and user options.
    pub fn from_listener(
        local_addr: SocketAddr,
        _configured_host: &str,
        public_origins: &[Text],
    ) -> Result<Self> {
        let ip = local_addr.ip();
        let port = local_addr.port();
        let bind_authority = Text::from(local_addr.to_string());
        let is_loopback = ip.is_loopback();
        let is_wildcard = ip.is_unspecified();

        let mut allowed_origins = List::new();
        let mut allowed_authorities = List::new();
        if !is_wildcard {
            allowed_authorities.push(Text::from(bind_authority.as_str().to_ascii_lowercase()));
            if is_loopback {
                let localhost_auth = Text::from(format!("localhost:{port}"));
                if !allowed_authorities.iter().any(|a| a == &localhost_auth) {
                    allowed_authorities.push(localhost_auth);
                }
            }
        }

        for raw in public_origins {
            let (origin_norm, authority_norm) = normalize_public_origin(raw.as_str())?;
            if !allowed_origins.iter().any(|o| o == &origin_norm) {
                allowed_origins.push(origin_norm);
            }
            if !allowed_authorities.iter().any(|a| a == &authority_norm) {
                allowed_authorities.push(authority_norm);
            }
        }

        Ok(Self {
            bind_authority,
            is_loopback,
            is_wildcard,
            allowed_origins,
            allowed_authorities,
        })
    }

    pub fn is_loopback(&self) -> bool {
        self.is_loopback
    }

    pub fn bind_authority(&self) -> &str {
        self.bind_authority.as_str()
    }

    pub fn allowed_origins(&self) -> &[Text] {
        self.allowed_origins.as_slice()
    }

    /// Verify Bearer token, `Host` header, and `Origin` header against this policy.
    pub fn authorized(
        &self,
        origin: Option<&str>,
        authority: Option<&str>,
        auth: Option<&str>,
        token: &str,
    ) -> bool {
        // 1. Constant-time Bearer token check (always mandatory on every deployment).
        let token_ok = !token.is_empty()
            && auth
                .and_then(|a| a.strip_prefix("Bearer "))
                .is_some_and(|presented| constant_time_eq(presented.as_bytes(), token.as_bytes()));
        if !token_ok {
            return false;
        }

        // 2. Host header presence and syntax hygiene.
        let Some(raw_authority) = authority else {
            return false;
        };
        if !is_valid_authority(raw_authority) {
            return false;
        }
        let authority_lc = raw_authority.to_ascii_lowercase();

        // 3. Enforce Host allowlist whenever loopback-only, specific-IP, or explicit
        //    public origins are configured. On bare wildcard (`0.0.0.0` / `::`)
        //    without `--public-origin`, any valid Host is accepted provided `Origin`
        //    is strictly same-host locked below.
        let enforce_authority_list = !self.is_wildcard || !self.allowed_origins.is_empty();
        if enforce_authority_list
            && !self
                .allowed_authorities
                .iter()
                .any(|allowed| allowed.as_str() == authority_lc)
        {
            return false;
        }

        // 4. Origin header check.
        let Some(raw_origin) = origin else {
            return true;
        };
        let Some((scheme, origin_authority)) = parse_origin_parts(raw_origin) else {
            return false;
        };
        let origin_norm = format!("{scheme}://{origin_authority}");

        if self.is_loopback && self.allowed_origins.is_empty() {
            // Strict local loopback default: HTTP on an allowed loopback authority only.
            return scheme == "http"
                && self
                    .allowed_authorities
                    .iter()
                    .any(|allowed| allowed.as_str() == origin_authority)
                && origin_authority == authority_lc;
        }

        if !self.allowed_origins.is_empty() {
            // Allow explicitly configured public origins (HTTP or HTTPS) plus
            // direct access to the bound non-wildcard interface.
            if self
                .allowed_origins
                .iter()
                .any(|allowed| allowed.as_str() == origin_norm)
            {
                return origin_authority == authority_lc;
            }
            if !self.is_wildcard && origin_authority == self.bind_authority.as_str().to_ascii_lowercase() {
                return origin_authority == authority_lc;
            }
            return false;
        }

        // Remote specific-IP or wildcard bind without explicit public origins:
        // permit http:// or https:// (e.g. behind TLS proxy / LAN / Tailscale)
        // strictly when Origin's host:port matches the request Host header.
        origin_authority == authority_lc
    }
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn is_valid_authority(authority: &str) -> bool {
    !authority.is_empty()
        && !authority
            .bytes()
            .any(|b| b <= b' ' || matches!(b, b'/' | b'\\' | b'@' | b'?' | b'#'))
}

fn parse_origin_parts(raw: &str) -> Option<(&'static str, String)> {
    let (scheme, rest) = if let Some(r) = raw.strip_prefix("https://") {
        ("https", r)
    } else if let Some(r) = raw.strip_prefix("http://") {
        ("http", r)
    } else {
        return None;
    };
    if !is_valid_authority(rest) {
        return None;
    }
    Some((scheme, rest.to_ascii_lowercase()))
}

fn normalize_public_origin(raw: &str) -> Result<(Text, Text)> {
    let trimmed = raw.trim().trim_end_matches('/');
    let (scheme, authority) = parse_origin_parts(trimmed).with_context(|| {
        format!(
            "Invalid --public-origin `{raw}`: expected `http://host[:port]` or `https://host[:port]`"
        )
    })?;
    Ok((Text::from(format!("{scheme}://{authority}")), Text::from(authority)))
}

async fn bind_listener(host: &str, port: u16) -> Result<TcpListener> {
    let trimmed = host.trim();
    if trimmed.is_empty() {
        return Ok(TcpListener::bind((Ipv4Addr::LOCALHOST, port)).await?);
    }
    let bare = trimmed
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .unwrap_or(trimmed);
    if let Ok(ip) = bare.parse::<IpAddr>() {
        return TcpListener::bind(SocketAddr::new(ip, port))
            .await
            .with_context(|| format!("Failed to bind Verum Studio on {ip}:{port}"));
    }
    TcpListener::bind((bare, port))
        .await
        .with_context(|| format!("Failed to bind Verum Studio on {bare}:{port}"))
}

fn resolve_session_token(explicit: Option<Text>) -> Result<Text> {
    match explicit {
        Some(token) => {
            ensure!(
                token.len() >= MIN_EXPLICIT_TOKEN_LEN,
                "Studio session token must be at least {MIN_EXPLICIT_TOKEN_LEN} characters long"
            );
            ensure!(
                !token.bytes().any(|b| b <= b' '),
                "Studio session token must not contain whitespace or control characters"
            );
            Ok(token)
        }
        None => {
            // 256 bits of CSPRNG entropy (two concatenated UUIDv4 hex values).
            let a = uuid::Uuid::new_v4().simple().to_string();
            let b = uuid::Uuid::new_v4().simple().to_string();
            Ok(Text::from(format!("{a}{b}")))
        }
    }
}

pub async fn serve(config: Config) -> Result<()> {
    serve_with_library(config, None).await
}

pub async fn serve_with_library(
    config: Config,
    library: Option<Arc<verum_lsp::library_metadata::LibraryMetadata>>,
) -> Result<()> {
    serve_with_providers(config, library, "agy".into()).await
}

pub async fn serve_with_providers(
    config: Config,
    library: Option<Arc<verum_lsp::library_metadata::LibraryMetadata>>,
    agy: std::path::PathBuf,
) -> Result<()> {
    serve_with_options(config, library, agy, ServeOptions::default()).await
}

pub async fn serve_with_options(
    config: Config,
    library: Option<Arc<verum_lsp::library_metadata::LibraryMetadata>>,
    agy: std::path::PathBuf,
    options: ServeOptions,
) -> Result<()> {
    let port = config.port;
    let token = resolve_session_token(options.token)?;
    let studio = Arc::new(Studio::open_with_providers(config, library, agy)?);
    let listener = bind_listener(options.host.as_str(), port).await?;
    let local_addr = listener.local_addr()?;
    let policy = Arc::new(AccessPolicy::from_listener(
        local_addr,
        options.host.as_str(),
        options.public_origins.as_slice(),
    )?);

    let bind_display = policy.bind_authority();
    if policy.allowed_origins().is_empty() {
        println!("Verum Studio: http://{bind_display}/#{token}");
    } else {
        for origin in policy.allowed_origins() {
            println!("Verum Studio: {origin}/#{token}");
        }
        println!("Listening on: http://{bind_display}");
    }
    if !policy.is_loopback() {
        println!(
            "Remote mode active (bound to {bind_display}). Protect transport with HTTPS reverse proxy, WireGuard/Tailscale, or SSH port forwarding."
        );
    }
    println!(
        "Workspace: {}\nTrusted programs run with this host account's permissions. Ctrl+C stops Studio.",
        studio.config.workspace.display()
    );
    let connections = Arc::new(tokio::sync::Semaphore::new(64));
    loop {
        tokio::select! {
            _ = tokio::signal::ctrl_c() => break,
            incoming = listener.accept() => {
                let (stream,_) = incoming?;
                let Ok(permit) = connections.clone().try_acquire_owned() else {continue};
                let studio = studio.clone();
                let token = token.clone();
                let policy = policy.clone();
                tokio::spawn(async move {
                    let _permit = permit;
                    let service = service_fn(move |req| {
                        handle(req, studio.clone(), token.clone(), policy.clone())
                    });
                    let _ = hyper::server::conn::http1::Builder::new().serve_connection(TokioIo::new(stream),service).await;
                });
            }
        }
    }
    Ok(())
}

/// Backward-compatible loopback authorization check (used by unit tests and callers
/// asserting strict single-host loopback isolation).
pub fn authorized(
    host: &str,
    origin: Option<&str>,
    authority: Option<&str>,
    auth: Option<&str>,
    token: &str,
) -> bool {
    AccessPolicy::loopback(host).authorized(origin, authority, auth, token)
}

async fn handle(
    req: Request<Incoming>,
    studio: Arc<Studio>,
    token: Text,
    policy: Arc<AccessPolicy>,
) -> Result<Response<BoxBody<Bytes, Infallible>>, Infallible> {
    let path = req.uri().path();
    if path == "/events" {
        if req.method() != hyper::Method::GET
            || !policy.authorized(
                req.headers().get("origin").and_then(|v| v.to_str().ok()),
                req.headers().get("host").and_then(|v| v.to_str().ok()),
                req.headers()
                    .get("authorization")
                    .and_then(|v| v.to_str().ok()),
                &token,
            )
        {
            return Ok(response(
                StatusCode::FORBIDDEN,
                "application/json",
                b"{\"error\":\"Unauthorized Studio session\"}".to_vec(),
            ));
        }
        return Ok(sse_response(studio.events.clone()));
    }
    if path == "/api" {
        if req.method() != hyper::Method::POST
            || !policy.authorized(
                req.headers().get("origin").and_then(|v| v.to_str().ok()),
                req.headers().get("host").and_then(|v| v.to_str().ok()),
                req.headers()
                    .get("authorization")
                    .and_then(|v| v.to_str().ok()),
                &token,
            )
        {
            return Ok(response(
                StatusCode::FORBIDDEN,
                "application/json",
                b"{\"error\":\"Unauthorized Studio session\"}".to_vec(),
            ));
        }
        let result: Result<Value> = async {
            let bytes = tokio::time::timeout(
                Duration::from_secs(10),
                Limited::new(req.into_body(), 1024 * 1024).collect(),
            )
            .await?
            .map_err(|e| anyhow::anyhow!("Request body: {e}"))?
            .to_bytes();
            let request: Value = serde_json::from_slice(&bytes)?;
            studio
                .call(
                    request["method"].as_str().unwrap_or(""),
                    request["params"].clone(),
                )
                .await
        }
        .await;
        let body = match result {
            Ok(value) => json!({"result":value}),
            Err(error) => json!({"error":error.to_string()}),
        };
        return Ok(response(
            StatusCode::OK,
            "application/json",
            body.to_string().into_bytes(),
        ));
    }
    let (status, mime, body): (_, _, &[u8]) = match (req.method(), path) {
        (&hyper::Method::GET, "/") => (
            StatusCode::OK,
            "text/html; charset=utf-8",
            include_bytes!("../ui/dist/index.html"),
        ),
        (&hyper::Method::GET, "/app.js") => (
            StatusCode::OK,
            "text/javascript; charset=utf-8",
            include_bytes!("../ui/dist/app.js"),
        ),
        (&hyper::Method::GET, "/app.css") => (
            StatusCode::OK,
            "text/css; charset=utf-8",
            include_bytes!("../ui/dist/app.css"),
        ),
        (&hyper::Method::GET, "/licenses.txt") => (
            StatusCode::OK,
            "text/plain; charset=utf-8",
            include_bytes!("../ui/dist/licenses.txt"),
        ),
        (&hyper::Method::GET, "/fonts/GolosText.woff2") => (
            StatusCode::OK,
            "font/woff2",
            include_bytes!("../ui/fonts/GolosText.woff2"),
        ),
        (&hyper::Method::GET, "/fonts/Manrope.woff2") => (
            StatusCode::OK,
            "font/woff2",
            include_bytes!("../ui/fonts/Manrope.woff2"),
        ),
        (&hyper::Method::GET, "/fonts/JetBrainsMono-Regular.woff2") => (
            StatusCode::OK,
            "font/woff2",
            include_bytes!("../ui/fonts/JetBrainsMono-Regular.woff2"),
        ),
        _ => (StatusCode::NOT_FOUND, "text/plain", b"Not found"),
    };
    Ok(response(status, mime, body.to_vec()))
}
fn response(
    status: StatusCode,
    mime: &str,
    body: impl Into<Bytes>,
) -> Response<BoxBody<Bytes, Infallible>> {
    Response::builder()
        .status(status)
        .header("content-type", mime)
        .header("cache-control", "no-store")
        .header("x-content-type-options", "nosniff")
        .header("referrer-policy", "no-referrer")
        .header(
            "content-security-policy",
            "default-src 'none'; script-src 'self'; style-src 'self' 'unsafe-inline'; connect-src 'self'; img-src 'self' data:; font-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'",
        )
        .body(Full::new(body.into()).boxed())
        .expect("static response headers")
}

fn sse_response(hub: Arc<crate::events::EventHub>) -> Response<BoxBody<Bytes, Infallible>> {
    let rx = hub.subscribe();
    let initial = Some(hub.ready_frame());
    let event_stream = stream::unfold((hub, rx, initial), |(hub, mut rx, mut initial)| async move {
        if let Some(frame) = initial.take() {
            return Some((Ok::<_, Infallible>(Frame::data(frame)), (hub, rx, None)));
        }
        let chunk = match tokio::time::timeout(Duration::from_secs(20), rx.recv()).await {
            Ok(Ok(event)) => event.to_sse_frame(),
            Ok(Err(broadcast::error::RecvError::Lagged(_))) => hub.resync_frame(),
            Ok(Err(broadcast::error::RecvError::Closed)) => return None,
            Err(_) => crate::events::EventHub::heartbeat_frame(),
        };
        Some((Ok::<_, Infallible>(Frame::data(chunk)), (hub, rx, None)))
    });
    Response::builder()
        .status(StatusCode::OK)
        .header("content-type", "text/event-stream; charset=utf-8")
        .header("cache-control", "no-store")
        .header("x-accel-buffering", "no")
        .header("x-content-type-options", "nosniff")
        .header("referrer-policy", "no-referrer")
        .header(
            "content-security-policy",
            "default-src 'none'; script-src 'self'; style-src 'self' 'unsafe-inline'; connect-src 'self'; img-src 'self' data:; font-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'",
        )
        .body(StreamBody::new(event_stream).boxed())
        .expect("static SSE response headers")
}
