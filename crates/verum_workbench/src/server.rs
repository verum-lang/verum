use crate::{Config, Studio};
use anyhow::Result;
use futures::stream;
use http_body_util::{BodyExt, Full, Limited, StreamBody, combinators::BoxBody};
use hyper::{
    Request, Response, StatusCode,
    body::{Bytes, Frame, Incoming},
    service::service_fn,
};
use hyper_util::rt::TokioIo;
use serde_json::{Value, json};
use std::{convert::Infallible, sync::Arc, time::Duration};
use tokio::net::TcpListener;
use tokio::sync::broadcast;
use verum_common::Text;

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
    let port = config.port;
    let studio = Arc::new(Studio::open_with_providers(config, library, agy)?);
    let listener = TcpListener::bind((std::net::Ipv4Addr::LOCALHOST, port)).await?;
    let host: Text = listener.local_addr()?.to_string().into();
    let token: Text = uuid::Uuid::new_v4().to_string().into();
    println!("Verum Studio: http://{host}/#{token}");
    println!(
        "Workspace: {}\nLocal trusted programs run with your account permissions. Ctrl+C stops Studio.",
        studio.config.workspace.display()
    );
    let connections = Arc::new(tokio::sync::Semaphore::new(64));
    loop {
        tokio::select! {
            _ = tokio::signal::ctrl_c() => break,
            incoming = listener.accept() => {
                let (stream,_) = incoming?;
                let Ok(permit) = connections.clone().try_acquire_owned() else {continue};
                let studio = studio.clone(); let token = token.clone(); let host = host.clone();
                tokio::spawn(async move {
                    let _permit = permit;
                    let service = service_fn(move |req|handle(req,studio.clone(),token.clone(),host.clone()));
                    let _ = hyper::server::conn::http1::Builder::new().serve_connection(TokioIo::new(stream),service).await;
                });
            }
        }
    }
    Ok(())
}
pub fn authorized(
    host: &str,
    origin: Option<&str>,
    authority: Option<&str>,
    auth: Option<&str>,
    token: &str,
) -> bool {
    authority == Some(host)
        && origin.is_none_or(|o| o == format!("http://{host}"))
        && auth.is_some_and(|a| a.strip_prefix("Bearer ") == Some(token))
}
async fn handle(
    req: Request<Incoming>,
    studio: Arc<Studio>,
    token: Text,
    host: Text,
) -> Result<Response<BoxBody<Bytes, Infallible>>, Infallible> {
    let path = req.uri().path();
    if path == "/events" {
        if req.method() != hyper::Method::GET
            || !authorized(
                &host,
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
                b"{\"error\":\"Unauthorized local session\"}".to_vec(),
            ));
        }
        return Ok(sse_response(studio.events.clone()));
    }
    if path == "/api" {
        if req.method() != hyper::Method::POST
            || !authorized(
                &host,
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
                b"{\"error\":\"Unauthorized local session\"}".to_vec(),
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
