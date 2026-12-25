//! Exercise the same service factory used by all CLI transports and Studio.
use serde_json::json;
use verum_lsp::{
    lsp_config::PinnedRuntime,
    service::{service, service_with_runtime},
};

#[tokio::test]
async fn only_the_hosted_service_pins_the_executable() {
    let host = std::env::current_exe().unwrap();
    let (hosted, _host_socket) = service_with_runtime(
        None,
        Some(PinnedRuntime::from_absolute(host.clone()).unwrap()),
    );
    let (editor, _editor_socket) = service();
    for backend in [hosted.inner(), editor.inner()] {
        backend.config().apply_json(&json!({
            "fmt":{"binary":"formatter"},
            "lint":{"binary":"linter","enabled":false}
        }));
        assert!(!backend.config().snapshot().lint_enabled);
    }
    let pinned = hosted.inner().config().snapshot();
    assert_eq!(pinned.fmt_binary.as_deref(), Some(host.as_path()));
    assert_eq!(pinned.lint_binary.as_deref(), Some(host.as_path()));
    let client = editor.inner().config().snapshot();
    assert_eq!(
        client.fmt_binary.unwrap(),
        std::path::Path::new("formatter")
    );
    assert_eq!(client.lint_binary.unwrap(), std::path::Path::new("linter"));
}
