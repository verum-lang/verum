use serde_json::json;
use std::path::PathBuf;
use verum_workbench::{Config, Studio, explain_diagnostic, list_diagnostics, search_diagnostics};

fn test_studio() -> (tempfile::TempDir, Studio) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("main.vr"), "fn main() {}\n").unwrap();
    let studio = Studio::open(Config {
        workspace: dir.path().to_path_buf(),
        verum: PathBuf::from("verum"),
        proof: PathBuf::from("verum"),
        codex: PathBuf::from("codex"),
        port: 0,
    })
    .unwrap();
    (dir, studio)
}

#[tokio::test]
async fn diagnostic_explain_rpc_returns_rich_explanations_for_compiler_codes() {
    let (_dir, studio) = test_studio();

    for (input, expected_code, expected_fragment) in [
        ("E312", "E312", "Unverified payload loan"),
        ("e400", "E400", "excludes {Async}"),
        ("310", "E310", "Use after move"),
        ("E202", "E202", "public(in path)"),
        ("E0312", "E0312", "Refinement"),
    ] {
        let reply = studio
            .call("diagnostic.explain", json!({ "code": input }))
            .await
            .unwrap();
        assert_eq!(reply["not_found"], false, "expected hit for {input}: {reply}");
        assert_eq!(reply["source"], "explanation");
        assert_eq!(reply["code"], expected_code);
        assert!(
            reply["title"].as_str().is_some_and(|s| !s.is_empty()),
            "missing title for {input}"
        );
        assert!(
            reply["description"]
                .as_str()
                .is_some_and(|d| d.contains(expected_fragment)),
            "description for {input} should mention `{expected_fragment}`: {reply}"
        );
        assert!(
            reply["examples"].as_array().is_some_and(|a| !a.is_empty()),
            "expected examples for {input}"
        );
        assert!(
            reply["solutions"].as_array().is_some_and(|a| !a.is_empty()),
            "expected solutions for {input}"
        );
        assert!(reply["see_also"].is_array());
    }
}

#[tokio::test]
async fn diagnostic_explain_rpc_falls_back_to_registry_and_reports_unknown_codes() {
    let (_dir, studio) = test_studio();

    // Registry-only code (registered in verum_error::registry, no long-form entry)
    let fallback = studio
        .call("diagnostic.explain", json!({ "code": "E408" }))
        .await
        .unwrap();
    assert_eq!(fallback["not_found"], false);
    assert_eq!(fallback["source"], "registry");
    assert_eq!(fallback["code"], "E408");
    assert!(fallback["title"].as_str().is_some_and(|s| !s.is_empty()));
    assert!(fallback["description"].as_str().is_some_and(|s| s.contains("category:")));
    assert_eq!(fallback["examples"].as_array().unwrap().len(), 0);
    assert_eq!(fallback["solutions"].as_array().unwrap().len(), 0);
    assert_eq!(fallback["see_also"].as_array().unwrap().len(), 0);

    // Warning code in registry (case-insensitive)
    let warn = studio
        .call("diagnostic.explain", json!({ "code": "w0319" }))
        .await
        .unwrap();
    assert_eq!(warn["not_found"], false);
    assert_eq!(warn["source"], "registry");
    assert_eq!(warn["code"], "W0319");

    // Compile-time meta / quote-hygiene (`M*`) codes normalize without prepending `E`
    for (input, expected) in [
        ("M400", "M400"),
        ("m402", "M402"),
        ("M001", "M001"),
        ("m601", "M601"),
    ] {
        let meta = studio
            .call("diagnostic.explain", json!({ "code": input }))
            .await
            .unwrap();
        assert_eq!(meta["not_found"], false, "expected hit for {input}: {meta}");
        assert_eq!(meta["source"], "registry");
        assert_eq!(meta["category"], "meta");
        assert_eq!(meta["code"], expected);
        assert!(meta["title"].as_str().is_some_and(|s| !s.is_empty()));
    }

    // Unknown M-prefixed code keeps its M prefix (must NOT become "EM999")
    let unknown_meta = studio
        .call("diagnostic.explain", json!({ "code": "m999" }))
        .await
        .unwrap();
    assert_eq!(unknown_meta["not_found"], true);
    assert_eq!(unknown_meta["code"], "M999");

    // Unknown code returns structured not_found
    let unknown = studio
        .call("diagnostic.explain", json!({ "code": "E9999" }))
        .await
        .unwrap();
    assert_eq!(unknown["not_found"], true);
    assert_eq!(unknown["code"], "E9999");

    // Empty or missing code returns an error
    assert!(
        studio
            .call("diagnostic.explain", json!({ "code": "   " }))
            .await
            .is_err()
    );
    assert!(studio.call("diagnostic.explain", json!({})).await.is_err());
    assert!(explain_diagnostic("").is_err());
}

#[tokio::test]
async fn diagnostic_list_and_search_unify_explanations_and_registry() {
    let (_dir, studio) = test_studio();

    let listed = studio.call("diagnostic.list", json!({})).await.unwrap();
    assert_eq!(listed, list_diagnostics());
    let items = listed["diagnostics"].as_array().unwrap();
    assert!(
        items.len() >= verum_error::registry::count(),
        "list must include every registry entry, got {} < {}",
        items.len(),
        verum_error::registry::count()
    );
    let codes: std::collections::HashSet<&str> = items
        .iter()
        .map(|item| item["code"].as_str().unwrap())
        .collect();
    assert_eq!(codes.len(), items.len(), "diagnostic.list must not emit duplicates");
    for required in ["E0312", "E400", "E408", "W0319", "M400", "M402"] {
        assert!(
            codes.contains(required),
            "diagnostic.list missing {required}"
        );
    }

    // Search registry-only code by code and by description
    let by_code = studio
        .call("diagnostic.search", json!({ "query": "E400" }))
        .await
        .unwrap();
    assert_eq!(by_code["diagnostics"][0]["code"], "E400");

    let by_desc = studio
        .call("diagnostic.search", json!({ "query": "dependent value-argument" }))
        .await
        .unwrap();
    assert!(
        by_desc["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|item| item["code"] == "E408"),
        "expected E408 in search results: {by_desc}"
    );

    // Search meta / quote hygiene codes by keyword and by category label
    let by_hygiene = search_diagnostics("hygiene").unwrap();
    assert!(
        by_hygiene["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|item| item["code"] == "M402")
    );
    let by_category = search_diagnostics("meta").unwrap();
    assert!(
        by_category["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|item| item["code"] == "M400")
    );

    assert!(search_diagnostics("   ").is_err());
    assert!(studio.call("diagnostic.search", json!({ "query": "" })).await.is_err());
}

#[test]
fn diagnostic_explain_works_over_http_api_and_embedded_ui_includes_drawer() {
    use std::{
        io::{BufRead, BufReader, Read, Write},
        net::TcpStream,
        process::{Child, Command, Stdio},
        time::Duration,
    };

    struct Server(Child);
    impl Drop for Server {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }

    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("main.vr"), "fn main() {}\n").unwrap();
    let mut server = Server(
        Command::new(env!("CARGO_BIN_EXE_verum-studio"))
            .arg("--workspace")
            .arg(root.path())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut stdout = BufReader::new(server.0.stdout.take().unwrap());
    let mut line = String::new();
    stdout.read_line(&mut line).unwrap();
    let url = line.trim().strip_prefix("Verum Studio: http://").unwrap();
    let (host, token) = url.split_once("/#").unwrap();

    // 1. Embedded HTML must include the explanation drawer element
    let mut get_stream = TcpStream::connect(host).unwrap();
    get_stream.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    write!(get_stream, "GET / HTTP/1.1\r\nHost: {host}\r\nConnection: close\r\n\r\n").unwrap();
    let mut html_resp = String::new();
    get_stream.read_to_string(&mut html_resp).unwrap();
    assert!(html_resp.contains("id=\"explain-dialog\""), "embedded UI missing explain-dialog");

    // 2. POST /api diagnostic.explain requires auth and returns structured explanation
    let body = json!({ "method": "diagnostic.explain", "params": { "code": "E312" } }).to_string();
    let mut post_stream = TcpStream::connect(host).unwrap();
    post_stream.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    write!(
        post_stream,
        "POST /api HTTP/1.1\r\nHost: {host}\r\nAuthorization: Bearer {token}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    )
    .unwrap();
    let mut api_resp = String::new();
    post_stream.read_to_string(&mut api_resp).unwrap();
    let (_, json_body) = api_resp.split_once("\r\n\r\n").unwrap();
    let parsed: serde_json::Value = serde_json::from_str(json_body).unwrap();
    assert_eq!(parsed["result"]["not_found"], false, "{parsed}");
    assert_eq!(parsed["result"]["code"], "E312");
    assert!(
        parsed["result"]["description"]
            .as_str()
            .is_some_and(|d| d.contains("Unverified payload loan"))
    );
}

#[tokio::test]
async fn diagnostic_explain_preserves_the_leading_zero_in_native_failures() {
    let (_dir, studio) = test_studio();
    let failure = studio.call("diagnostic.explain", json!({ "code": "0801" })).await.unwrap();
    assert_eq!(failure["code"], "E0801");
    assert_eq!(failure["source"], "explanation");
    assert!(failure["solutions"][0]["description"].as_str().unwrap().contains("protocol witness"));
    let abi = studio.call("diagnostic.explain", json!({ "code": "E801" })).await.unwrap();
    assert_eq!(abi["code"], "E801");
    assert_eq!(abi["title"], "ABI mismatch");
}
