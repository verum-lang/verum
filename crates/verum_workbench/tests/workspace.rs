use serde_json::json;
use verum_workbench::{Config, Studio, server::authorized, workspace::Workspace};

#[test]
fn edits_require_the_revision_actually_read_and_cannot_escape() {
    let directory = tempfile::tempdir().unwrap();
    let workspace = Workspace::open(directory.path()).unwrap();
    let first = workspace.write("lesson.vr", "let n = 1;", None).unwrap();
    assert!(workspace.write("lesson.vr", "overwritten", None).is_err());
    let next = workspace
        .write("lesson.vr", "let n = 2;", first["hash"].as_str())
        .unwrap();
    assert!(
        workspace
            .write("lesson.vr", "stale", first["hash"].as_str())
            .is_err()
    );
    assert_eq!(workspace.read("lesson.vr").unwrap(), next);
    for path in ["../outside.vr", "/tmp/outside.vr", ".git/x.vr", "lesson.py"] {
        assert!(workspace.path(path).is_err());
    }
}
#[cfg(unix)]
#[test]
fn symlink_sources_and_directories_are_not_workspace_capabilities() {
    let directory = tempfile::tempdir().unwrap();
    let other = tempfile::tempdir().unwrap();
    std::fs::write(other.path().join("private.vr"), "secret").unwrap();
    std::os::unix::fs::symlink(other.path(), directory.path().join("outside")).unwrap();
    std::os::unix::fs::symlink(
        other.path().join("private.vr"),
        directory.path().join("link.vr"),
    )
    .unwrap();
    let workspace = Workspace::open(directory.path()).unwrap();
    assert!(workspace.read("outside/private.vr").is_err());
    assert!(workspace.read("link.vr").is_err());
    assert_eq!(workspace.list().unwrap()["files"], json!([]));
}

#[test]
fn paged_inventory_crosses_the_old_file_and_depth_limits_in_path_order() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    let deep = "nested/".repeat(24) + "end.vr";
    let mut expected = vec![
        "a.vr".to_owned(),
        "a/b.vr".into(),
        "a0.vr".into(),
        deep.clone(),
    ];
    for i in 0..2050 {
        expected.push(format!("pkg/{:02}/part{i:04}.vr", i % 16));
    }
    for file in expected
        .iter()
        .map(String::as_str)
        .chain([".hidden/private.vr", "pkg/target/build.vr"])
    {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, "").unwrap();
    }
    expected.sort();
    let workspace = Workspace::open(root).unwrap();
    let first = workspace.list().unwrap();
    let paths = |page: &serde_json::Value| {
        page["files"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| entry["path"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    assert_eq!(paths(&first), expected[..2000]);
    let cursor = first["next"].as_str().unwrap();
    assert_eq!(cursor, expected[1999]);
    std::fs::remove_file(root.join(cursor)).unwrap();
    let second = workspace.source_page(Some(cursor), 2000).unwrap();
    assert_eq!(paths(&second), expected[2000..]);
    assert!(second["next"].is_null());
    assert_eq!(
        paths(&workspace.source_page(Some("a.vr"), 1).unwrap()),
        ["a/b.vr"]
    );
    for cursor in ["../x.vr", "/x.vr", ".hidden/file.vr", "a//b.vr"] {
        assert!(workspace.source_page(Some(cursor), 1).is_err());
    }
    assert!(workspace.source_page(None, 0).is_err());
    assert!(workspace.source_page(None, 2001).is_err());
}
#[test]
fn local_api_rejects_cross_origin_and_dns_rebinding() {
    assert!(authorized(
        "127.0.0.1:123",
        Some("http://127.0.0.1:123"),
        Some("127.0.0.1:123"),
        Some("Bearer secret"),
        "secret"
    ));
    assert!(!authorized(
        "127.0.0.1:123",
        Some("https://evil.invalid"),
        Some("127.0.0.1:123"),
        Some("Bearer secret"),
        "secret"
    ));
    assert!(!authorized(
        "127.0.0.1:123",
        None,
        Some("evil.invalid:123"),
        Some("Bearer secret"),
        "secret"
    ));
    assert!(!authorized(
        "127.0.0.1:123",
        None,
        Some("127.0.0.1:123"),
        Some("Bearer wrong"),
        "secret"
    ));
}

#[test]
fn t5641_remote_studio_access_policy_supports_lan_wildcard_and_https_proxy_securely() {
    use std::net::{IpAddr, Ipv4Addr, SocketAddr};
    use verum_common::Text;
    use verum_workbench::server::AccessPolicy;

    let tok = "a0123456789abcdef0123456789abcde";

    // 1. Specific remote LAN / Tailscale IP accepts matching HTTP & HTTPS origins and blocks foreign origins.
    let lan_addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 42, 0, 7)), 7788);
    let lan = AccessPolicy::from_listener(lan_addr, "10.42.0.7", &[]).unwrap();
    assert!(!lan.is_loopback());
    assert!(lan.authorized(Some("http://10.42.0.7:7788"), Some("10.42.0.7:7788"), Some(&format!("Bearer {tok}")), tok));
    assert!(lan.authorized(Some("https://10.42.0.7:7788"), Some("10.42.0.7:7788"), Some(&format!("Bearer {tok}")), tok));
    assert!(!lan.authorized(Some("https://evil.invalid"), Some("10.42.0.7:7788"), Some(&format!("Bearer {tok}")), tok));
    assert!(!lan.authorized(Some("http://10.42.0.7:7788"), Some("evil.invalid:7788"), Some(&format!("Bearer {tok}")), tok));
    assert!(!lan.authorized(Some("http://10.42.0.7:7788"), Some("10.42.0.7:7788"), Some("Bearer wrong"), tok));

    // 2. Wildcard 0.0.0.0 bind without explicit public origins enforces same-host Origin + Bearer token.
    let any_addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 7788);
    let any = AccessPolicy::from_listener(any_addr, "0.0.0.0", &[]).unwrap();
    assert!(any.authorized(Some("http://gpu-node-1.local:7788"), Some("gpu-node-1.local:7788"), Some(&format!("Bearer {tok}")), tok));
    assert!(any.authorized(Some("https://studio.internal"), Some("studio.internal"), Some(&format!("Bearer {tok}")), tok));
    assert!(!any.authorized(Some("https://evil.invalid"), Some("studio.internal"), Some(&format!("Bearer {tok}")), tok));
    assert!(!any.authorized(Some("https://studio.internal"), Some("studio.internal"), None, tok));

    // 3. Explicit --public-origin pins both Host and Origin strictly for TLS reverse-proxy hosting.
    let proxy = AccessPolicy::from_listener(
        SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 7788),
        "127.0.0.1",
        &[Text::from("https://studio.node1.example.com/")],
    )
    .unwrap();
    assert!(proxy.authorized(
        Some("https://studio.node1.example.com"),
        Some("studio.node1.example.com"),
        Some(&format!("Bearer {tok}")),
        tok
    ));
    // Direct loopback still works on the non-wildcard loopback socket.
    assert!(proxy.authorized(
        Some("http://127.0.0.1:7788"),
        Some("127.0.0.1:7788"),
        Some(&format!("Bearer {tok}")),
        tok
    ));
    // Mismatched scheme or foreign host is rejected.
    assert!(!proxy.authorized(
        Some("http://studio.node1.example.com"),
        Some("studio.node1.example.com"),
        Some(&format!("Bearer {tok}")),
        tok
    ));
    assert!(!proxy.authorized(
        Some("https://other.example.com"),
        Some("other.example.com"),
        Some(&format!("Bearer {tok}")),
        tok
    ));

    // Invalid public origin rejected at startup.
    assert!(AccessPolicy::from_listener(any_addr, "0.0.0.0", &[Text::from("ftp://bad")]).is_err());
}
#[tokio::test]
async fn client_cannot_omit_compare_and_swap_or_invent_a_tool() {
    let directory = tempfile::tempdir().unwrap();
    let studio = Studio::open(Config {
        workspace: directory.path().into(),
        verum: "missing".into(),
        proof: "missing".into(),
        codex: "missing".into(),
        port: 0,
    })
    .unwrap();
    assert!(
        studio
            .call("workspace.write", json!({"path":"lesson.vr","source":""}))
            .await
            .is_err()
    );
    assert!(
        studio
            .call("shell", json!({"command":"true"}))
            .await
            .is_err()
    );
}
