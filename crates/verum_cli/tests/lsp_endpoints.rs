//! Keep the public error status and ownership policy independent of a shared LSP daemon.
#[path = "../src/commands/lsp/endpoints.rs"]
mod endpoints;

#[test]
fn occupied_tcp_listener_is_a_cli_failure() {
    use std::net::TcpListener;
    use std::process::{Command, Stdio};
    use std::time::{Duration, Instant};

    let directory = tempfile::tempdir().unwrap();
    let owner = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let port = owner.local_addr().unwrap().port().to_string();
    let mut child = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(directory.path())
        .args(["lsp", "--transport", "socket", "--port", &port])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let end = Instant::now() + Duration::from_secs(15);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() >= end {
            let _ = child.kill();
            child.wait().unwrap();
            panic!("LSP did not exit after bind failure");
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    let result = child.wait_with_output().unwrap();
    assert!(result.status.code().is_some_and(|code| code != 0));
    assert!(result.stdout.is_empty());
    let diagnostic = String::from_utf8_lossy(&result.stderr);
    assert!(
        diagnostic.contains(&format!("127.0.0.1:{port}")),
        "{diagnostic}"
    );
}

#[cfg(unix)]
mod unix {
    use super::endpoints::UnixEndpoint;
    use std::{fs, os::unix::fs::symlink, time::Duration};
    use tokio::{
        net::{UnixListener, UnixStream},
        time::timeout,
    };

    #[tokio::test]
    async fn second_listener_leaves_first_reachable_and_shutdown_frees_its_name() {
        let dir = tempfile::tempdir_in("/tmp").unwrap();
        let path = dir.path().join("test.sock");
        let listener = UnixEndpoint::bind(&path).unwrap();
        for _ in 0..2 {
            assert!(UnixEndpoint::bind(&path).is_err());
            timeout(Duration::from_secs(2), async {
                let _client = UnixStream::connect(&path).await.unwrap();
                let _server = listener.accept().await.unwrap();
            })
            .await
            .unwrap();
        }
        listener.close().unwrap();
        assert!(!path.try_exists().unwrap());
        UnixEndpoint::bind(&path).unwrap().close().unwrap();
    }

    #[tokio::test]
    async fn preexisting_entries_are_never_replaced_even_when_inactive() {
        let dir = tempfile::tempdir_in("/tmp").unwrap();
        let stale = dir.path().join("stale");
        drop(UnixListener::bind(&stale).unwrap());
        assert!(UnixEndpoint::bind(&stale).is_err());
        assert!(stale.try_exists().unwrap());
        let file = dir.path().join("file");
        fs::write(&file, b"keep").unwrap();
        let link = dir.path().join("link");
        symlink(&file, &link).unwrap();
        assert!(UnixEndpoint::bind(&file).is_err());
        assert!(UnixEndpoint::bind(&link).is_err());
        assert_eq!(fs::read_link(&link).unwrap(), file);
        assert_eq!(fs::read(&file).unwrap(), b"keep");
    }

    #[tokio::test]
    async fn shutdown_refuses_another_listeners_name() {
        let dir = tempfile::tempdir_in("/tmp").unwrap();
        let path = dir.path().join("test.sock");
        let first = UnixEndpoint::bind(&path).unwrap();
        fs::rename(&path, dir.path().join("old")).unwrap();
        let second = UnixEndpoint::bind(&path).unwrap();
        assert!(first.close().is_err());
        timeout(Duration::from_secs(2), async {
            let _client = UnixStream::connect(&path).await.unwrap();
            let _server = second.accept().await.unwrap();
        })
        .await
        .unwrap();
        second.close().unwrap();
    }
}

#[cfg(windows)]
#[tokio::test]
async fn new_pipe_instance_while_first_client_is_connected() {
    use endpoints::WindowsEndpoint;
    use tokio::net::windows::named_pipe::ClientOptions;
    let name = format!(r"\\.\pipe\verum-lsp-test-{}", std::process::id());
    let mut server = WindowsEndpoint::bind(&name).unwrap();
    assert!(WindowsEndpoint::bind(&name).is_err());
    tokio::time::timeout(std::time::Duration::from_secs(3), async {
        let _first = ClientOptions::new().open(&name).unwrap();
        let _session = server.accept().await.unwrap();
        let _second = ClientOptions::new().open(&name).unwrap();
        let _other = server.accept().await.unwrap();
    })
    .await
    .unwrap();
}
