//! Observe the socket after PostgreSQL returns a failed TLS upgrade in native code.
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use std::{
    io::{Read, Write},
    net::{TcpListener, TcpStream},
    os::{fd::OwnedFd, unix::net::UnixStream},
    process::Stdio,
    time::Duration,
};

#[test]
fn unavailable_postgres_tls_handshake_closes_the_socket_while_the_process_is_alive() {
    if verum_vbc::intrinsics::lookup_intrinsic("verum.tls.client_handshake").is_some() {
        return;
    }
    let module = joined_task::module_from_units(
        include_str!("fixtures/postgres_tls_upgrade.symbols"),
        "net/tcp.vr",
        include_str!("fixtures/postgres_tls_upgrade.vr"),
        &[],
    );
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    let mut observer = None;
    let output = source_image::execute_with_command(
        wire,
        |_| {},
        |command| {
            let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
            let socket = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (mut peer, _) = listener.accept().unwrap();
            peer.set_read_timeout(Some(Duration::from_secs(15)))
                .unwrap();
            let (permission, mut release) = UnixStream::pair().unwrap();
            command.stdin(Stdio::from(OwnedFd::from(permission)));
            command.stdout(Stdio::from(OwnedFd::from(socket)));
            // The guest waits on stdin after the public upgrade returns. Only EOF on
            // the separate TCP connection grants permission to report success.
            observer = Some(std::thread::spawn(move || {
                let eof = peer.read(&mut [0]);
                let permit = if matches!(eof, Ok(0)) { 73 } else { 0 };
                let _ = release.write_all(&[permit]);
                assert_eq!(eof.unwrap(), 0, "plaintext reached the peer");
            }));
        },
    );
    observer.unwrap().join().unwrap();
    assert_eq!(
        output.status.code(),
        Some(73),
        "{}",
        verum_common::Text::from_utf8_lossy(&output.stderr)
    );
}
