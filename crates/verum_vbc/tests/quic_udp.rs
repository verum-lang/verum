//! The QUIC endpoint exchanges UDP datagrams and releases its port before its caller exits.
#![cfg(all(feature = "codegen", feature = "ffi", target_os = "macos"))]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use std::net::UdpSocket;
use std::time::Duration;

#[test]
fn quic_endpoint_preserves_datagrams_and_consumes_the_bound_socket() {
    let peer = UdpSocket::bind(("127.0.0.1", 0)).unwrap();
    let port = peer.local_addr().unwrap().port();
    let probe = format!(
        "{}\nasync fn probe_endpoint() -> Int {{ udp_peer({port}).await }}",
        include_str!("fixtures/quic_udp.vr"),
    );
    let manifest = concat!(
        include_str!("fixtures/database_tls_transport.symbols"),
        include_str!("fixtures/quic_udp.symbols"),
    );
    let module =
        joined_task::module_from_units(manifest, "net/quic/transport/abstraction.vr", &probe, &[]);
    peer.set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    let host = std::thread::spawn(move || {
        for _ in 0..2 {
            let mut bytes = [0; 8];
            let (n, client) = peer.recv_from(&mut bytes).unwrap();
            assert_eq!(&bytes[..n], &[0, 255, 128]);
            assert_eq!(
                UdpSocket::bind(client).unwrap_err().kind(),
                std::io::ErrorKind::AddrInUse
            );
            peer.send_to(&[128, 255, 0], client).unwrap();
            peer.send_to(&[31; 1600], client).unwrap();

            let (n, control) = peer.recv_from(&mut bytes).unwrap();
            assert_eq!(&bytes[..n], &[42]);
            assert_ne!(client, control);
            let rebound = UdpSocket::bind(client).unwrap();
            rebound.send_to(&[73], control).unwrap();
        }
    });
    joined_task::check_both_images(
        module,
        "core.net.quic.transport.abstraction.probe_endpoint",
        1,
    );
    host.join().unwrap();
}
