//! Exercise the real database stream adapters on connected IPv4 sockets.
#![cfg(all(feature = "codegen", feature = "ffi", target_os = "macos"))]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use std::{
    io::{Read, Write},
    net::{TcpListener, TcpStream},
    os::fd::IntoRawFd,
    sync::Arc,
    time::Duration,
};
use verum_vbc::{Value, interpreter::Interpreter};

#[test]
fn plain_database_streams_and_rejected_tls_configurations_release_their_sockets() {
    let client = "verum.tls.client_handshake";
    let server = "verum.tls.server_handshake";
    let cases = [
        ("mysql_plain", Some(b'M'), None),
        ("pg_plain", Some(b'P'), None),
        ("reject_client_role", None, None),
        ("reject_server_role", None, None),
        ("reject_missing_identity", None, None),
        ("mysql_upgrade_request", None, Some(client)),
        ("pg_upgrade_request", None, Some(client)),
        ("server_accept_request", None, Some(server)),
    ];
    let module = joined_task::module_from_units(
        &joined_task::probe_source("database_tls_transport.symbols"),
        "net/tcp.vr",
        &joined_task::probe_source("database_tls_transport.vr"),
        &[],
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    for (image, module) in [("source", module), ("wire", wire)] {
        let module = Arc::new(module);
        for (name, marker, missing_provider) in cases {
            if missing_provider
                .and_then(verum_vbc::intrinsics::lookup_intrinsic)
                .is_some()
            {
                continue;
            }
            let entry = module
                .find_function_by_name(&format!("core.net.tcp.{name}"))
                .unwrap();
            let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
            vm.run_global_ctors().unwrap();
            let socket = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
            let (mut peer, _) = listener.accept().unwrap();
            peer.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
            if marker.is_some() {
                peer.write_all(&[255]).unwrap();
            }
            let fd = Value::from_i64(socket.into_raw_fd().into());
            let result = vm.execute_function_with_args(entry, &[fd]);
            assert_eq!(
                result
                    .unwrap_or_else(|err| panic!("{image} {name}: {err}"))
                    .try_as_i64(),
                Some(73),
                "{image} {name}",
            );
            // Verify EOF with the VM still alive. Destruction of an interpreter
            // or the host process cannot account for closure of the socket.
            if let Some(marker) = marker {
                let mut received = [0; 3];
                peer.read_exact(&mut received).unwrap();
                assert_eq!(received, [marker, 0, 255], "{image} {name}");
            }
            let n = peer.read(&mut [0]).unwrap_or_else(|err| panic!("{image} {name}: {err}"));
            assert_eq!(n, 0, "{image} {name} sent unexpected bytes");
        }
    }
}
