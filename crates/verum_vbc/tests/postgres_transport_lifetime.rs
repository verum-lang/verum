#![cfg(all(feature = "codegen", feature = "ffi", target_os = "macos"))]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use std::{
    io::Read,
    net::{TcpListener, TcpStream},
    os::fd::IntoRawFd,
    sync::Arc,
    time::Duration,
};
use verum_vbc::{Value, interpreter::Interpreter};

#[test]
fn plain_and_tls_stream_owners_close_the_socket_on_success_and_early_return() {
    let sources = [
        ("mod.vr", ""),
        ("base/mod.vr", "Maybe Result"),
        ("base/maybe.vr", "Maybe"),
        ("base/result.vr", "Result Try@Result<T,E>.branch FromResidual@Result<T,E>.from_residual"),
        ("base/ops.vr", "Try FromResidual ControlFlow Never"),
        ("base/protocols.vr", "Drop From From@T.from Default"),
        (
            "sys/common.vr",
            "FileDesc FileDesc.INVALID FileDesc.from_raw FileDesc.is_valid OSError OSError.new",
        ),
        ("sys/error.vr", "OSErrorKind"),
        (
            "sys/darwin/libsystem.vr",
            "safe_close close errno __error errno_to_message",
        ),
        ("sys/darwin/errno.vr", "errno_name *const"),
        (
            "net/addr.vr",
            "SocketAddr SocketAddr.new_v4 SocketAddrV4 SocketAddrV4.new SocketAddrV6 Ipv4Addr Ipv4Addr.new Ipv4Addr.localhost Ipv6Addr",
        ),
        ("net/tcp.vr", "TcpStream Drop@TcpStream.drop"),
        ("net/tls.vr", "TlsStream TlsSession TlsVersion"),
        ("database/postgres/pg_stream.vr", "PgStream"),
    ];
    // Only the TCP descriptor crosses the host boundary. The TLS branch
    // exercises ownership of an established stream without negotiating on it.
    let probes = [
        (
            "net/tcp.vr",
            r#"
            public fn fixture_tcp(fd:Int)->TcpStream {
                TcpStream { fd:FileDesc.from_raw(fd), peer_addr:SocketAddr.new_v4(Ipv4Addr.localhost(), 5432) }
            }"#,
        ),
        (
            "net/tls.vr",
            r#"
            public fn fixture_tls(tcp:TcpStream)->TlsStream {
                TlsStream {inner:tcp,session:TlsSession{handle:0},alpn_protocol:Maybe.None,negotiated_version:Maybe.None}
            }"#,
        ),
        (
            "database/postgres/pg_stream.vr",
            r#"
            mount core.net.tcp.fixture_tcp;
            mount core.net.tls.fixture_tls;
            type Session is { stream: PgStream };
            implement Session {
                fn close(self) -> Result<(), Int> { Result.Ok(()) }
            }
            fn work(fd: Int, encrypted: Bool, early: Bool) -> Result<Session, Int> {
                let tcp: TcpStream = fixture_tcp(fd);
                let stream: PgStream = if encrypted { PsTls(fixture_tls(tcp)) } else { PsPlain(tcp) };
                let session = Session { stream };
                let startup: Result<(), Int> = if early { Result.Err(9) } else { Result.Ok(()) };
                startup?;
                Result.Ok(session)
            }
            fn retire(fd: Int, encrypted: Bool, early: Bool) -> Int {
                match work(fd, encrypted, early) {
                    Result.Ok(session) => match session.close() { Result.Ok(()) => 73, _ => 0 },
                    Result.Err(9) => 73,
                    _ => 0,
                }
            }"#,
        ),
    ];
    let module = joined_task::module_with_source_probes("", &probes, &sources);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    for (image, module) in [("source", module), ("wire", wire)] {
        let entry = module
            .find_function_by_name("core.database.postgres.pg_stream.retire")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
        vm.run_global_ctors().unwrap();
        for encrypted in [false, true] {
            for early in [false, true] {
                let owned = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
                let (mut peer, _) = listener.accept().unwrap();
                peer.set_read_timeout(Some(Duration::from_millis(500)))
                    .unwrap();
                let result = vm
                    .execute_function_with_args(
                        entry,
                        &[
                            Value::from_i64(owned.into_raw_fd().into()),
                            Value::from_bool(encrypted),
                            Value::from_bool(early),
                        ],
                    )
                    .unwrap();
                assert_eq!(result.try_as_i64(), Some(73));
                assert_eq!(
                    peer.read(&mut [0u8; 1]).unwrap(),
                    0,
                    "{image} encrypted={encrypted} early={early}"
                );
            }
        }
    }
}
