//! Drive the listener's command and socket loop against a PostgreSQL wire peer.
#![cfg(all(feature = "codegen", feature = "ffi", target_os = "macos"))]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use std::{
    io::{Read, Write},
    net::{Shutdown, TcpListener, TcpStream},
    sync::Arc,
    thread,
    time::Duration,
};
use verum_common::List;
use verum_vbc::{interpreter::Interpreter, Value};

fn frame(tag: u8, payload: &[u8]) -> List<u8> {
    let mut bytes = List::with_capacity(5 + payload.len());
    bytes.push(tag);
    bytes.extend_from_slice(&(4 + payload.len() as u32).to_be_bytes());
    bytes.extend_from_slice(payload);
    bytes
}

fn notice(pid: u32, channel: &[u8], payload: &[u8]) -> List<u8> {
    let mut body = List::with_capacity(6 + channel.len() + payload.len());
    body.extend_from_slice(&pid.to_be_bytes());
    body.extend_from_slice(channel);
    body.push(0);
    body.extend_from_slice(payload);
    body.push(0);
    frame(b'A', &body)
}

fn read_payload(peer: &mut TcpStream) -> List<u8> {
    let mut size = [0; 4];
    peer.read_exact(&mut size).unwrap();
    let size = u32::from_be_bytes(size);
    assert!((4..4096).contains(&size));
    let mut payload = List::from_elem(0, size as usize - 4);
    peer.read_exact(&mut payload).unwrap();
    payload
}

fn serve(peer: TcpListener, disconnected: bool) {
    let (mut peer, _) = peer.accept().unwrap();
    peer.set_read_timeout(Some(Duration::from_secs(8))).unwrap();
    let startup = read_payload(&mut peer);
    assert_eq!(&startup.as_slice()[..4], &196608u32.to_be_bytes());
    assert!(startup.windows(12).any(|arg| arg == b"user\0worker\0"));
    peer.write_all(&frame(b'R', &0u32.to_be_bytes())).unwrap();
    peer.write_all(&frame(b'Z', b"I")).unwrap();
    if disconnected {
        let mut terminate = [0; 5];
        peer.read_exact(&mut terminate).unwrap();
        assert_eq!(&terminate, b"X\0\0\0\x04");
    } else {
        let mut kind = [0];
        peer.read_exact(&mut kind).unwrap();
        assert_eq!(&kind, b"Q");
        assert_eq!(read_payload(&mut peer).as_slice(), b"LISTEN \"job_a\"\0");
        peer.write_all(&notice(41, b"job_a", b"first")).unwrap();
        peer.write_all(&notice(42, b"job_b", b"second")).unwrap();
        peer.write_all(&frame(b'C', b"LISTEN\0")).unwrap();
        peer.write_all(&frame(b'Z', b"I")).unwrap();
        peer.write_all(&notice(73, b"job_a", b"live")).unwrap();
        peer.shutdown(Shutdown::Write).unwrap();
    }
    assert_eq!(peer.read(&mut [0]).unwrap(), 0);
}

#[test]
fn listener_routes_interleaved_and_idle_frames_and_retires_a_quiet_disconnected_listener() {
    let compiled = joined_task::module_with_rosters(
        "database/postgres/async_listener.vr",
        &joined_task::probe_source("postgres_notification_delivery.vr"),
        &["postgres_notification_delivery.symbols"],
    );
    let bytes = verum_vbc::serialize::serialize_module(&compiled).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (layer, image) in [("source", compiled), ("wire", wire)] {
        let entry = image
            .find_function_by_name("core.database.postgres.async_listener.worker_wire_client")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        vm.run_global_ctors().unwrap();
        for disconnected in [false, true] {
            let socket = TcpListener::bind(("127.0.0.1", 0)).unwrap();
            let port = socket.local_addr().unwrap().port();
            let peer = thread::spawn(move || serve(socket, disconnected));
            let result = vm.execute_function_with_args(
                entry,
                &[Value::from_i64(i64::from(port)), Value::from_bool(disconnected)],
            ).unwrap();
            assert_eq!(result.try_as_i64(), Some(73), "{layer}, disconnected={disconnected}");
            peer.join().unwrap();
        }
    }
}

fn serve_public(listener: TcpListener, disconnect: bool) {
    let (mut peer, _) = listener.accept().unwrap();
    peer.set_read_timeout(Some(Duration::from_secs(8))).unwrap();
    let startup = read_payload(&mut peer);
    assert!(startup.windows(12).any(|field| field == b"user\0worker\0"));
    thread::sleep(Duration::from_millis(50));
    peer.write_all(&frame(b'R', &0u32.to_be_bytes())).unwrap();
    peer.write_all(&frame(b'Z', b"I")).unwrap();
    if !disconnect {
        let mut tag = [0];
        peer.read_exact(&mut tag).unwrap();
        assert_eq!(&tag, b"Q");
        assert_eq!(read_payload(&mut peer).as_slice(), b"LISTEN \"job_a\"\0");
        peer.write_all(&notice(41, b"job_a", b"first")).unwrap();
        peer.write_all(&notice(42, b"job_a", b"overflow")).unwrap();
        peer.write_all(&frame(b'C', b"LISTEN\0")).unwrap();
        peer.write_all(&frame(b'Z', b"I")).unwrap();
        peer.write_all(&notice(73, b"job_a", b"live-73")).unwrap();
        peer.read_exact(&mut tag).unwrap();
        assert_eq!(&tag, b"Q");
        assert_eq!(read_payload(&mut peer).as_slice(), b"UNLISTEN \"job_a\"\0");
        peer.write_all(&frame(b'C', b"UNLISTEN\0")).unwrap();
        peer.write_all(&frame(b'Z', b"I")).unwrap();
    }
    let mut terminate = [0; 5];
    peer.read_exact(&mut terminate).unwrap();
    assert_eq!(&terminate, b"X\0\0\0\x04");
    assert_eq!(peer.read(&mut [0]).unwrap(), 0);
}

#[test]
fn public_listener_serves_commands_and_independent_subscribers_after_startup() {
    let compiled = joined_task::module_with_rosters(
        "async/executor.vr",
        &joined_task::probe_source("postgres_listener_duplex.vr"),
        &[
            "postgres_notification_delivery.symbols",
            "postgres_listener_close.symbols",
            "postgres_listener_duplex.symbols",
        ],
    );
    let bytes = verum_vbc::serialize::serialize_module(&compiled).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (layer, image) in [("source", compiled), ("wire", wire)] {
        let entry = image.find_function_by_name("core.async.executor.worker_duplex").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        vm.run_global_ctors().unwrap();
        for disconnect in [false, true] {
            let socket = TcpListener::bind(("127.0.0.1", 0)).unwrap();
            let port = socket.local_addr().unwrap().port();
            let peer = thread::spawn(move || serve_public(socket, disconnect));
            let result = vm.execute_function_with_args(entry, &[
                Value::from_i64(i64::from(port)), Value::from_bool(disconnect),
            ]).unwrap();
            assert_eq!(result.try_as_i64(), Some(73), "{layer}, disconnect={disconnect}");
            peer.join().unwrap();
        }
    }
}
