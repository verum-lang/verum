#![cfg(all(feature = "codegen", feature = "ffi", target_os = "macos"))]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use std::{
    io::{Read, Write},
    net::{TcpListener, TcpStream},
    os::fd::{AsRawFd, IntoRawFd},
    sync::{mpsc, Arc},
    thread,
    time::Duration,
};
use verum_common::List;
use verum_vbc::{interpreter::Interpreter, Value};

fn pair(listener: &TcpListener) -> (TcpStream, TcpStream) {
    let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (peer, _) = listener.accept().unwrap();
    for socket in [&client, &peer] {
        socket
            .set_read_timeout(Some(Duration::from_secs(5)))
            .unwrap();
    }
    (client, peer)
}

#[test]
fn interrupting_a_read_preserves_writes_and_retired_handles_leave_reused_descriptors_alone() {
    let compiled = joined_task::module_with_rosters(
        "net/tcp.vr",
        &joined_task::probe_source("tcp_read_interrupt.vr"),
        &["tcp_read_interrupt.symbols"],
    );
    let bytes = verum_vbc::serialize::serialize_module(&compiled).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    for (layer, image) in [("source", compiled), ("wire", wire)] {
        let exercise = image
            .find_function_by_name("core.net.tcp.exercise_read_half")
            .unwrap();
        let retire = image
            .find_function_by_name("core.net.tcp.retire_read_lease")
            .unwrap();
        let number = image
            .find_function_by_name("core.net.tcp.retired_number")
            .unwrap();
        let stop = image
            .find_function_by_name("core.net.tcp.stop_after_retirement")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        vm.run_global_ctors().unwrap();
        for cancel_first in [false, true] {
            let (client, mut peer) = pair(&listener);
            let mut reader = client.try_clone().unwrap();
            let (entered, waiting) = mpsc::sync_channel(0);
            let (finished, result) = mpsc::channel();
            let read = thread::spawn(move || {
                entered.send(()).unwrap();
                finished.send(reader.read(&mut [0])).unwrap();
            });
            waiting.recv().unwrap();
            assert!(matches!(
                result.recv_timeout(Duration::from_millis(20)),
                Err(mpsc::RecvTimeoutError::Timeout)
            ));
            let value = vm
                .execute_function_with_args(
                    exercise,
                    &[
                        Value::from_i64(i64::from(client.into_raw_fd())),
                        Value::from_bool(cancel_first),
                    ],
                )
                .unwrap();
            assert_eq!(
                value.try_as_i64(),
                Some(73),
                "{layer}, early={cancel_first}"
            );
            assert_eq!(
                result
                    .recv_timeout(Duration::from_secs(5))
                    .unwrap()
                    .unwrap(),
                0
            );
            read.join().unwrap();
            let mut written = [0];
            peer.read_exact(&mut written).unwrap();
            assert_eq!(written, [73]);
            assert_eq!(peer.read(&mut [0]).unwrap(), 0);
        }

        let (old, mut peer) = pair(&listener);
        let cancel = vm
            .execute_function_with_args(retire, &[Value::from_i64(i64::from(old.into_raw_fd()))])
            .unwrap();
        assert_eq!(peer.read(&mut [0]).unwrap(), 0);
        let target = vm.execute_function(number).unwrap().try_as_i64().unwrap() as i32;
        assert!(target >= 0);
        let (mut replacement, mut other) = pair(&listener);
        let mut duplicates = List::new();
        while replacement.as_raw_fd() != target && other.as_raw_fd() != target {
            let duplicate = replacement.try_clone().unwrap();
            let fd = duplicate.as_raw_fd();
            assert!(fd <= target, "{layer}: missed retired socket {target}");
            duplicates.push(duplicate);
            if fd == target {
                break;
            }
        }
        let value = vm.execute_function_with_args(stop, &[cancel]).unwrap();
        assert_eq!(value.try_as_i64(), Some(73));
        other.write_all(b"a").unwrap();
        let mut marker = [0];
        replacement.read_exact(&mut marker).unwrap();
        assert_eq!(marker, *b"a");
        replacement.write_all(b"b").unwrap();
        other.read_exact(&mut marker).unwrap();
        assert_eq!(marker, *b"b");
    }
}
