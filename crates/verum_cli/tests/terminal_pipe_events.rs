#![cfg(any(target_os = "linux", target_os = "macos"))]

use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

#[test]
fn cancel_an_idle_terminal_read_then_deliver_both_keys_and_eof() {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/terminal_pipe_client.vr");
    let mut child = Command::new(env!("CARGO_BIN_EXE_verum"))
        .args(["run", "--interp"])
        .arg(fixture)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("start terminal event client");
    let stdout = child.stdout.take().unwrap();
    let (observed, pending) = mpsc::channel();
    let reader = std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if line == "terminal pipe pending" {
                let _ = observed.send(());
            }
        }
    });
    let deadline = Instant::now() + Duration::from_secs(90);
    let waiting = pending.recv_timeout(deadline.saturating_duration_since(Instant::now()));
    let supplied = waiting.as_ref().ok().map(|_| {
        let mut input = child.stdin.take().unwrap();
        input.write_all(b"Ab")
    });
    let status = loop {
        if let Some(status) = child.try_wait().expect("check terminal event client") {
            break status;
        }
        if waiting.is_err() || Instant::now() >= deadline {
            let _ = child.kill();
            break child.wait().expect("reap stalled terminal event client");
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    reader.join().unwrap();
    waiting.expect("the idle terminal read must yield to the other select arm");
    supplied.expect("pending input").expect("supply two keys");
    assert!(
        status.success(),
        "terminal event client exited with {status}"
    );
}
