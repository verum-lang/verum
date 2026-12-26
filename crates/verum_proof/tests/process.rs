#![cfg(feature = "process")]
use std::{
    path::Path,
    time::{Duration, Instant},
};
use verum_proof::{
    admission::{Judgment, PROFILE},
    process,
    proof_checker::{Certificate, Level, Term},
};
fn judgment() -> Vec<u8> {
    let ty = Term::Pi(
        Box::new(Term::Universe(Level::Concrete(0))),
        Box::new(Term::Pi(Box::new(Term::Var(0)), Box::new(Term::Var(1)))),
    );
    serde_json::to_vec(&Judgment {
        profile: PROFILE.into(),
        statement: ty.clone(),
        certificate: Certificate {
            term: Term::Lam(
                Box::new(Term::Universe(Level::Concrete(0))),
                Box::new(Term::Lam(Box::new(Term::Var(0)), Box::new(Term::Var(0)))),
            ),
            claimed_type: ty,
            metadata: Default::default(),
        },
    })
    .unwrap()
}
#[test]
fn actual_worker_replays_under_limits_and_rejects_bad_terms() {
    let exe = Path::new(env!("CARGO_BIN_EXE_verum-proof"));
    let report = process::replay(exe, &judgment());
    assert!(report.accepted, "{report:?}");
    let report = process::replay(exe, b"{\"accepted\":true}");
    assert!(!report.accepted);
    assert_eq!(report.diagnostic.unwrap().code, "invalid_certificate");
}
#[test]
fn missing_worker_and_exhausted_budget_do_not_become_proof_rejection() {
    let report = process::replay(Path::new("/nonexistent/verum-proof"), &judgment());
    assert_eq!(report.diagnostic.unwrap().code, "worker_unavailable");
    let start = Instant::now();
    let report = process::replay_with_deadline(
        Path::new(env!("CARGO_BIN_EXE_verum-proof")),
        &judgment(),
        Duration::ZERO,
    );
    assert!(!report.accepted);
    assert_eq!(report.diagnostic.unwrap().code, "wall_limit");
    assert!(start.elapsed() < Duration::from_secs(2));
}

#[cfg(unix)]
#[test]
fn inherited_input_file_limit_applies_before_spawn_and_only_beyond_the_ceiling() {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    use verum_proof::admission::{ReplayOutcome, Report};

    let exe = env!("CARGO_BIN_EXE_verum-proof");
    let restricted = |args: &[&str], bytes: &[u8], exit| {
        // POSIX shells may use 512- or 1024-byte blocks. Read the installed
        // value from the first worker before testing the byte boundary.
        let mut child = Command::new("/bin/sh")
            .args(["-c", "ulimit -f 8 && exec \"$0\" \"$@\"", exe])
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(bytes).unwrap();
        let result = child.wait_with_output().unwrap();
        assert_eq!(result.status.code(), Some(exit), "{:?}", result.status);
        serde_json::from_slice::<Report>(&result.stdout).unwrap()
    };
    let mut bytes = judgment();
    let short = restricted(&[], &bytes, 0);
    assert!(short.accepted);
    let ceiling = short.worker.unwrap().installed.unwrap().output_bytes;
    assert!(ceiling < process::OUTPUT_BYTES);
    bytes.resize(ceiling as usize, b' ');
    assert!(restricted(&[], &bytes, 0).accepted);
    bytes.push(b' ');
    let max = ceiling.to_string();
    for (args, code) in [
        (&[][..], "input_file_limit"),
        (&["--max-bytes", max.as_str()][..], "byte_limit"),
        (&["--wall-ms", "0"][..], "wall_limit"),
    ] {
        let report = restricted(args, &bytes, 3);
        assert_eq!(report.outcome, ReplayOutcome::ResourceExhausted);
        assert!(!report.accepted && report.worker.unwrap().installed.is_none());
        assert_eq!(report.diagnostic.unwrap().code, code);
    }
    // The 64 KiB native stdout budget does not cap a normal 1 MiB input.
    bytes.resize(process::OUTPUT_BYTES as usize + 1, b' ');
    assert!(process::replay(Path::new(exe), &bytes).accepted);
}
