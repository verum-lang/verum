//! T6838. Keep the subprocess probe at the crate root for --exact.
#[path = "../src/commands/test/shared_budget.rs"]
mod shared_budget;

use shared_budget::SharedBudget;
use std::fs;
use std::io::ErrorKind;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

const PROBE: Duration = Duration::ZERO;

#[test]
fn requested_is_a_ceiling_and_an_occupied_first_slot_does_not_block_the_second() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path().join("budget");
    let first = SharedBudget::acquire(&dir, 1, PROBE).unwrap();
    assert_eq!(first.workers(), 1);
    let second = SharedBudget::acquire(&dir, 1, PROBE).unwrap();
    assert_eq!(second.workers(), 1);
    drop(first);
    // The first slot is free and the second busy. Return a partial grant
    // even at zero timeout. Do not wait for a full batch.
    let partial = SharedBudget::acquire(&dir, 2, PROBE).unwrap();
    assert_eq!(partial.workers(), 1);
    let error = SharedBudget::acquire(&dir, 1, PROBE).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::TimedOut);
    drop((second, partial));
    let full = SharedBudget::acquire(&dir, usize::MAX, PROBE).unwrap();
    assert_eq!(full.workers(), 2);
}

#[test]
fn contention_times_out_and_reuses_unchanged_markers() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let marker = dir.join("worker-0.lock");
    fs::write(&marker, b"existing marker").unwrap();
    let owner = SharedBudget::acquire(dir, 2, PROBE).unwrap();
    let wait = Duration::from_millis(10);
    let start = Instant::now();
    let error = SharedBudget::acquire(dir, 1, wait).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::TimedOut);
    assert!(start.elapsed() >= wait);
    assert!(error.to_string().contains(&*dir.to_string_lossy()));
    drop(owner);
    assert_eq!(fs::read(&marker).unwrap(), b"existing marker");
    let next = SharedBudget::acquire(dir, 2, PROBE).unwrap();
    assert_eq!(next.workers(), 2);
}

#[test]
fn invalid_requests_and_unusable_directories_fail_closed() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path().join("not-a-directory");
    for (path, count) in [(Path::new("relative"), 1), (dir.as_path(), 0)] {
        let error = SharedBudget::acquire(path, count, PROBE).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::InvalidInput);
    }
    assert!(!dir.exists());
    fs::write(&dir, b"unchanged").unwrap();
    let error = SharedBudget::acquire(&dir, 1, PROBE).unwrap_err();
    assert_ne!(error.kind(), ErrorKind::TimedOut);
    assert!(error.to_string().contains(&*dir.to_string_lossy()));
    assert_eq!(fs::read(&dir).unwrap(), b"unchanged");
}

#[test]
fn filesystem_error_in_second_slot_releases_first_and_preserves_diagnostic() {
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    fs::create_dir(dir.join("worker-1.lock")).unwrap();
    let error = SharedBudget::acquire(dir, 2, PROBE).unwrap_err();
    assert_ne!(error.kind(), ErrorKind::TimedOut);
    assert!(error.to_string().contains("worker-1.lock"));
    let holder = SharedBudget::acquire(dir, 1, PROBE).unwrap();
    assert_eq!(holder.workers(), 1);
}

#[test]
fn independent_root_excluding_peer_releases_even_without_drop() {
    const CHILD: &str = "T6838_PRIVATE_CHILD_DIRECTORY";
    if let Some(path) = std::env::var_os(CHILD) {
        let dir = Path::new(&path);
        let lease = SharedBudget::acquire(dir, 2, PROBE).unwrap();
        assert_eq!(lease.workers(), 1);
        let error = SharedBudget::acquire(dir, 1, PROBE).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::TimedOut);
        // The guard is deliberately leaked only in this one-test process.
        // The OS must release its lock when the process exits.
        std::mem::forget(lease);
        println!("T6838 child held exactly one slot");
        return;
    }
    let root = tempfile::tempdir().unwrap();
    let parent = SharedBudget::acquire(root.path(), 1, PROBE).unwrap();
    let output = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "independent_root_excluding_peer_releases_even_without_drop",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(CHILD, root.path())
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(
        std::str::from_utf8(&output.stdout)
            .unwrap()
            .contains("T6838 child held exactly one slot")
    );
    let after_exit = SharedBudget::acquire(root.path(), 2, PROBE).unwrap();
    assert_eq!(after_exit.workers(), 1);
    drop((parent, after_exit));
    let all = SharedBudget::acquire(root.path(), 2, PROBE).unwrap();
    assert_eq!(all.workers(), 2);
}

fn suite() -> tempfile::TempDir {
    let root = tempfile::tempdir().unwrap();
    fs::write(
        root.path().join("Verum.toml"),
        "[cog]\nname=\"budget\"\nversion=\"0.1.0\"\n[test]\nparallel=true\n",
    )
    .unwrap();
    let tests = root.path().join("tests");
    fs::create_dir(&tests).unwrap();
    fs::write(
        tests.join("alpha.vr"),
        "@test fn active_one() {}\n@test @ignore fn deferred() {}\nfn main() {}\n",
    )
    .unwrap();
    fs::write(
        tests.join("beta.vr"),
        "@test fn active_two() {}\nfn main() {}\n",
    )
    .unwrap();
    root
}

fn runner(project: &Path, state: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_verum"));
    cmd.current_dir(project)
        .args(["test", "--interp", "--format=json"])
        .env("VERUM_STATE_DIR", state)
        .env_remove("VERUM_TEST_NO_ISOLATE")
        .env_remove("VERUM_TEST_INTERP_CHILD")
        .env_remove("VERUM_TEST_AOT_CHILD")
        .env_remove("VERUM_TEST_CHILD_FILE")
        .env_remove("VERUM_TEST_CHILD_VERIFY");
    cmd
}

#[test]
fn file_children_share_the_grant_and_suite_reports_actual_workers() {
    let root = suite();
    let state = tempfile::tempdir().unwrap();
    // Hold one execution slot throughout. The root must reserve just one
    // job, then each child must claim the other slot without deadlocking.
    let dir = state.path().join("test-workers");
    let peer = SharedBudget::acquire(&dir, 1, PROBE).unwrap();
    let out = runner(root.path(), state.path())
        // Stale metadata inherited from another CLI must neither route
        // this root to verum-aot nor narrow discovery to a foreign file.
        .env("VERUM_TEST_AOT_CHILD", "1")
        .env("VERUM_TEST_CHILD_FILE", "foreign.vr")
        .env("VERUM_TEST_CHILD_VERIFY", "unknown")
        .args(["--release", "--test-threads=8"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let rows: verum_common::List<serde_json::Value> = std::str::from_utf8(&out.stdout)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(rows.len(), 5, "{rows:?}");
    assert_eq!(rows[0]["event"], "suite");
    assert_eq!(rows[0]["threads"], 1);
    assert_eq!(rows[0]["selected"], 2);
    assert_eq!(rows[1]["name"], "alpha::active_one");
    assert_eq!(rows[2]["name"], "beta::active_two");
    assert_eq!(rows[3]["outcome"], "ignored");
    assert_eq!(rows[4]["event"], "summary");
    assert_eq!(rows[4]["passed"], 2);
    assert_eq!(rows[4]["failed"], 0);
    assert_eq!(rows[4]["ignored"], 1);
    let released = SharedBudget::acquire(&dir, 2, PROBE).unwrap();
    assert_eq!(released.workers(), 1);
    drop((peer, released));
}

#[test]
fn listing_and_empty_selection_bypass_locks_but_a_serial_root_fails_on_io_error() {
    let root = suite();
    let state = root.path().join("blocked");
    fs::write(&state, b"file").unwrap();
    for arg in ["--list", "--filter=no_such_case"] {
        let out = runner(root.path(), &state).arg(arg).output().unwrap();
        assert!(out.status.success(), "{out:?}");
    }
    for marker in ["VERUM_TEST_INTERP_CHILD", "VERUM_TEST_AOT_CHILD"] {
        // A nested CLI has its own command line, so it needs a slot even
        // when its caller happens to have the old private variables set.
        let out = runner(root.path(), &state)
            .env(marker, "1")
            .args(["--test-threads=1", "--filter=active_one"])
            .output()
            .unwrap();
        assert!(!out.status.success(), "{out:?}");
        let error = std::str::from_utf8(&out.stderr).unwrap();
        assert!(error.contains("test-workers"), "{error}");
        assert!(out.stdout.is_empty(), "suite event must follow admission");
    }
    assert_eq!(fs::read(state).unwrap(), b"file");
}

#[test]
fn malformed_child_requests_cannot_change_files_or_reenter_dispatch() {
    let root = suite();
    #[cfg(unix)]
    let project = root.path().canonicalize().unwrap();
    #[cfg(not(unix))]
    let project = root.path();
    for (file, args, diagnostic) in [
        (
            "unlisted.vr",
            &["--test-threads=1"][..],
            "one discovered test file",
        ),
        (
            "alpha.vr",
            &["--test-threads=2"],
            "require --test-threads 1",
        ),
        (
            "alpha.vr",
            &["--test-threads=1", "--filter=active_two"],
            "selection no longer matches",
        ),
        (
            "alpha.vr",
            &["--test-threads=1", "-Z", "test.differential=true"],
            "isolation disagrees",
        ),
    ] {
        let out = runner(root.path(), &root.path().join("state"))
            .arg("--verum-test-interp-file")
            .arg(project.join("tests").join(file))
            .args(args)
            .output()
            .unwrap();
        assert!(!out.status.success(), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        let error = std::str::from_utf8(&out.stderr).unwrap();
        assert!(error.contains(diagnostic), "{error}");
    }
}

#[test]
fn direct_interp_file_must_acquire_an_execution_slot() {
    let root = suite();
    let state = root.path().join("blocked");
    fs::write(&state, b"file").unwrap();
    #[cfg(unix)]
    let project = root.path().canonicalize().unwrap();
    #[cfg(not(unix))]
    let project = root.path();
    let out = runner(root.path(), &state)
        .args(["--test-threads=1", "--verum-test-interp-file"])
        .arg(project.join("tests/alpha.vr"))
        .output()
        .unwrap();
    assert!(!out.status.success(), "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    let error = std::str::from_utf8(&out.stderr).unwrap();
    assert!(error.contains("test-workers"), "{error}");
}

#[test]
fn running_worker_retains_admission_after_dispatcher_disappears() {
    use shared_budget::{Admission, Role};
    use std::io::{BufRead, BufReader, Read, Write};
    use std::process::Stdio;

    const CHILD: &str = "T6838_EXECUTION_PROBE";
    const READY: &str = "T6838 worker acquired";
    if let Some(dir) = std::env::var_os(CHILD) {
        let grant = Admission::acquire(Path::new(&dir), 1, PROBE, Role::Worker).unwrap();
        assert_eq!(grant.workers(), 1);
        println!("{READY}");
        std::io::stdout().flush().unwrap();
        // The panic=abort test harness may execute this test with null
        // stdin. Wait on a separate release marker with a finite timeout.
        let deadline = Instant::now() + Duration::from_secs(20);
        while !Path::new(&dir).join("finish").exists() {
            assert!(Instant::now() < deadline, "parent did not finish the probe");
            std::thread::sleep(Duration::from_millis(10));
        }
        // Deliberately do not rely on destructors in this nested process.
        std::mem::forget(grant);
        return;
    }
    let root = tempfile::tempdir().unwrap();
    let dir = root.path();
    let parent = Admission::acquire(dir, 2, PROBE, Role::Dispatcher).unwrap();
    assert_eq!(parent.workers(), 2);
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "running_worker_retains_admission_after_dispatcher_disappears",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(CHILD, dir)
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    assert!(
        output
            .by_ref()
            .lines()
            .any(|line| line.unwrap().contains(READY))
    );
    drop(parent);
    let survivor = Admission::acquire(dir, 2, PROBE, Role::Local).unwrap();
    assert_eq!(survivor.workers(), 1);
    for role in [Role::Dispatcher, Role::Local, Role::Worker] {
        let error = Admission::acquire(dir, 1, PROBE, role).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::TimedOut);
    }
    fs::write(dir.join("finish"), b"done").unwrap();
    assert!(child.wait().unwrap().success());
    let retry = Admission::acquire(dir, 1, PROBE, Role::Worker).unwrap();
    assert_eq!(retry.workers(), 1);
    drop((retry, survivor));
    assert_eq!(
        Admission::acquire(dir, 2, PROBE, Role::Local)
            .unwrap()
            .workers(),
        2
    );
}
