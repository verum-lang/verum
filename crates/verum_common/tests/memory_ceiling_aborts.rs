//! The seatbelt has to be shown to fasten.
//!
//! `BudgetedAllocator` ends the process when live bytes cross the
//! ceiling, so the behaviour cannot be asserted in-process: the
//! assertion would die with it. The test therefore re-runs ITSELF as a
//! child with a deliberately tiny ceiling (64 MB), has the child
//! allocate past it, and checks that the child stopped the way it
//! promises to — with the ceiling's own exit status and the ceiling
//! message on stderr.
//!
//! The megabyte knob exists for this: an earlier version used the
//! smallest GB ceiling and had to allocate a gigabyte to see the
//! seatbelt fasten, which on a loaded machine hung instead of
//! finishing. A guard's test must be cheap, or it stops being run.
//!
//! Without this, the ceiling would be a comment. The defect it guards
//! against is precisely a guard that does not guard: `ulimit -v` on
//! macOS reports success, leaves the limit unlimited, and lets the
//! machine fill up — which is why this allocator exists at all.

use std::process::Command;

/// Set in the child to select the allocating branch.
const CHILD_MARKER: &str = "VERUM_MEMORY_CEILING_TEST_CHILD";

#[global_allocator]
static ALLOC: verum_common::memory_budget::BudgetedAllocator =
    verum_common::memory_budget::BudgetedAllocator::new();

#[test]
fn crossing_the_ceiling_aborts_with_a_legible_message() {
    if let Ok(_mode) = std::env::var(CHILD_MARKER) {
        #[cfg(windows)]
        if _mode == "detached" {
            #[link(name = "kernel32")]
            unsafe extern "system" {
                fn SetStdHandle(which: u32, handle: std::os::windows::io::RawHandle) -> i32;
            }
            // SAFETY: remove STD_ERROR_HANDLE only in this disposable child.
            let ok = unsafe { SetStdHandle(-12_i32 as u32, std::ptr::null_mut()) };
            assert_ne!(ok, 0, "could not disconnect stderr");
        }
        // Child: allocate past a 64 MB ceiling in chunks the allocator
        // sees one at a time, and keep them live so the count climbs.
        let mut held: Vec<Vec<u8>> = Vec::new();
        for _ in 0..8 {
            held.push(vec![7u8; 16 * 1024 * 1024]);
        }
        // Unreachable when the ceiling works; touch the data so the
        // optimiser cannot elide the allocations if it ever does not.
        println!("child survived with {} blocks", held.len());
        return;
    }

    let output = run_child("redirected");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("MEMORY CEILING REACHED"),
        "child died without the ceiling message; stderr was:\n{}",
        stderr
    );
    assert!(
        stderr.contains("VERUM_MEMORY_CEILING_GB"),
        "the message must name the knob that changes it; stderr was:\n{}",
        stderr
    );
    assert!(stderr.contains("ceiling 64 MB"), "wrong limit: {stderr}");

    #[cfg(windows)]
    {
        let detached = run_child("detached");
        assert!(detached.stderr.is_empty());
    }
}

fn run_child(mode: &str) -> std::process::Output {
    let exe = std::env::current_exe().expect("test binary path");
    let output = Command::new(exe)
        .arg("crossing_the_ceiling_aborts_with_a_legible_message")
        .arg("--exact")
        .arg("--nocapture")
        .env(CHILD_MARKER, mode)
        .env("VERUM_MEMORY_CEILING_MB", "64")
        .output()
        .expect("spawn child");

    assert_eq!(
        output.status.code(),
        Some(verum_common::memory_budget::EXIT_CODE_MEMORY_CEILING),
        "unexpected child termination: {output:?}"
    );
    output
}
