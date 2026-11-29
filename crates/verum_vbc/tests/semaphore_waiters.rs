#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn cancelling_the_notified_head_hands_its_permit_to_the_next_live_waiter() {
    let module = joined_task::module_with_rosters(
        "async/semaphore.vr",
        &joined_task::probe_source("semaphore_waiters.vr"),
        &["deque_operations.symbols", "semaphore_waiters.symbols"],
    );
    joined_task::check_both_images(module, "core.async.semaphore.probe_permits", 73);
}
