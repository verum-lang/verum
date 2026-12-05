#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn a_ready_send_skips_waker_cloning_and_registration_rechecks_capacity_and_closure() {
    let module = joined_task::module_with_rosters(
        "async/channel.vr",
        &joined_task::probe_source("send_registration.vr"),
        &["deque_operations.symbols", "mpsc_receive.symbols"],
    );
    joined_task::check_both_images(module, "core.async.channel.probe_send_registration", 73);
}
