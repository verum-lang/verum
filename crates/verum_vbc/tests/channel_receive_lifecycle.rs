#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

const ONESHOT: &str = "RecvError OneshotInner OneshotSender OneshotReceiver close_oneshot oneshot OneshotSender<T>.send Drop@OneshotSender<T>.drop Drop@OneshotReceiver<T>.drop Future@OneshotReceiver<T>.poll";

#[test]
fn a_dropped_endpoint_wakes_its_peer_and_preserves_an_unsent_value() {
    let module = joined_task::module_with_units(
        "async/channel.vr",
        &joined_task::probe_source("database_channel.vr"),
        &[("async/channel.vr", ONESHOT)],
    );
    joined_task::check_both_images(module, "core.async.channel.probe_oneshot", 73);
}

#[test]
fn cancelled_readers_release_the_next_waiter_and_deliver_each_item_once() {
    let module = joined_task::module_with_rosters(
        "async/channel.vr", &joined_task::probe_source("serialized_receive.vr"),
        &["deque_operations.symbols", "mpsc_receive.symbols"],
    );
    joined_task::check_both_images(module, "core.async.channel.probe_serialized_receive", 73);
}

#[test]
fn public_receive_futures_own_their_registrations_and_skip_ready_waker_clones() {
    let module = joined_task::module_with_rosters(
        "async/channel.vr",
        &joined_task::probe_source("distinct_receiver_wakes.vr"),
        &["deque_operations.symbols", "mpsc_receive.symbols"],
    );
    joined_task::check_both_images(module, "core.async.channel.probe_pending_readers", 73);
}
