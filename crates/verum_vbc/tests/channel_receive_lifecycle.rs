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
