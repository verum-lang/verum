#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn fresh_tuple_members_transfer_and_borrows_keep_their_owner() {
    let module = joined_task::module_with_units(
        "async/channel.vr",
        include_str!("fixtures/owned_tuple_projection.vr"),
        &[(
            "async/channel.vr",
            "oneshot OneshotInner OneshotSender OneshotReceiver close_oneshot OneshotSender<T>.send Drop@OneshotSender<T>.drop Drop@OneshotReceiver<T>.drop",
        )],
    );
    joined_task::check_both_images(module.clone(), "core.async.channel.probe_tuple_projection", 73);
    joined_task::check_both_images(module, "core.async.channel.probe_borrowed_tuple_storage", 73);
}
