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
    joined_task::check_both_images(module.clone(), "core.async.channel.probe_borrowed_tuple_storage", 73);
    joined_task::check_both_images(module.clone(), "core.async.channel.probe_thrown_value_across_drop", 73);

    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (layer, img) in [("source", module), ("wire", wire)] {
        let entry = img.find_function_by_name("core.async.channel.probe_unhandled_drop_throw").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(img.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let err = vm
            .execute_function(entry)
            .expect_err(&format!("{layer}: unhandled drop throw must surface host error"));
        assert!(
            matches!(err, verum_vbc::interpreter::InterpreterError::Panic { ref message } if message.contains("unhandled exception: 37")),
            "{layer}: unexpected host error: {err:?}",
        );
    }
}
