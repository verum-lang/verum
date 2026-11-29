//! Source and validated wire retire live input owners before resuming a handler.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn nested_unwind_retires_only_the_owners_still_in_each_callee() {
    let module = joined_task::module_from_units("base/protocols.vr Drop", "base/protocols.vr",
        include_str!("fixtures/unwound_owners.vr"), &[]);
    joined_task::check_both_images(module, "core.base.protocols.main", 73);
}
