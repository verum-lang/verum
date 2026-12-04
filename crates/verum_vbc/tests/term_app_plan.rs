#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn terminal_plan_runs_sequence_children_in_order_and_completes_groups_once() {
    let module = joined_task::module_from_units(
        concat!(
            include_str!("fixtures/deque_resize.symbols"),
            include_str!("fixtures/term_app_plan.symbols"),
        ),
        "term/app/app.vr",
        include_str!("fixtures/term_app_plan.vr"),
        &[],
    );
    joined_task::check_both_images(module.clone(), "core.term.app.app.verify_child_order", 73);
    joined_task::check_both_images(module, "core.term.app.app.verify_subscriptions", 73);
}
