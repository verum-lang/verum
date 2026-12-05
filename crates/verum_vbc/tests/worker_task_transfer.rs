#![cfg(feature = "codegen")]
#[path = "fixtures/joined_task.rs"]
#[allow(dead_code)]
mod joined_task;

#[test]
fn popped_and_stolen_tasks_keep_their_owners_after_the_worker_drops() {
    let module = joined_task::module_with_units(
        "async/executor.vr",
        include_str!("fixtures/worker_task_transfer.vr"),
        &[
            ("async/executor.vr", "ChaseLevDeque.new ChaseLevDeque.pop_local ChaseLevDeque.try_steal WorkerSlot.empty WorkerSlot.pop_local WorkerSlot.try_steal"),
            ("collections/list.vr", "List<T>.grow"),
        ],
    );
    joined_task::check_both_images(module, "core.async.executor.probe_worker_transfer", 73);
}
