//! Execute the public SQLite memory APIs with the standard library's source implementations.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn sqlite_heap_policy_and_statistics_share_exact_byte_accounting() {
    let declarations = "\
mod.vr
base/primitives.vr Int64.min
database/sqlite/native/soft_heap/limit.vr *
database/sqlite/native/memory_stats/counter.vr *
database/sqlite/native/memory_stats/engine.vr *
database/sqlite/native/soft_heap/pressure.vr PressureEvent
database/sqlite/native/soft_heap/engine.vr SoftHeapEngine SoftHeapAllocOutcome engine_new SoftHeapEngine.set_soft_limit SoftHeapEngine.set_hard_limit SoftHeapEngine.used_bytes SoftHeapEngine.plan SoftHeapEngine.note_reclaim SoftHeapEngine.note_allocation SoftHeapEngine.note_free SoftHeapEngine.try_allocate";
    let client =
        include_str!("../../../vcs/specs/L2-standard/database/sqlite/soft_heap/accounting.vr");
    let module = source::module_from_units(declarations, "mod.vr", client, &[]);
    source::check_both_images(module, "core.verify_heap_accounting", 73);
}
