//! Execute the public state machines on their real list and phase representations.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn shutdown_and_vtab_cursors_publish_each_selected_transition_once() {
    let client = r#"
        mount core.collections.list.List;
        mount core.database.sqlite.native.shutdown.engine.engine_new;
        mount core.database.sqlite.native.shutdown.phase.ShutdownPhase;
        mount core.database.sqlite.native.shutdown.subsystem.ShutdownSubsystem;
        mount core.database.sqlite.native.vtab_helpers.in_iter.new_iterator;

        fn probe() -> Int {
            let mut engine = engine_new();
            assert(engine.drive_to_completion(0) == 0);
            engine.advance();
            assert(engine.current_phase() is ShutdownPhase.SpDraining(ShutdownSubsystem.SsHeap));
            engine.advance();
            assert(engine.current_phase() is ShutdownPhase.SpClosing(ShutdownSubsystem.SsHeap));
            assert(engine.drive_to_completion(20) == 9 && engine.is_done());
            assert(engine.drive_to_completion(1) == 0);
            let mut failed = engine_new();
            failed.fail("reason");
            failed.advance();
            match failed.current_phase() {
                ShutdownPhase.SpFailed(reason) => assert(reason == "reason"),
                _ => panic("shutdown lost its failure"),
            };
            let mut empty = new_iterator(List<Int64>.new());
            assert(empty.sqlite3_vtab_in_next() == 101 && empty.is_done());
            let mut ids: List<Int64> = List.new();
            ids.push(11_i64);
            ids.push(22_i64);
            let mut rows = new_iterator(ids);
            assert(rows.sqlite3_vtab_in_next() == 101 && !rows.is_done());
            assert(rows.sqlite3_vtab_in_first() == 100);
            assert(rows.sqlite3_vtab_in_first() == 0);
            assert(rows.sqlite3_vtab_in_next() == 100);
            assert(rows.sqlite3_vtab_in_next() == 101 && rows.is_done());
            assert(rows.sqlite3_vtab_in_next() == 101);
            73
        }
    "#;
    let module = source::module_with_units("mod.vr", client, &[
        ("collections/mod.vr", "mount:List"),
        ("database/sqlite/native/shutdown/engine.vr", "*"),
        ("database/sqlite/native/shutdown/phase.vr", "*"),
        ("database/sqlite/native/shutdown/subsystem.vr", "*"),
        ("database/sqlite/native/vtab_helpers/in_iter.vr", "*"),
    ]);
    source::check_both_images(module, "core.probe", 73);
}
