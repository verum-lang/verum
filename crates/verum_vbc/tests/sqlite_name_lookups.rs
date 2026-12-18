#![cfg(feature = "codegen")]
//! Name lookups compare an in-bounds Text element and preserve stack order.
#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn sqlite_name_lookups_compare_text_and_release_the_last_matching_savepoint() {
    let sources = [
        ("database/sqlite/native/changegroup/group.vr", r#"
            fn probe_tables() -> Int {
                let mut group = new_group(2_i64);
                group.note_table("north");
                group.note_table("south");
                group.note_table("north");
                if group.tables.len() != 2 { return 11; }
                if group.tables[0] != "north" || group.tables[1] != "south" { return 12; }
                73
            }
        "#),
        ("database/sqlite/native/compile_options_pragma/flags.vr", r#"
            fn probe_options() -> Int {
                if has_option("x", []) { return 13; }
                if !has_option("y", ["x", "y"]) { return 14; }
                if has_option("Y", ["x", "y"]) { return 15; }
                let options: List<Text> = ["a", "y"];
                if !is_available(&resolve("y", "z", &options)) { return 29; }
                if is_available(&resolve("y", "a", &options)) { return 30; }
                if is_available(&resolve("x", "z", &options)) { return 31; }
                73
            }
        "#),
        ("database/sqlite/native/drop_modules/keep_list.vr", r#"
            fn probe_keep() -> Int {
                let mut keep = new_keep_list();
                if !keep.add("north") || !keep.add("south") { return 16; }
                if keep.add("south") || keep.len() != 2 { return 17; }
                if keep.contains(&"other") { return 18; }
                73
            }
        "#),
        ("database/sqlite/native/savepoint_ops_api/stack.vr", r#"
            fn probe_stack() -> Int {
                let mut stack = new_stack();
                if outcome_is_ok(&stack.apply(&SoRelease("missing"))) { return 19; }
                let _ = stack.apply(&SoBegin("outer"));
                let _ = stack.apply(&SoBegin("middle"));
                let _ = stack.apply(&SoBegin("outer"));
                let _ = stack.apply(&SoBegin("inner"));
                if !outcome_is_ok(&stack.apply(&SoRollbackTo("outer"))) { return 20; }
                if stack.depth() != 3 { return 21; }
                if !outcome_is_ok(&stack.apply(&SoRelease("outer"))) { return 22; }
                if stack.depth() != 2 { return 23; }
                if !outcome_is_ok(&stack.apply(&SoRelease("outer"))) { return 24; }
                if !stack.is_empty() { return 25; }
                73
            }
        "#),
        ("database/sqlite/native/session_api/handle.vr", r#"
            fn probe_session() -> Int {
                let mut session = new_session(1_i64, "main");
                if session.has_table(&"north") { return 26; }
                if !session.attach("north") || !session.attach("south") { return 27; }
                if session.attach("north") || !session.has_table(&"south") { return 28; }
                73
            }
        "#),
    ];
    let base = joined_task::module_with_source_probes(
        &joined_task::probe_source("sqlite_names.symbols"),
        &sources,
        &[
            ("database/sqlite/native/changegroup/group.vr", "*"),
            ("database/sqlite/native/compile_options_pragma/flags.vr", "*"),
            ("database/sqlite/native/drop_modules/keep_list.vr", "*"),
            ("database/sqlite/native/savepoint_ops_api/op.vr", "*"),
            ("database/sqlite/native/savepoint_ops_api/stack.vr", "*"),
            ("database/sqlite/native/session_api/handle.vr", "*"),
        ],
    );
    for path in [
        "changegroup.group.probe_tables",
        "compile_options_pragma.flags.probe_options",
        "drop_modules.keep_list.probe_keep",
        "savepoint_ops_api.stack.probe_stack",
        "session_api.handle.probe_session",
    ] {
        let name = format!("core.database.sqlite.native.{path}");
        joined_task::check_both_images(base.clone(), &name, 73);
    }
}
