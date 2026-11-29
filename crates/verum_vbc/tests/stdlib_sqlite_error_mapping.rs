//! Execute SQLite's VFS and public error mappings through both VBC images.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn actual_sqlite_error_mapping() {
    let error_declarations: verum_common::List<_> =
        include_str!("fixtures/sqlite_adapter_errors.symbols")
            .lines()
            .map(|line| line.split_once(' ').unwrap_or((line, "")))
            .collect();
    let module = source::module_from_units(
        include_str!("fixtures/text_mutation.symbols"),
        "mod.vr",
        include_str!("../../../vcs/specs/L2-standard/database/sqlite/adapter_errors.vr"),
        &error_declarations,
    );
    source::check_both_images(module, "core.verify_sqlite_error_bridge", 73);
}
