#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn sqlite_string_builder_preserves_bytes_and_rejects_partial_appends() {
    let suite = include_str!("../../../vcs/specs/L2-standard/database/sqlite/sqlite3_str_builder_api/str_builder_smoke.vr");
    let probe = format!("{suite}\nfn run_builder_suite() -> Int {{ main(); 1 }}");
    let module = source::module_with_rosters("mod.vr", &probe, &[
        "text_mutation.symbols", "sqlite_string_builder.symbols",
    ]);
    source::check_both_images(module, "core.run_builder_suite", 1);
}
