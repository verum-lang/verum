#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn buffer_merge_preserves_wide_columns_and_detects_underline_only_changes() {
    let probe = source::probe_source("terminal_render_cells.vr");
    let module = source::module_with_rosters("mod.vr", &probe, &[
        "text_mutation.symbols", "terminal_render_cells.symbols",
    ]);
    source::check_both_images(module, "core.check_cells", 27);
}
