#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn terminal_edits_preserve_unicode_boundaries_and_reversible_history() {
    let probe = source::probe_source("terminal_text_edits.vr");
    let module = source::module_with_rosters("mod.vr", &probe, &[
        "text_mutation.symbols", "terminal_text_edits.symbols",
    ]);
    source::check_both_images(module, "core.check_edits", 73);
}
