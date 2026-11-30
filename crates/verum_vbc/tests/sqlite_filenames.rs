#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn classify_utf8_open_targets_and_return_owned_sidecar_names() {
    let sources = concat!(
        include_str!("fixtures/text_mutation.symbols"),
        "\n",
        include_str!("fixtures/sqlite_filenames.symbols"),
    );
    let module = joined_task::module_from_units(
        sources, "mod.vr", include_str!("fixtures/sqlite_filenames.vr"), &[],
    );
    joined_task::check_both_images(module, "core.probe_filenames", 1);
}
