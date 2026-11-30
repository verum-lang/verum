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
    joined_task::check_both_images(module.clone(), "core.probe_filenames", 1);
    joined_task::check_both_images(module.clone(), "core.probe_open_outcomes", 1);
    joined_task::check_both_images(module, "core.probe_open_access_modes", 1);
}

#[test]
fn registered_file_outlives_its_entry_and_keeps_its_address() {
    let module = joined_task::module_with_rosters(
        "mod.vr",
        include_str!("fixtures/sqlite_file_object.vr"),
        &["text_mutation.symbols", "sqlite_file_object.symbols"],
    );
    joined_task::check_both_images(module, "core.probe_registered_files", 1);
}

#[test]
fn both_uri_apis_decode_sqlite_numbers_keywords_and_defaults() {
    let module = joined_task::module_with_rosters(
        "mod.vr",
        include_str!("fixtures/sqlite_uri_parameters.vr"),
        &["text_mutation.symbols", "sqlite_uri_parameters.symbols"],
    );
    joined_task::check_both_images(module.clone(), "core.probe_uri_values", 1);
    joined_task::check_both_images(module, "core.probe_named_uri_values", 1);
}
