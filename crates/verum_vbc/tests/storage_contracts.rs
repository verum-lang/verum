#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn external_object_store_options_and_metadata_preserve_their_constraints() {
    let module = joined_task::module_with_rosters(
        "mod.vr",
        include_str!("fixtures/storage_contracts.vr"),
        &["text_mutation.symbols", "map_mutable_cursor.symbols", "storage_contracts.symbols"],
    );
    joined_task::check_both_images(module.clone(), "core.probe_storage_options", 1);
    joined_task::check_both_images(module, "core.probe_storage_results", 1);
}
