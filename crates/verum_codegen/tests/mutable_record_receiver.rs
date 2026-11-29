#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

fn execute_record_client(entry: &str) {
    let source = format!(
        "{}\nfn main() -> Int {{ {entry}() }}",
        include_str!("fixtures/mutable_record_receiver.vr")
    );
    let module =
        joined_task::module_from_units("base/protocols.vr Drop", "base/protocols.vr", &source, &[]);
    joined_task::check_both_images(module.clone(), "core.base.protocols.main", 73);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn a_borrowed_record_updates_fields_and_can_replace_its_original_cell() {
    execute_record_client("update_and_replace");
}

#[test]
fn a_conditional_replacement_observes_the_live_contents_of_the_same_cell() {
    execute_record_client("conditional_replacement");
}
