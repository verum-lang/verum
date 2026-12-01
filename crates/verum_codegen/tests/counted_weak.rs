#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn counted_observers_survive_transfers_and_strong_retirement_in_a_native_program() {
    let source = format!(
        "{}\nfn main() -> Int {{ counted_observer_checks() }}",
        joined_task::probe_source("counted_weak.vr"),
    );
    let module = joined_task::module_from_units(
        &joined_task::probe_source("counted_weak.symbols"),
        "base/memory.vr",
        &source,
        &[],
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn a_same_named_user_record_keeps_its_boxed_field_offset() {
    source_image::run(include_str!("fixtures/counted_weak_boxed.vr"));
}
