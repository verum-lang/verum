//! Execute compiler-selected reverse owner cleanup in the linked program.
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn native_rethrow_preserves_the_outer_packet_across_destructors() {
    let module = joined_task::module_from_units(
        "base/protocols.vr Drop", "base/protocols.vr",
        include_str!("../../verum_vbc/tests/fixtures/unwound_owners.vr"), &[],
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}
