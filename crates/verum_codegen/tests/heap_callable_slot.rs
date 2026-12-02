#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "../../verum_vbc/tests/fixtures/heap_callable_slot.rs"]
mod fixture;

#[test]
fn native_heap_release_preserves_captures_and_independent_owners() {
    let image = fixture::module();
    let restored = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&image).unwrap(),
    ).unwrap();
    source_image::run_module(restored, |_| {});
}
