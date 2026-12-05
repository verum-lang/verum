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

#[test]
fn native_heap_refuses_a_different_callable_signature() {
    let program = fixture::mismatch_module();
    let bytes = verum_vbc::serialize::serialize_module(&program).unwrap();
    let restored = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let child = source_image::execute_module(restored, |_| {});
    assert!(!child.status.success());
    let message = verum_common::Text::from_utf8_lossy(&child.stderr);
    assert!(message.contains("matching initialized element"), "{message}");
}
