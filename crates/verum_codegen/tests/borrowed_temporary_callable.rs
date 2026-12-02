#![cfg(target_os = "macos")]

#[path = "../../verum_vbc/tests/fixtures/borrowed_temporary_callable.rs"]
mod fixture;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn platform_calls_retire_the_borrowed_temporary_at_scope_exit() {
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&fixture::module()).unwrap(),
    ).unwrap();
    source_image::run_module(wire, |_| {});
}
