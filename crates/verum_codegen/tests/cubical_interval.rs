#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

#[test]
fn published_interval_algebra_executes_in_a_native_program() {
    let source = stdlib_client::module(
        include_str!("../../verum_vbc/tests/fixtures/cubical_interval.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/cubical_interval.vr"),
    );
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [source, wire] {
        source_image::run_module(module, |_| {});
    }
}
