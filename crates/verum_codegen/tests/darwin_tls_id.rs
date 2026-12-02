#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

#[test]
fn cached_tid_belongs_to_the_current_live_mapping() {
    let module = stdlib_client::module(
        include_str!("../../verum_vbc/tests/fixtures/darwin_tls_id.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/darwin_tls_id.vr"),
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}
