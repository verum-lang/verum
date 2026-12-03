#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

#[test]
fn foreign_calls_preserve_unpassed_receiver_conventions_and_write_through_actual_aliases() {
    let module = stdlib_client::module(
        "base/result.vr Result",
        include_str!("fixtures/foreign_record_receiver.vr"),
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}
