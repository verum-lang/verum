//! Native constants and bitcasts preserve all binary64 patterns carried by VBC.
#![cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/fixtures/binary64_nan.rs"]
mod fixture;
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn linked_constant_pools_immediates_and_bitcasts_preserve_nan_payloads() {
    let bits = [
        0x7ff8_0000_0000_0042,
        0xfff8_0000_0000_0042,
        0x7ffd_8000_0000_0042,
        0xfffd_8000_0000_0042,
        0x7ff0_0000_0000_0001,
        0xfff4_0000_0000_0001,
        0x7fff_ffff_ffff_ffff,
        0xffff_0000_0000_0001,
    ];
    let bytes = verum_vbc::serialize::serialize_module(&fixture::module(&bits)).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}
