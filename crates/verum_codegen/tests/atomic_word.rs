#![cfg(target_os = "macos")]
#[path = "../../verum_vbc/tests/fixtures/atomic_word.rs"]
mod atomic_word;
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn native_atomic_words_preserve_all_bits_through_the_source_api() {
    let bytes = verum_vbc::serialize::serialize_module(&atomic_word::module()).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn native_atomic_operations_use_the_projected_field_address() {
    let bytes = verum_vbc::serialize::serialize_module(&atomic_word::fields()).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn signed_observations_use_the_static_cell_and_keep_the_signed_value() {
    let source = atomic_word::signed_observations();
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn an_atomic_load_refuses_the_wrong_width_or_float_storage() {
    for (ty, initial) in [("UInt16", "73"), ("Float32", "1.0")] {
        let wire = source_image::module(&format!(
            r#"static CELL: {ty} = {initial};
               fn main() -> Int {{ @intrinsic("atomic_load_u32", &CELL, 0_u8) as Int }}"#
        ));
        let child = source_image::execute_module(wire, |_| {});
        assert_eq!(child.status.code(), Some(134), "{ty}");
        assert!(verum_common::Text::from_utf8_lossy(&child.stderr).contains(
            "integer width or type does not match the projected element"
        ));
    }
}
