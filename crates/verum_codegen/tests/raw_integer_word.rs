#![cfg(target_os = "macos")]

#[path = "../../verum_vbc/tests/fixtures/raw_integer_word.rs"]
mod raw_integer_word;
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn native_word_operations_preserve_the_physical_bytes() {
    let bytes = verum_vbc::serialize::serialize_module(&raw_integer_word::module()).unwrap();
    let image = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(image, |_| {});
}
