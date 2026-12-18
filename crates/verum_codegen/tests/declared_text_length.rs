//! Observe exactly one Text object for either a handle or a borrowed field slot.
#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn a_borrowed_text_extent_uses_the_selected_field_value() {
    let source = include_str!("../../verum_vbc/tests/fixtures/text_length.vr");
    source_image::run(source);
}
