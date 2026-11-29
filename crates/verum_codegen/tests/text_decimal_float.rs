#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

#[test]
fn fixed_array_and_borrowed_byte_slice_read_their_own_producers() {
    source_image::run(include_str!("fixtures/independent_array_slice.vr"));
}

#[test]
fn linked_decimal_parser_preserves_rounding_at_normal_and_subnormal_boundaries() {
    let module = joined_task::module_from_units(
        &joined_task::probe_source("text_decimal_float.symbols"),
        "text/text.vr",
        r#"module core.text.text;
           mount core.intrinsics.conversion.f64_to_bits;
           fn bits(input: &Text) -> UInt64 {
               match input.parse_float() { Result.Ok(value) => f64_to_bits(value), _ => 0_u64 }
           }
           fn main() -> Int {
               if bits(&"0.75") != 0x3fe8_0000_0000_0000_u64 { return 1; }
               if bits(&"5e-324") != 1_u64 { return 2; }
               if bits(&"1.00000000000000033306690738754696212708950042724609375") != 0x3ff0_0000_0000_0002_u64 { return 3; }
               if bits(&"1.7976931348623159e308") != 0x7ff0_0000_0000_0000_u64 { return 4; }
               if bits(&"-1e-500") != 0x8000_0000_0000_0000_u64 { return 5; }
               73
           }"#,
        &[],
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}
