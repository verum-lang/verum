//! A cast to a narrow integer leaves the 128-bit register representation.
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::VbcCodegen, deserialize::deserialize_module_validated,
    interpreter::Interpreter, serialize::serialize_module,
};

#[test]
fn wide_inputs_preserve_the_destination_bits_and_signedness() {
    let source = r#"
        type Wide is UInt128;
        fn narrow(value: Wide) -> Int { value as Int }
        fn main() -> Int {
            let word: UInt128 = (1_u128 << 100_u128) + 0xfffffffffffffffe_u128;
            if narrow(word) != -2 { return 1; }
            if (word as UInt64) != 0xfffffffffffffffe_u64 { return 2; }
            if (word as Int8) != -2_i8 { return 3; }
            if (word as UInt8) != 254_u8 { return 4; }
            if (0xffffffffffffffff_u128 as Int) != -1 { return 5; }
            if ((-128_i128) as Int16) != -128_i16 { return 6; }
            73
        }
    "#;
    let ast = Parser::new(source).parse_module().expect("integer cast source");
    let original = VbcCodegen::new().compile_module(&ast).expect("lower casts");
    let wire = deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap();
    for module in [original, wire.clone()] {
        let main = module.find_function_by_name("main").unwrap();
        let result = Interpreter::new(Arc::new(module)).execute_function(main).unwrap();
        assert_eq!(result.try_as_i64(), Some(73));
    }
    source_image::run_module(wire, |_| {});
}
