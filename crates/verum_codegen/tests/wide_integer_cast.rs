//! A cast to a narrow integer leaves the 128-bit register representation.
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/support/selected_stdlib.rs"]
mod selected_stdlib;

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

fn generic_integer_casts() -> verum_vbc::VbcModule {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy};

    let protocols = selected_stdlib::source_unit(
        "base/protocols.vr", "Integer SignedInteger Numeric Copy Clone Sized", 0,
    );
    let client = FastParser::new().parse_module_str(r#"
        mount core.base.protocols.{Integer as MachineInteger, SignedInteger};
        type Integer is protocol {};
        type Octet is UInt8;
        type Wide is UInt128;
        fn converted<T: MachineInteger>(value: Wide) -> T { value as T }
        fn signed<T>(value: Wide) -> T where T: SignedInteger { value as T }
        fn same_name<T: Integer>(value: Wide) -> T { value as T }
        fn main() -> Int {
            let word = (1_u128 << 101_u128) + 0xfffffffffffffffe_u128;
            if converted<Int8>(word) != -2_i8 { return 1; }
            if converted<Octet>(word) != 254_u8 { return 2; }
            if converted<Int>(word) != -2 { return 3; }
            if converted<UInt64>(word) != 0xfffffffffffffffe_u64 { return 4; }
            if converted<UInt128>(word) != word { return 5; }
            if signed<Int128>(0xfffffffffffffffffffffffffffffffe_u128) != -2_i128 { return 6; }
            if signed<Int8>(128_u128) != -128_i8 { return 7; }
            if converted<UInt128>(word) >> 101_u128 != 1_u128 { return 8; }
            if signed<Int128>(0xfffffffffffffffffffffffffffffffe_u128) >= 0_i128 { return 9; }
            if ((-2_i128) as UInt128) >> 127_u128 != 1_u128 { return 10; }
            73
        }
    "#, FileId::new(2)).unwrap();
    let inputs = [&protocols, &client];
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new(""));
    compiler.initialize();
    compiler.collect_unit_declarations(&inputs).unwrap();
    compiler.resolve_pending_imports();
    compiler.compile_unit_items(&inputs, ItemFailurePolicy::Strict).unwrap();
    compiler.finalize_module().unwrap()
}

#[test]
fn generic_destinations_use_their_declared_integer_witness_in_vbc() {
    let source = generic_integer_casts();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let shadow = module.get_function(module.find_function_by_name("same_name").unwrap()).unwrap();
        let start = shadow.bytecode_offset as usize;
        let body = &module.bytecode[start..start + shadow.bytecode_length as usize];
        assert!(!verum_vbc::bytecode::decode_instructions(body).unwrap().iter()
            .any(|op| matches!(op, verum_vbc::Instruction::TypeLayout { .. })));
        let main = module.find_function_by_name("main").unwrap();
        let result = Interpreter::new(Arc::new(module)).execute_function(main).unwrap();
        assert_eq!(result.try_as_i64(), Some(73));
    }
}

#[test]
fn generic_destinations_preserve_their_integer_values_in_a_linked_image() {
    let wire = deserialize_module_validated(&serialize_module(&generic_integer_casts()).unwrap()).unwrap();
    source_image::run_module(wire, |_| {});
}
