//! Exercise the standard Clone witnesses with the caller's actual array carriers.
#![cfg(feature = "codegen")]

#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;

use std::sync::Arc;
use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_vbc::{
    Instruction, VbcModule,
    bytecode::decode_instructions,
    codegen::{ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    format::PACKED_ARRAY_FORMAT_VERSION,
    instruction::LayoutProperty,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn source() -> VbcModule {
    let protocols = selected_stdlib::source_unit(
        "base/protocols.vr",
        "Clone Clone#clone Clone@[T;N].clone",
        0,
    );
    let primitives = selected_stdlib::source_unit(
        "base/primitives.vr",
        "Clone@Byte.clone Clone@UInt16.clone Clone@Float32.clone",
        1,
    );
    let caller = format!(
        "module fixed_array_clone;\n{}",
        include_str!("../../../vcs/specs/L2-standard/base/clone_array.vr")
    );
    let caller = FastParser::new()
        .parse_module_str(&caller, FileId::new(3))
        .unwrap();
    let mut codegen = VbcCodegen::new();
    codegen.initialize();
    let units = [&protocols, &primitives, &caller];
    codegen.collect_unit_declarations(&units).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    let mut module = codegen.finalize_module().unwrap();
    module.resolve_protocol_dispatch();
    module
}

#[test]
fn clone_calls_the_element_witness_and_preserves_packed_storage() {
    let source = source();
    let method = source
        .find_function_by_name("core.base.protocols.Array.clone")
        .unwrap();
    let function = source.get_function(method).unwrap();
    let start = function.bytecode_offset as usize;
    let operations =
        decode_instructions(&source.bytecode[start..start + function.bytecode_length as usize])
            .unwrap();
    assert!(operations.iter().any(|op| matches!(
        op,
        Instruction::TypeLayout {
            property: LayoutProperty::PackedArrayFormat,
            ..
        }
    )));
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for image in [source, wire] {
        let entry = image
            .find_function_by_name("fixed_array_clone.probe_clone_array")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(1));
    }
}

#[test]
fn a_packed_format_query_requires_its_wire_revision() {
    let mut bytes = serialize_module(&source()).unwrap();
    bytes[6..8].copy_from_slice(&(PACKED_ARRAY_FORMAT_VERSION - 1).to_le_bytes());
    let error = deserialize_module_validated(&bytes).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("packed array format requires VBC 2.79"),
        "{error}"
    );

    let ordinary = verum_fast_parser::Parser::new("module old; fn main()->Int { 73 }")
        .parse_module()
        .unwrap();
    let mut bytes =
        serialize_module(&VbcCodegen::new().compile_module(&ordinary).unwrap()).unwrap();
    bytes[6..8].copy_from_slice(&(PACKED_ARRAY_FORMAT_VERSION - 1).to_le_bytes());
    let image = deserialize_module_validated(&bytes).unwrap();
    let entry = image.find_function_by_name("old.main").unwrap();
    assert_eq!(
        Interpreter::try_new_validated(Arc::new(image))
            .unwrap()
            .execute_function(entry)
            .unwrap()
            .try_as_i64(),
        Some(73)
    );
}
