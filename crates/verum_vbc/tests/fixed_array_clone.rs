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

// VBC 2.78 (9aece0412f) and 2.79 (807eb0928a) share this descriptor.
// Keep the historical schema independent of today's type and function tables.
fn historical_main(minor: u16, code: &[u8]) -> verum_common::List<u8> {
    const HEADER: usize = 96;
    let mut bytes = verum_common::List::from_elem(0u8, HEADER);
    for name in ["", "old", "old.main"] {
        bytes.extend_from_slice(&(name.len() as u32).to_le_bytes());
        bytes.extend_from_slice(name.as_bytes());
    }
    let function = bytes.len() as u32;
    bytes.extend_from_slice(&0u32.to_le_bytes()); // function 0
    bytes.extend_from_slice(&11u32.to_le_bytes()); // old.main
    bytes.extend_from_slice(&[0, 1, 8]); // no parent, public, source body
    bytes.extend_from_slice(&0u16.to_le_bytes()); // properties
    bytes.extend_from_slice(&0u32.to_le_bytes()); // bytecode offset
    bytes.extend_from_slice(&(code.len() as u32).to_le_bytes());
    bytes.extend_from_slice(&[0, 0, 1, 0, 0, 0]); // zero locals, one register, no stack
    bytes.extend_from_slice(&[0, 0, 1, 2, 0, 0, 0]); // no type or value parameters, concrete Int
    // Empty contexts, intrinsic, const flag, register hints, return and parameter
    // names, origin, explicit type slots, value uses, semantic parameters and
    // return, source signature, declaration identity, receiver and definition.
    bytes.extend_from_slice(&[0; 15]);
    let bytecode = bytes.len() as u32;
    bytes.push(0); // uncompressed
    bytes.extend_from_slice(code);
    let end = bytes.len() as u32;

    let wire = bytes.as_mut_slice();
    wire[..4].copy_from_slice(b"VBC1");
    wire[4..6].copy_from_slice(&2u16.to_le_bytes());
    wire[6..8].copy_from_slice(&minor.to_le_bytes());
    for (offset, value) in [
        (12, 4),        // old
        (16, function), // empty type table
        (24, function),
        (28, 1),
        (32, bytecode), // empty constant pool
        (40, HEADER as u32),
        (44, function - HEADER as u32),
        (48, bytecode),
        (52, end - bytecode),
        (56, end), // empty specialization table
    ] {
        wire[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    let hash = blake3::hash(&wire[HEADER..]);
    wire[72..80].copy_from_slice(&hash.as_bytes()[..8]);
    wire[80..88].copy_from_slice(&blake3::hash(&[]).as_bytes()[..8]);
    bytes
}

#[test]
fn a_packed_format_query_requires_its_wire_revision() {
    // Historical opcodes for LoadSmallI or TypeLayout into r0 followed by Ret r0.
    // Only the property byte differs between the two Byte layout queries.
    const ORDINARY: &[u8] = &[0x08, 0, 73, 0x59, 0];
    const BITS: &[u8] = &[0x1f, 5, 0, 4, 0, 6, 0x59, 0];
    const PACKED: &[u8] = &[0x1f, 5, 0, 5, 0, 6, 0x59, 0];
    let at_floor = |minor, code: &[u8]| {
        wire_version::assert_retired(&historical_main(minor, code));
        // Validate the same exact instruction stream as an assembled module.
        let mut module = VbcModule::new("old".into());
        let name = module.intern_string("old.main");
        module.bytecode.extend_from_slice(code);
        module.add_function(verum_vbc::FunctionDescriptor {
            name,
            register_count: 1,
            has_source_body: true,
            bytecode_length: code.len() as u32,
            return_type: verum_vbc::TypeRef::Concrete(verum_vbc::TypeId::INT),
            ..Default::default()
        });
        wire_version::probe_floor(&serialize_module(&module).unwrap(), minor)
    };
    assert_eq!(PACKED_ARRAY_FORMAT_VERSION, 79);
    for (minor, code, expected) in [(78, ORDINARY, 73), (78, BITS, 8), (79, PACKED, 1)] {
        let image = at_floor(minor, code).unwrap();
        assert_eq!(image.header.version_minor, minor);
        let entry = image.find_function_by_name("old.main").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(
            vm.execute_function(entry).unwrap().try_as_i64(),
            Some(expected)
        );
    }

    let error = at_floor(78, PACKED).unwrap_err();
    assert!(
        matches!(&error, verum_vbc::VbcError::InvalidInstructionEncoding { offset: 0, reason }
            if reason == "packed array format requires VBC 2.79"),
        "{error}"
    );
}

#[path = "support/wire_version.rs"]
mod wire_version;
