//! Repeated source bytes share decoding, never the surrounding descriptor.
use std::sync::Arc;
use verum_ast::{
    FunctionDecl, ItemKind,
    source_signature::{capture_source_signature, set_checked_static_borrowed_parameter_results},
};
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcError,
    bytecode::encode_instruction,
    deserialize::{deserialize_archive_member_validated, deserialize_module_validated},
    instruction::{Instruction, Reg},
    interpreter::InterpreterImage,
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    serialize::{serialize_archive_member, serialize_module},
    types::{StringId, TypeId, TypeRef},
};

fn signature(source: &str) -> FunctionDecl {
    let mut ast = Parser::new(source).parse_module().unwrap();
    let ItemKind::Function(function) = ast.items.remove(0).kind else {
        panic!("expected a function");
    };
    capture_source_signature(&function, false).unwrap()
}

fn fixture(rows: &[(&FunctionDecl, bool)]) -> VbcModule {
    let mut module = VbcModule::new("signatures".into());
    for (index, &(signature, method)) in rows.iter().enumerate() {
        let mut f = FunctionDescriptor::new(module.intern_string(&format!("instance_{index}")));
        f.id = FunctionId(index as u32);
        f.parent_type = method.then_some(TypeId::INT);
        for _ in &signature.params {
            f.params.push(ParamDescriptor {
                name: StringId::EMPTY,
                type_ref: TypeRef::Concrete(TypeId::INT),
                is_mut: false,
                default: None,
                type_name: StringId::EMPTY,
            });
        }
        f.source_signature = Some(signature.clone().into());
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.has_source_body = true;
        f.register_count = 2;
        f.bytecode_offset = module.bytecode.len() as u32;
        encode_instruction(
            &Instruction::LoadSmallI {
                dst: Reg(1),
                value: 7,
            },
            &mut module.bytecode,
        );
        encode_instruction(&Instruction::Ret { value: Reg(1) }, &mut module.bytecode);
        f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
        module.add_function(f);
    }
    module
}

#[test]
fn interleaved_signatures_preserve_exact_source_and_mutate_independently() {
    let first = signature("fn retain(value: Int) -> Int { value }");
    let mut second = first.clone();
    second.span.start += 1;
    let rows = [
        (&first, false),
        (&second, false),
        (&first, false),
        (&second, false),
    ];
    let bytes = serialize_module(&fixture(&rows)).unwrap();
    let mut decoded = deserialize_module_validated(&bytes).unwrap();
    for (f, (expected, _)) in decoded.functions.iter().zip(rows) {
        assert_eq!(f.source_signature.as_deref(), Some(expected));
    }
    let source = |i: usize| decoded.functions[i].source_signature.as_ref().unwrap();
    assert!(Arc::ptr_eq(source(0), source(2)));
    assert!(Arc::ptr_eq(source(1), source(3)));
    assert!(!Arc::ptr_eq(source(0), source(1)));
    assert_eq!(serialize_module(&decoded).unwrap(), bytes);
    Arc::make_mut(decoded.functions[0].source_signature.as_mut().unwrap())
        .params
        .clear();
    assert_eq!(
        decoded.functions[2].source_signature.as_deref(),
        Some(&first)
    );
}

#[test]
fn independent_rows_pay_for_one_payload_per_table() {
    let decl = signature("fn retain(value: Int) -> Int { value }");
    let payload = serde_json::to_vec(&decl).unwrap();
    let rows = [(&decl, false); 256];
    let module = fixture(&rows);
    let mut bare = module.clone();
    for f in &mut bare.functions {
        f.source_signature = None;
    }
    let program = serialize_module(&module).unwrap();
    let archive = serialize_archive_member(&module).unwrap();
    // Every bare row already occupies one byte for the absence tag.
    let delta = 4 + payload.len() + (rows.len() - 1) * (4 + blake3::OUT_LEN);
    assert_eq!(
        program.len(),
        serialize_module(&bare).unwrap().len() + delta
    );
    assert_eq!(
        archive.len(),
        serialize_archive_member(&bare).unwrap().len() + delta
    );
    for decoded in [
        deserialize_module_validated(&program).unwrap(),
        deserialize_archive_member_validated(&archive).unwrap(),
    ] {
        let shared = decoded.functions[0].source_signature.as_ref().unwrap();
        assert_eq!(shared.as_ref(), &decl);
        assert_eq!(decoded.functions.len(), rows.len());
        for f in &decoded.functions {
            assert!(Arc::ptr_eq(shared, f.source_signature.as_ref().unwrap()));
        }
        assert_eq!(serialize_archive_member(&decoded).unwrap(), archive);
    }
}

// Repair the outer checksum after every mutation. The table itself must
// reject the change, including in a module with a valid content hash.
fn reject(mut wire: Vec<u8>, expected: &str) {
    let hash = blake3::hash(&wire[verum_vbc::format::HEADER_SIZE..]);
    wire[72..80].copy_from_slice(&hash.as_bytes()[..8]);
    for result in [
        deserialize_module_validated(&wire).map(|_| ()),
        deserialize_archive_member_validated(&wire).map(|_| ()),
        InterpreterImage::decode(&wire).map(|_| ()),
    ] {
        let error = result.unwrap_err();
        assert!(
            matches!(&error, VbcError::Deserialization(message) if message == expected),
            "{error}"
        );
    }
}

#[test]
fn back_references_require_a_defined_index_exact_identity_and_matching_role() {
    let decl = signature("fn retain(value: Int) -> Int { value }");
    let mut other = decl.clone();
    other.span.start += 1;
    let bytes = serialize_module(&fixture(&[
        (&decl, false),
        (&other, false),
        (&decl, true),
        (&decl, false),
    ]))
    .unwrap();
    let decoded = deserialize_module_validated(&bytes).unwrap();
    let source = |i: usize| decoded.functions[i].source_signature.as_ref().unwrap();
    assert!(!Arc::ptr_eq(source(0), source(2)));
    assert!(Arc::ptr_eq(source(0), source(3)));
    let hash = blake3::hash(&serde_json::to_vec(&decl).unwrap());
    let pos = bytes
        .windows(blake3::OUT_LEN)
        .position(|w| w == hash.as_bytes())
        .unwrap();
    assert_eq!(&bytes[pos - 5..pos], &[4, 0, 0, 0, 0]);
    for (index, error) in [
        (1_u32, "source signature reference identity mismatch"),
        (2, "source signature reference role mismatch"),
        (3, "undefined source signature index"),
        (u32::MAX, "undefined source signature index"),
    ] {
        let mut altered = bytes.clone();
        altered[pos - 4..pos].copy_from_slice(&index.to_le_bytes());
        reject(altered, error);
    }
    let mut altered = bytes;
    altered[pos + blake3::OUT_LEN - 1] ^= 1;
    reject(altered, "source signature reference identity mismatch");
}

#[test]
fn a_definition_has_a_unique_index_role_and_bounded_length() {
    let first = signature("fn retain(value: Int) -> Int { value }");
    let mut other = first.clone();
    other.span.start += 1;
    let bytes = serialize_module(&fixture(&[(&first, false), (&other, false)])).unwrap();
    let payload = serde_json::to_vec(&first).unwrap();
    let pos = bytes
        .windows(payload.len())
        .position(|w| w == payload)
        .unwrap();
    assert_eq!(bytes[pos - 5], 2);
    for (tag, error) in [
        (1, "invalid source signature table tag"),
        (3, "source signature definition role mismatch"),
        (4, "undefined source signature index"),
    ] {
        let mut altered = bytes.clone();
        altered[pos - 5] = tag;
        reject(altered, error);
    }
    let mut altered = bytes;
    altered[pos - 4..pos].copy_from_slice(&1_048_577_u32.to_le_bytes());
    reject(altered, "source signature exceeds byte budget");
    reject_second(
        &first,
        false,
        other,
        "duplicate source signature definition",
    );
}

// Produce an otherwise valid second row with the same payload size. Replace
// only its source bytes and repair the hash.
fn reject_second(first: &FunctionDecl, method: bool, mut second: FunctionDecl, expected: &str) {
    let payload = serde_json::to_vec(first).unwrap();
    let padding = payload.len() - serde_json::to_vec(&second).unwrap().len();
    second.name.name.push_str(&"x".repeat(padding));
    let placeholder = serde_json::to_vec(&second).unwrap();
    assert_eq!(payload.len(), placeholder.len());
    let mut bytes = serialize_module(&fixture(&[(first, method), (&second, false)])).unwrap();
    InterpreterImage::decode(&bytes).unwrap();
    let start = bytes
        .windows(placeholder.len())
        .rposition(|w| w == placeholder)
        .unwrap();
    bytes[start..start + payload.len()].copy_from_slice(&payload);
    reject(bytes, expected);
}

#[test]
fn a_repeated_payload_cannot_supply_a_different_arity() {
    let first = signature("fn retain(value: Int) -> Int { value }");
    reject_second(
        &first,
        false,
        signature("fn retain() -> Int { 7 }"),
        "source signature parameter arity mismatch",
    );
}

#[test]
fn a_static_method_cannot_authorize_a_free_function_with_the_same_bytes() {
    let free = signature("fn bind<A: ToSocketAddrs>(addr: A) -> Int;");
    let mut method = free.clone();
    set_checked_static_borrowed_parameter_results(&mut method, &[]);
    reject_second(
        &method,
        true,
        free,
        "static borrowed parameter-result requirements need a declaring implementation",
    );
}

#[test]
fn even_an_unused_copy_requires_a_valid_body() {
    let decl = signature("fn retain() -> Int { 7 }");
    let mut module = fixture(&[(&decl, false), (&decl, false)]);
    let second = &module.functions[1];
    let start = second.bytecode_offset as usize;
    let mut bad = vec![];
    encode_instruction(
        &Instruction::LoadSmallI {
            dst: Reg(2),
            value: 7,
        },
        &mut bad,
    );
    module.bytecode[start..start + bad.len()].copy_from_slice(&bad);
    let bytes = serialize_module(&module).unwrap();
    assert!(matches!(
        InterpreterImage::decode(&bytes),
        Err(VbcError::RegisterOutOfBounds { reg: 2, max: 2, .. })
    ));
}
