//! Repeated source bytes share decoding, never the surrounding descriptor.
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
    serialize::serialize_module,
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
        f.source_signature = Some(signature.clone());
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
        assert_eq!(f.source_signature.as_ref(), Some(expected));
    }
    assert_eq!(serialize_module(&decoded).unwrap(), bytes);
    decoded.functions[0]
        .source_signature
        .as_mut()
        .unwrap()
        .params
        .clear();
    assert_eq!(decoded.functions[2].source_signature.as_ref(), Some(&first));
}

// Produce an otherwise valid second row with the same payload size. Replace
// only its source bytes. The specific refusal must precede the stale hash.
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
    for result in [
        deserialize_module_validated(&bytes),
        deserialize_archive_member_validated(&bytes),
    ] {
        let error = result.unwrap_err();
        assert!(
            matches!(&error, VbcError::Deserialization(message) if message == expected),
            "{error}"
        );
    }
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
