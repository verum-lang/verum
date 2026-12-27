//! Execution-only source selection must not become a second admission path.

use verum_ast::{
    ItemKind,
    bounded_bincode::encode_bounded,
    method_dispatch::MethodDispatch,
    source_implementation::AssociatedImplementationSource as Source,
    source_signature::{capture_source_signature, source_type_declaration},
};
use verum_common::{Heap, List, Text};
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcError, VbcModule,
    bytecode::encode_instruction,
    deserialize::{
        deserialize_archive_member_validated, deserialize_module, deserialize_module_validated,
    },
    format::{HEADER_SIZE, MAGIC},
    instruction::{Instruction, Reg},
    interpreter::InterpreterImage,
    module::{FunctionDescriptor, FunctionId},
    serialize::{serialize_archive_member, serialize_interpreter_cache, serialize_module},
    types::{FieldDescriptor, TypeDescriptor, TypeId, TypeKind, TypeRef, VariantDescriptor},
};

const CACHE: [u8; 4] = *b"VEX1";

fn implementation(origin: &str, text: &str) -> Source {
    let ast = Parser::new(text).parse_module().unwrap();
    let ItemKind::Impl(declaration) = &ast.items[0].kind else {
        panic!("expected implementation")
    };
    Source::new(origin.into(), declaration).unwrap()
}

fn packet(source: Source) -> VbcModule {
    let mut module = VbcModule::new("library".into());
    let mut descriptor = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: module.intern_string("Packet"),
        kind: TypeKind::Record,
        alignment: 8,
        ..TypeDescriptor::default()
    };
    descriptor.source_inherent_implementations.push(source);
    module.types.push(descriptor);
    module
}

#[test]
fn cache_admission_is_interpreter_only_even_without_declarations() {
    // With no source record, there is no codec mismatch to hide a missing
    // magic check. Exercise the discriminator independently of the payload.
    let mut module = VbcModule::new("empty".into());
    let full = serialize_module(&module).unwrap();
    let archive = serialize_archive_member(&module).unwrap();
    let cache = serialize_interpreter_cache(&mut module).unwrap();
    assert_eq!(&cache.as_slice()[..4], &CACHE);
    assert_eq!(&full[..4], &MAGIC);
    deserialize_module(&full).unwrap();
    deserialize_module_validated(&full).unwrap();
    deserialize_archive_member_validated(&archive).unwrap();
    InterpreterImage::decode(&full).unwrap();
    for bytes in [&full, &archive] {
        assert!(matches!(
            InterpreterImage::decode_cache(bytes),
            Err(VbcError::InvalidMagic(MAGIC))
        ));
    }
    for result in [
        deserialize_module(&cache),
        deserialize_module_validated(&cache),
        deserialize_archive_member_validated(&cache),
    ] {
        assert!(matches!(result, Err(VbcError::InvalidMagic(CACHE))));
    }
    for image in [
        InterpreterImage::decode(&cache),
        InterpreterImage::decode_cache(&cache),
    ] {
        let image = image.unwrap();
        assert_eq!(image.module().header.magic, MAGIC);
        assert_eq!(serialize_module(image.module()).unwrap(), full);
    }
}

// Include evidence the physical layout cannot recover: the field carries
// Type(1) even though the only runtime slot is an erased pointer.
fn typed_module() -> VbcModule {
    let ast = Parser::new(
        "type Envelope is { item: Type(1) };
         fn answer() -> Int { 7 }
         context First { fn read() -> Int; }
         context Other { fn load() -> Int; }",
    )
    .parse_module()
    .unwrap();
    let mut module = VbcModule::new("typed".into());
    let ItemKind::Type(ty) = &ast.items[0].kind else {
        panic!("expected record")
    };
    let mut record = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: module.intern_string(ty.name.as_str()),
        kind: TypeKind::Record,
        size: 8,
        alignment: 8,
        resource_discipline: ty.resource_discipline(),
        source_declaration: Some(source_type_declaration(ty).unwrap().unwrap()),
        ..Default::default()
    };
    record.fields.push(FieldDescriptor {
        name: module.intern_string("item"),
        type_ref: TypeRef::Concrete(TypeId::PTR),
        ..Default::default()
    });
    module.types.push(record);
    let ItemKind::Function(decl) = &ast.items[1].kind else {
        panic!("expected function")
    };
    let mut f = FunctionDescriptor::new(module.intern_string(decl.name.as_str()));
    f.id = FunctionId(0);
    f.source_signature = Some(capture_source_signature(decl, false).unwrap().into());
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.has_source_body = true;
    f.register_count = 1;
    encode_instruction(
        &Instruction::LoadSmallI {
            dst: Reg(0),
            value: 7,
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32;
    module.add_function(f);
    for item in ast.items.iter().skip(2) {
        let ItemKind::Context(context) = &item.kind else {
            panic!("expected context")
        };
        let method = capture_source_signature(&context.methods[0], true).unwrap();
        let mut descriptor = TypeDescriptor {
            id: TypeId(TypeId::FIRST_USER + module.types.len() as u32),
            name: module.intern_string(context.name.as_str()),
            kind: TypeKind::Protocol,
            ..Default::default()
        };
        descriptor.variants.push(VariantDescriptor {
            name: module.intern_string(method.name.as_str()),
            method_dispatch: Some(MethodDispatch::from_declaration(&method)),
            payload: Some(TypeRef::Function {
                is_async: false,
                params: Default::default(),
                return_type: Heap::new(TypeRef::Concrete(TypeId::INT)),
                contexts: Default::default(),
            }),
            ..Default::default()
        });
        descriptor.structural_context_methods = Some(std::iter::once(method).collect());
        module.types.push(descriptor);
    }
    module
}

fn binary(value: &impl serde::Serialize) -> List<u8> {
    encode_bounded(value, 1 << 20, 128, "test declaration")
        .unwrap()
        .into()
}

fn payload(wire: &[u8], bytes: &[u8]) -> std::ops::Range<usize> {
    let mut hits = wire[HEADER_SIZE..]
        .windows(bytes.len())
        .enumerate()
        .filter_map(|(i, w)| (w == bytes).then_some(HEADER_SIZE + i));
    let start = hits.next().expect("expected a binary source record");
    assert!(hits.next().is_none(), "ambiguous source record");
    start..start + bytes.len()
}

#[test]
fn binary_declarations_reconstruct_the_checked_module_and_executable() {
    let mut module = typed_module();
    let full = serialize_module(&module).unwrap();
    let cache = serialize_interpreter_cache(&mut module).unwrap();
    let image = InterpreterImage::decode_cache(&cache).unwrap();
    let decoded = image.module();
    assert_eq!(decoded.header.magic, MAGIC);
    assert_eq!(
        decoded.types[0].source_declaration,
        module.types[0].source_declaration
    );
    assert_eq!(
        decoded.functions[0].source_signature,
        module.functions[0].source_signature
    );
    for i in [1, 2] {
        assert_eq!(
            decoded.types[i].structural_context_methods,
            module.types[i].structural_context_methods
        );
    }
    assert_eq!(serialize_module(decoded).unwrap(), full);
    let mut vm = image.instantiate(Default::default()).unwrap();
    assert_eq!(
        vm.execute_function(FunctionId(0)).unwrap().try_as_i64(),
        Some(7)
    );

    // Changing just the discriminator keeps the content hash valid. Neither
    // codec may retry the other representation on a malformed input.
    let mut renamed = full;
    renamed[..4].copy_from_slice(&CACHE);
    assert!(InterpreterImage::decode_cache(&renamed).is_err());
    assert!(InterpreterImage::decode(&renamed).is_err());
    let mut renamed = cache.as_slice().to_owned();
    renamed[..4].copy_from_slice(&MAGIC);
    assert!(InterpreterImage::decode(&renamed).is_err());
    assert!(deserialize_module_validated(&renamed).is_err());
}

fn reject_rehashed(bytes: &mut [u8], expected: &str) {
    let hash = blake3::hash(&bytes[HEADER_SIZE..]);
    bytes[72..80].copy_from_slice(&hash.as_bytes()[..8]);
    for result in [
        InterpreterImage::decode(bytes),
        InterpreterImage::decode_cache(bytes),
    ] {
        let error = result
            .err()
            .expect("accepted an inconsistent source record");
        assert!(error.to_string().contains(expected), "{error}");
    }
}

#[test]
fn repaired_checksum_does_not_authorize_other_declarations_or_contexts() {
    let mut module = typed_module();
    let cache = serialize_interpreter_cache(&mut module).unwrap();
    InterpreterImage::decode_cache(&cache).unwrap();
    let cache = cache.as_slice();
    let mut wrong = cache.to_owned();
    let mut declaration = module.types[0].source_declaration.clone().unwrap();
    let range = payload(cache, &binary(&declaration));
    declaration.name.name = "EnvelopX".into();
    wrong[range].copy_from_slice(&binary(&declaration));
    reject_rehashed(&mut wrong, "declaration does not belong to its descriptor");

    // Both methods are independently valid with identical calling shapes.
    // The operation names have to agree with their own runtime slots.
    let mut wrong = cache.to_owned();
    let operation =
        |i: usize| binary(&module.types[i].structural_context_methods.as_ref().unwrap()[0]);
    let first = payload(cache, &operation(1));
    let other = payload(cache, &operation(2));
    wrong[first.clone()].copy_from_slice(&cache[other.clone()]);
    wrong[other].copy_from_slice(&cache[first]);
    reject_rehashed(
        &mut wrong,
        "structural context operation differs from its declaration",
    );

    let signature = module.functions[0].source_signature.as_deref().unwrap();
    let record = payload(cache, &binary(signature));
    let length = record.start - 4..record.start;
    let size = u32::try_from(record.len()).unwrap();
    assert_eq!(cache[length.clone()], size.to_le_bytes());
    for (len, reason) in [
        (size + 1, "trailing bytes"),
        (u32::MAX, "source signature exceeds byte budget"),
    ] {
        let mut wrong = cache.to_owned();
        wrong[length.clone()].copy_from_slice(&len.to_le_bytes());
        reject_rehashed(&mut wrong, reason);
    }
}

#[test]
fn only_the_execution_image_omits_unused_inherent_sources() {
    let mut module = packet(implementation(
        "extensions",
        "implement Packet { fn ready(&self) -> Bool { true } }",
    ));
    let full = serialize_module(&module).unwrap();
    let cache = serialize_interpreter_cache(&mut module).unwrap();
    assert!(cache.len() < full.len());
    assert_eq!(full, serialize_module(&module).unwrap());
    let archive =
        deserialize_archive_member_validated(&serialize_archive_member(&module).unwrap()).unwrap();
    assert_eq!(archive.types[0].source_inherent_implementations.len(), 1);
    let image = InterpreterImage::decode_cache(&cache).unwrap();
    assert!(
        image.module().types[0]
            .source_inherent_implementations
            .is_empty()
    );
    module.types[0].source_inherent_implementations.clear();
    assert_eq!(
        serialize_module(image.module()).unwrap(),
        serialize_module(&module).unwrap()
    );
    assert!(InterpreterImage::decode(&cache.as_slice()[..cache.len() - 1]).is_err());
    let mut damaged = cache;
    damaged[verum_vbc::format::HEADER_SIZE] ^= 1;
    assert!(InterpreterImage::decode(&damaged).is_err());
}

#[test]
fn anonymous_binding_retains_its_only_owner() {
    let mut module = packet(implementation("", "implement Packet {}"));
    let mut names = verum_common::OrderedMap::new();
    names.insert("Thing".into(), Some("library.Packet".into()));
    module.declaration_type_bindings.insert(Text::new(), names);
    let cache = serialize_interpreter_cache(&mut module).unwrap();
    let image = InterpreterImage::decode_cache(&cache).unwrap();
    let decoded = image.module();
    assert_eq!(decoded.types[0].source_inherent_implementations.len(), 1);
    assert_eq!(
        decoded.declaration_type_bindings,
        module.declaration_type_bindings
    );
    module.types[0].source_inherent_implementations.clear();
    assert!(serialize_interpreter_cache(&mut module).is_err());
}

#[test]
fn wrong_role_or_excessive_count_cannot_disappear_in_projection() {
    let mut module = packet(implementation(
        "extensions",
        "implement Visitor for Packet {}",
    ));
    let error = serialize_interpreter_cache(&mut module).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("inherent carrier contains a protocol"),
        "{error}"
    );
    let row = implementation("extensions", "implement Packet {}");
    module.types[0].source_inherent_implementations = std::iter::repeat_n(row, 4097).collect();
    let error = serialize_interpreter_cache(&mut module).unwrap_err();
    assert!(error.to_string().contains("too many inherent"), "{error}");
}

#[test]
fn omitted_methods_need_the_same_pure_write_evidence_as_live_methods() {
    // Deliberately capture syntax without the checker's body evidence.
    let mut module = packet(implementation(
        "extensions",
        "implement Packet { pure fn ready(&self) -> Bool { true } }",
    ));
    let full = serialize_module(&module).unwrap();
    for error in [
        deserialize_module_validated(&full).unwrap_err(),
        serialize_interpreter_cache(&mut module).unwrap_err(),
    ] {
        assert!(
            error
                .to_string()
                .contains("lacks checked pure write evidence"),
            "{error}"
        );
    }
}

#[test]
fn a_wrong_producer_version_cannot_be_relabelled_as_current() {
    let mut module = packet(implementation("extensions", "implement Packet {}"));
    module.header.version_minor -= 1;
    assert!(serialize_interpreter_cache(&mut module).is_err());
}
