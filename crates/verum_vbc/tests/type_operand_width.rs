//! A type operand must keep the same identity and permissions on the wire.
use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Reg, TypeRef, VbcError, VbcModule,
    bytecode::{decode_instruction, encode_instruction},
    deserialize::deserialize_module,
    encoding::encode_varint,
    interpreter::{Interpreter, InterpreterError, InterpreterImage},
    serialize::serialize_module,
    types::{CbgrTier, ContextRef, MAX_TYPE_REF_NODES, Mutability, TypeId},
};

fn instruction(ty: TypeRef) -> List<u8> {
    let op = Instruction::LoadT {
        dst: Reg(0),
        type_ref: ty,
    };
    let mut code = vec![];
    encode_instruction(&op, &mut code);
    let mut end = 0;
    assert_eq!(decode_instruction(&code, &mut end).unwrap(), op);
    assert_eq!(end, code.len());
    code.into()
}

fn reject(code: &[u8], reason: &str) {
    let direct = decode_instruction(code, &mut 0).unwrap_err();
    assert!(direct.to_string().contains(reason), "{direct}");
    let mut module = VbcModule::new("type_operand".into());
    for name in ["main", "unused"] {
        let mut function = FunctionDescriptor::new(module.intern_string(name));
        function.id = FunctionId(module.functions.len() as u32);
        function.register_count = 1;
        function.has_source_body = true;
        function.bytecode_offset = module.bytecode.len() as u32;
        if name == "unused" {
            module.bytecode.extend_from_slice(code);
        }
        encode_instruction(&Instruction::RetV, &mut module.bytecode);
        function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
        module.add_function(function);
    }
    module.header.function_table_count = 2;
    let wire = serialize_module(&module).unwrap();
    let strict = InterpreterImage::decode(&wire)
        .err()
        .expect("unused malformed type");
    assert!(strict.to_string().contains(reason), "{strict}");

    let mut vm = Interpreter::try_new(module.into()).unwrap();
    let actual = vm.execute_function(FunctionId(1)).unwrap_err();
    // The entire TypeRef is one operand, following LoadT and its destination.
    assert!(
        matches!(&actual, InterpreterError::InvalidBytecode { pc: 2, message }
        if *message == direct.to_string()),
        "{actual:?}"
    );
}

fn index_of(bytes: &[u8], pattern: &[u8]) -> usize {
    let mut offsets = bytes
        .windows(pattern.len())
        .enumerate()
        .filter_map(|(i, window)| (window == pattern).then_some(i));
    let offset = offsets.next().expect("encoded operand");
    assert!(offsets.next().is_none());
    offset
}

fn oversized_id(ty: TypeRef, reason: &str) {
    let bytes = instruction(ty);
    let mut max = vec![];
    encode_varint(u64::from(u32::MAX), &mut max);
    let pos = index_of(&bytes, &max);
    for low in [0, u64::from(TypeId::INT.0), u64::from(u32::MAX)] {
        let mut code = bytes.as_slice()[..pos].to_vec();
        encode_varint((1u64 << 32) | low, &mut code);
        code.extend_from_slice(&bytes.as_slice()[pos + max.len()..]);
        reject(&code, reason);
    }
}

#[test]
fn concrete_and_nested_applied_ids_cannot_be_truncated() {
    let max = TypeId(u32::MAX);
    let why = "type identity exceeds its wire bound";
    oversized_id(TypeRef::Concrete(max), why);
    oversized_id(
        TypeRef::Slice(Box::new(TypeRef::Instantiated {
            base: max,
            args: vec![TypeRef::Concrete(TypeId::INT)],
        })),
        why,
    );
    // Lengths and signed constants really do use every bit.
    instruction(TypeRef::Array {
        element: Box::new(TypeRef::ConstValue(i64::MIN)),
        length: u64::MAX,
    });
}

#[test]
fn callable_context_keys_keep_their_width_across_binders_and_async_tags() {
    let why = "context key exceeds its wire bound";
    for is_async in [false, true] {
        let contexts = || [ContextRef(7), ContextRef(u32::MAX)].into_iter().collect();
        let result = || Box::new(TypeRef::Concrete(TypeId::UNIT));
        oversized_id(
            TypeRef::Function {
                is_async,
                params: vec![],
                return_type: result(),
                contexts: contexts(),
            },
            why,
        );
        oversized_id(
            TypeRef::Rank2Function {
                is_async,
                type_param_count: 1,
                params: vec![],
                return_type: result(),
                contexts: contexts(),
            },
            why,
        );
    }
}

#[test]
fn impossible_counts_are_refused_before_reservation_or_name_slicing() {
    let code = instruction(TypeRef::Concrete(TypeId::UNIT));
    for prefix in [
        &[0x02, 0][..],
        &[0x05],
        &[0x03],
        &[0x0C, 1],
        &[0x03, 0, 0, 0],
        &[0x0C, 1, 0, 0, 0],
        &[0x09, 0, 0],
    ] {
        let mut bad = code.as_slice()[..2].to_vec();
        bad.extend_from_slice(prefix);
        encode_varint(u64::MAX, &mut bad);
        reject(&bad, "type operand count exceeds available bytes");
    }
}

fn descriptor(ty: TypeRef) -> List<u8> {
    let mut module = VbcModule::new("type_wire".into());
    let mut body = FunctionDescriptor::new(module.intern_string("probe"));
    body.return_type = ty;
    module.add_function(body);
    let bytes = serialize_module(&module).unwrap();
    let read = deserialize_module(&bytes).unwrap();
    assert_eq!(
        read.functions[0].return_type,
        module.functions[0].return_type
    );
    bytes.into()
}

const MARKER: TypeRef = TypeRef::Concrete(TypeId(0x11223344));

#[test]
fn reference_tags_accept_exactly_the_declared_mutabilities_and_tiers() {
    for mutability in [Mutability::Immutable, Mutability::Mutable] {
        for tier in [CbgrTier::Tier0, CbgrTier::Tier1, CbgrTier::Tier2] {
            let ty = TypeRef::Reference {
                inner: Box::new(MARKER),
                mutability,
                tier,
            };
            let mut op = instruction(TypeRef::Slice(Box::new(ty.clone())));
            let pos = op.len() - 2;
            assert_eq!(op.as_slice()[pos..], [mutability as u8, tier as u8]);
            for bad in [2, 255] {
                op[pos] = bad;
                reject(&op, "invalid reference mutability");
            }
            op[pos] = mutability as u8;
            for bad in [3, 255] {
                op[pos + 1] = bad;
                reject(&op, "invalid reference tier");
            }
            // A descriptor packs permissions into the high nibble.
            let mut wire = descriptor(ty);
            let tag = 5 | (mutability as u8) << 4 | (tier as u8) << 6;
            let pos = index_of(&wire, &[tag, 1, 0x44, 0x33, 0x22, 0x11]);
            for bad in [tag | 0x20, tag | 0xc0] {
                wire[pos] = bad;
                assert!(
                    matches!(deserialize_module(&wire), Err(VbcError::InvalidTypeRefTag(t)) if t == bad)
                );
            }
        }
    }
}

// Mutate only the return-type encoding of a valid module. Its two spare
// array entries leave room for a full ten-byte count without resizing.
fn malformed(prefix: &[u8], count: u64) -> VbcError {
    let mut bytes = descriptor(TypeRef::Tuple(vec![
        TypeRef::Array {
            element: Box::new(MARKER),
            length: 9,
        };
        2
    ]));
    let pos = index_of(&bytes, &[6, 2, 7, 1, 0x44, 0x33, 0x22, 0x11]);
    let mut replacement = prefix.to_vec();
    encode_varint(count, &mut replacement);
    bytes.as_mut_slice()[pos..pos + replacement.len()].copy_from_slice(&replacement);
    deserialize_module(&bytes)
        .err()
        .expect("malformed descriptor")
}

#[test]
fn descriptor_tuple_count_obeys_physical_and_remaining_node_bounds() {
    descriptor(TypeRef::Tuple(vec![]));
    descriptor(TypeRef::Tuple(vec![MARKER; MAX_TYPE_REF_NODES - 1]));
    for (prefix, count) in [
        (&[6][..], u64::MAX),
        (&[6][..], MAX_TYPE_REF_NODES as u64),
        (&[6, 1, 6][..], MAX_TYPE_REF_NODES as u64 - 1),
    ] {
        let error = malformed(prefix, count);
        assert!(
            error.to_string().contains("structural resource limit"),
            "{error}"
        );
    }
    assert!(
        malformed(&[6], 4095)
            .to_string()
            .contains("tuple count exceeds available bytes")
    );
}

#[test]
fn descriptor_lengths_cannot_wrap_an_existing_limit() {
    for (prefix, expected) in [
        (&[3, 0, 0, 0, 0][..], "type_ref_instantiation_args"),
        (&[4], "fn_type_ref_params"),
        (&[4, 0, 1, 0, 0, 0, 0], "fn_type_ref_contexts"),
        (&[12, 1, 0], "rank2_type_ref_params"),
        (&[12, 1, 0, 0, 1, 0, 0, 0, 0], "rank2_type_ref_contexts"),
    ] {
        assert!(matches!(malformed(prefix, 1u64 << 32),
            VbcError::TableTooLarge { field, count: u32::MAX, .. } if field == expected));
    }
    assert!(matches!(
        malformed(&[10, 1, 0, 0, 0, 0], u64::MAX),
        VbcError::InvalidTypeRefTag(10)
    ));
}
