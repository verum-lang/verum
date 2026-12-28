use super::*;
use crate::{
    module::VbcModule,
    serialize::serialize_module,
    types::{TypeDescriptor, TypeId, TypeKind},
};

fn fixture() -> List<u8> {
    let mut module = VbcModule::new("orders".into());
    for (i, name) in ["Order", "Line"].iter().enumerate() {
        let name = module.intern_string(name);
        module.types.push(TypeDescriptor {
            id: TypeId(TypeId::FIRST_USER + i as u32),
            name,
            kind: TypeKind::Record,
            alignment: 8,
            ..TypeDescriptor::default()
        });
        module.functions.push(FunctionDescriptor::new(name));
    }
    serialize_module(&module).unwrap().into()
}

#[test]
fn independent_cursors_decode_identical_rows_and_preserve_first_failure() {
    let bytes = fixture();
    let header = Deserializer::new(&bytes).parse_header().unwrap();
    let read = |length: usize, parallel: bool| {
        let mut reader = Deserializer::new(&bytes.as_slice()[..length]);
        reader.header = Some(header.clone());
        reader.offset = header.string_table_offset as usize;
        let strings = reader.parse_string_table(header.string_table_size).unwrap();
        if parallel {
            reader
                .overlap_tables(&header, "orders", &strings)
                .expect("start reader")
        } else {
            reader.read_tables(&header, "orders", &strings, Input::Module)
        }
    };
    let expected = read(bytes.len(), false).unwrap();
    let actual = read(bytes.len(), true).unwrap();
    assert_eq!((actual.0.len(), actual.1.len()), (2, 2));
    assert_eq!(
        serde_json::to_vec(&actual).unwrap(),
        serde_json::to_vec(&expected).unwrap()
    );
    for length in [
        header.type_table_offset + 1,
        header.function_table_offset - 1,
        header.function_table_offset + 1,
        header.constant_pool_offset - 1,
    ] {
        let serial = read(length as usize, false).unwrap_err();
        assert_eq!(
            read(length as usize, true).unwrap_err().to_string(),
            serial.to_string(),
            "cut at {length}"
        );
    }
}

#[test]
fn speculative_growth_is_bounded_at_both_ends() {
    for count in 0..=65_536 {
        let mut capacity = speculative_seed(count);
        assert!(capacity <= count.min(512));
        assert!(capacity != 0 || count == 0);
        let mut requested = capacity;
        while capacity < count {
            capacity += capacity.min(count - capacity);
            requested += capacity;
        }
        assert_eq!(capacity, count);
        // Includes every resize, even when the allocator can extend in place.
        assert!(requested <= count * 2);
    }
    assert!(speculative_seed(u32::MAX as usize) <= 512);
}

#[test]
fn speculative_growth_preserves_rows_and_rejects_cuts_across_refills() {
    let bytes = fixture();
    let mut header = Deserializer::new(&bytes).parse_header().unwrap();
    let pair = &bytes.as_slice()
        [header.function_table_offset as usize..header.constant_pool_offset as usize];
    let rows = pair.repeat(513);
    header.function_table_offset = 0;
    header.function_table_count = 1026;
    let read = |len: usize, flag: Maybe<&AtomicBool>| {
        let mut reader = Deserializer::new(&rows[..len]);
        reader.header = Some(header.clone());
        reader.function_rows(&header, flag)
    };
    let active = AtomicBool::new(false);
    let parallel = read(rows.len(), Some(&active)).unwrap();
    let serial = read(rows.len(), None).unwrap();
    assert_eq!(parallel.len(), 1026);
    assert_eq!(parallel.capacity(), serial.capacity());
    assert_eq!(
        serde_json::to_vec(&parallel).unwrap(),
        serde_json::to_vec(&serial).unwrap()
    );
    for pairs in [128, 129, 257, 258, 513] {
        let cut = pairs * pair.len() - 1;
        assert_eq!(
            read(cut, Some(&active)).unwrap_err().to_string(),
            read(cut, None).unwrap_err().to_string()
        );
    }
}

#[test]
fn concurrent_invocations_share_only_the_worker_permit() {
    let bytes = fixture();
    let header = Deserializer::new(&bytes).parse_header().unwrap();
    let mut reader = Deserializer::new(&bytes);
    reader.header = Some(header.clone());
    let stopped = AtomicBool::new(true);
    let skipped = reader.function_rows(&header, Some(&stopped)).unwrap();
    assert!(skipped.is_empty());
    assert_eq!(reader.offset, header.function_table_offset as usize);

    // Repeat complete two-row groups and pad each section to exercise the
    // scheduler independently from cross-table name and ID validation.
    let mut large = header.clone();
    let types =
        &bytes.as_slice()[header.type_table_offset as usize..header.function_table_offset as usize];
    let functions = &bytes.as_slice()
        [header.function_table_offset as usize..header.constant_pool_offset as usize];
    let mut data = types.repeat(64);
    data.resize(512 * 1024, 0);
    data.extend_from_slice(&functions.repeat(256));
    data.resize(1024 * 1024, 0);
    large.type_table_offset = 0;
    large.type_table_count = 128;
    large.function_table_offset = 512 * 1024;
    large.function_table_count = 512;
    large.constant_pool_offset = data.len() as u32;
    assert!(can_overlap(&large, data.len()));
    reader.offset = header.string_table_offset as usize;
    let strings = reader.parse_string_table(header.string_table_size).unwrap();
    let start = std::sync::Barrier::new(3);
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| {
                let mut reader = Deserializer::new(&data);
                reader.header = Some(large.clone());
                start.wait();
                let (t, f) = reader
                    .read_tables(&large, "orders", &strings, Input::Interpreter)
                    .unwrap();
                assert_eq!((t.len(), f.len()), (128, 512));
                assert_eq!(t[127].name, f[511].name);
            });
        }
    });
}

#[test]
fn small_impossible_or_extreme_tables_do_not_schedule_speculative_work() {
    let bytes = fixture();
    let mut header = Deserializer::new(&bytes).parse_header().unwrap();
    assert!(!can_overlap(&header, bytes.len()));
    header.type_table_count = 128;
    header.function_table_count = 512;
    header.function_table_offset = header.type_table_offset + 512 * 1024;
    header.constant_pool_offset = header.function_table_offset + 512 * 1024;
    let size = header.constant_pool_offset as usize;
    assert!(can_overlap(&header, size));
    assert!(!can_overlap(&header, size - 1));
    header.function_table_count = u32::MAX;
    assert!(!can_overlap(&header, size));
    header.function_table_count = 512;
    header.function_table_offset = header.type_table_offset - 1;
    assert!(!can_overlap(&header, size));
}

mod nested_rows {
    use super::*;
    use crate::{
        const_sequence::ConstSequence,
        types::{
            DynamicProtocolType, MAX_TYPE_REF_DEPTH, ProtocolApplication, ProtocolId, TypeRef,
        },
    };
    use verum_common::const_value::MAX_SEQUENCE_DEPTH;

    // Exercise the real scoped reader even on one CPU. These assertions concern
    // declaration decoding, before whole-module references and hashes are checked.
    fn read(bytes: &[u8], overlap: bool) -> VbcResult<Tables> {
        let mut reader = Deserializer::new(bytes);
        let header = reader.parse_header()?;
        reader.header = Some(header.clone());
        reader.offset = header.string_table_offset as usize;
        let strings = reader.parse_string_table(header.string_table_size)?;
        if overlap {
            reader
                .overlap_tables(&header, "orders", &strings)
                .expect("start reader")
        } else {
            reader.read_tables(&header, "orders", &strings, Input::Module)
        }
    }

    fn image(mut function: FunctionDescriptor, name: &str) -> List<u8> {
        let mut module = VbcModule::new("orders".into());
        let ty = module.intern_string("Order");
        module.types.push(TypeDescriptor {
            id: TypeId(TypeId::FIRST_USER),
            name: ty,
            kind: TypeKind::Record,
            alignment: 8,
            ..TypeDescriptor::default()
        });
        function.name = module.intern_string(name);
        module.functions.push(function);
        serialize_module(&module).unwrap().into()
    }

    fn nested(depth: usize) -> List<u8> {
        // The sequence consumes ONE TypeRef node. Every surrounding dynamic
        // object has exactly one bound and one argument. The protocol does
        // not recurse separately, so depth-1 wrappers give depth exactly.
        let mut sequence = ConstSequence::Integers([128].into());
        for _ in 1..MAX_SEQUENCE_DEPTH {
            sequence = ConstSequence::Arrays([sequence].into());
        }
        let mut ty = TypeRef::ConstSequence(sequence);
        for _ in 1..depth {
            let mut bounds = List::new();
            bounds.push(ProtocolApplication {
                protocol: ProtocolId(TypeId::FIRST_USER),
                args: [ty].into(),
            });
            ty = TypeRef::Dynamic(DynamicProtocolType {
                bounds,
                bindings: List::new(),
            });
        }
        let mut function = FunctionDescriptor::new(crate::types::StringId(0));
        function.return_type = ty;
        image(function, "read")
    }

    #[test]
    fn function_reader_honors_both_depth_limits_on_the_ordinary_stack() {
        let mut bytes = nested(MAX_TYPE_REF_DEPTH);
        for parallel in [false, true] {
            let (_, functions) = read(&bytes, parallel).unwrap();
            let mut current = &functions[0].return_type;
            for _ in 1..MAX_TYPE_REF_DEPTH {
                let TypeRef::Dynamic(object) = current else {
                    panic!("missing bound")
                };
                assert_eq!(object.bounds.len(), 1);
                assert_eq!(object.bounds[0].args.len(), 1);
                current = &object.bounds[0].args[0];
            }
            let TypeRef::ConstSequence(mut_seq) = current else {
                panic!("missing sequence")
            };
            let mut seq = mut_seq;
            for _ in 1..MAX_SEQUENCE_DEPTH {
                let ConstSequence::Arrays(items) = seq else {
                    panic!("missing array")
                };
                assert_eq!(items.len(), 1);
                seq = &items[0];
            }
            assert_eq!(seq, &ConstSequence::Integers([128].into()));
        }
        let too_deep = nested(MAX_TYPE_REF_DEPTH + 1);
        for parallel in [false, true] {
            assert!(matches!(read(&too_deep, parallel),
                Err(VbcError::Deserialization(e)) if e == "type reference exceeds structural resource limit"));
        }
        // The writer refuses a sequence over the limit. Replace just the final
        // leaf by a one-child sequence with exactly the same encoded size.
        // No count, offset, sibling or trailing record needs adjustment.
        let mut leaf = Default::default();
        ConstSequence::Integers([128].into()).encode(&mut leaf);
        let mut child = Default::default();
        ConstSequence::Arrays([ConstSequence::Integers([].into())].into()).encode(&mut child);
        assert_eq!(leaf.len(), child.len());
        let at = unique_in_function(&bytes, &leaf);
        bytes.as_mut_slice()[at..at + child.len()].copy_from_slice(&child);
        for parallel in [false, true] {
            assert!(matches!(read(&bytes, parallel),
                Err(VbcError::Deserialization(e)) if e == "constant sequence exceeds maximum nesting depth"));
        }
    }

    fn unique_in_function(bytes: &[u8], needle: &[u8]) -> usize {
        let header = Deserializer::new(bytes).parse_header().unwrap();
        let start = header.function_table_offset as usize;
        let end = header.constant_pool_offset as usize;
        let mut hits = bytes[start..end]
            .windows(needle.len())
            .enumerate()
            .filter_map(|(i, b)| (b == needle).then_some(start + i));
        let at = hits.next().expect("serialized value");
        assert!(hits.next().is_none());
        at
    }

    #[test]
    fn malformed_signature_cannot_displace_an_earlier_type_error() {
        use verum_ast::{ItemKind, source_signature::capture_source_signature};
        use verum_fast_parser::Parser;
        let mut ast = Parser::new("fn retain() -> Int { 7 }")
            .parse_module()
            .unwrap();
        let ItemKind::Function(decl) = ast.items.remove(0).kind else {
            panic!("function")
        };
        let signature = capture_source_signature(&decl, false).unwrap();
        let (encoded, _) = crate::source_signature_codec::encode(
            &signature, false, crate::source_signature_codec::Format::Module,
        ).unwrap();
        let mut function = FunctionDescriptor::new(crate::types::StringId(0));
        function.return_type = TypeRef::Concrete(TypeId::INT);
        function.source_signature = Some(signature.into());
        let mut bytes = image(function, "retain");
        for parallel in [false, true] {
            let (_, functions) = read(&bytes, parallel).unwrap();
            assert!(functions[0].source_signature.is_some());
        }
        let at = unique_in_function(&bytes, &encoded);
        bytes[at] = 0xff;
        let serial = read(&bytes, false).unwrap_err();
        assert!(matches!(&serial, VbcError::Deserialization(_)));
        assert_eq!(
            read(&bytes, true).unwrap_err().to_string(),
            serial.to_string()
        );

        let header = Deserializer::new(&bytes).parse_header().unwrap();
        let mut kind = header.type_table_offset as usize;
        crate::encoding::decode_u32(&bytes, &mut kind).unwrap();
        crate::encoding::decode_u32(&bytes, &mut kind).unwrap();
        assert_eq!(bytes[kind], TypeKind::Record as u8);
        bytes[kind] = 0xff;
        for parallel in [false, true] {
            assert!(matches!(
                read(&bytes, parallel),
                Err(VbcError::InvalidTypeKind(0xff))
            ));
        }
    }
}
