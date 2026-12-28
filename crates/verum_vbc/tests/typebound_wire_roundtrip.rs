//! TYPEBOUND-CARRY (v2.11, T0701) wire pin: `TypeParamDescriptor.
//! type_bounds` must survive serialize→deserialize byte-for-byte.
//!
//! The metadata sidecar is built from `archive.load_module` — a wire
//! round-trip — so a codec that drops this field silently severs the
//! fn-bound linkage (`F: fn(I.Item) -> B`) that impl-level
//! existentials like `B` are extracted from (measured pre-v2.11:
//! reader saw bounds_parsed=0 with the writer landed, and
//! `m.next()` judged `Some(_)` E404 on a fully concrete receiver).

use verum_vbc::TypeRef;

#[test]
fn type_bounds_survive_wire_roundtrip() {
    let mut module = verum_vbc::module::VbcModule::new("tb_pin".to_string());

    let name_f = module.intern_string("F");
    let name_fn = module.intern_string("adapter_fn");
    let bound = TypeRef::Function {
        is_async: false,
        params: vec![TypeRef::Generic(verum_vbc::types::TypeParamId(0))],
        return_type: Box::new(TypeRef::Generic(verum_vbc::types::TypeParamId(2))),
        contexts: smallvec::SmallVec::new(),
    };
    let mut fd = verum_vbc::module::FunctionDescriptor::new(name_fn);
    fd.type_params.push(verum_vbc::types::TypeParamDescriptor {
        name: name_f,
        id: verum_vbc::types::TypeParamId(1),
        bounds: smallvec::SmallVec::new(),
        default: None,
        variance: verum_vbc::types::Variance::Invariant,
        type_bounds: smallvec::smallvec![bound.clone()],
    });
    module.add_function(fd);

    let bytes = verum_vbc::serialize::serialize_module(&module)
        .expect("serialize");
    let decoded = verum_vbc::deserialize::deserialize_module(&bytes)
        .expect("deserialize");

    let dfd = decoded
        .functions
        .iter()
        .find(|f| decoded.strings.get(f.name) == Some("adapter_fn"))
        .expect("descriptor present");
    let tp = dfd
        .type_params
        .iter()
        .find(|tp| decoded.strings.get(tp.name) == Some("F"))
        .expect("type param F present");
    assert_eq!(
        tp.type_bounds.len(),
        1,
        "fn-bound dropped at the wire — sidecar linkage severed"
    );
    assert_eq!(
        tp.type_bounds[0], bound,
        "fn-bound structure mutated in transit"
    );
}

fn module_with_bounds(count: usize) -> verum_vbc::VbcModule {
    use verum_common::Heap;
    use verum_vbc::{
        FunctionDescriptor, TypeDescriptor, TypeId, TypeKind, VbcModule,
        bytecode::encode_instruction,
        instruction::Instruction,
        types::{TypeParamDescriptor, TypeParamId},
    };
    let mut module = VbcModule::new("shapes".into());
    let parameter = TypeParamDescriptor {
        name: module.intern_string("T"),
        id: TypeParamId(0),
        ..Default::default()
    };
    let mut callable = TypeParamDescriptor {
        name: module.intern_string("F"),
        id: TypeParamId(1),
        ..Default::default()
    };
    for i in 0..count {
        callable.type_bounds.push(TypeRef::Function {
            is_async: i % 2 != 0,
            params: [TypeRef::Generic(parameter.id)].into(),
            return_type: Heap::new(TypeRef::Generic(parameter.id)),
            contexts: Default::default(),
        });
    }
    let mut ty = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: module.intern_string("Adapter"),
        kind: TypeKind::Record,
        alignment: 8,
        ..Default::default()
    };
    ty.type_params.push(parameter);
    ty.type_params.push(callable);
    let mut function = FunctionDescriptor::new(module.intern_string("adapt"));
    function.type_params = ty.type_params.clone();
    function.register_count = 1;
    encode_instruction(&Instruction::RetV, &mut module.bytecode);
    function.bytecode_length = module.bytecode.len() as u32;
    module.add_type(ty);
    module.add_function(function);
    module
}

// Empty parents, no capture counts. Both descriptors begin with the same
// parameter rows, T unconstrained followed by F with structural bounds.
fn parameter_offsets(decoded: &verum_vbc::VbcModule) -> [usize; 2] {
    [
        decoded.header.type_table_offset as usize + 18,
        decoded.header.function_table_offset as usize + 27,
    ]
}

#[test]
fn structural_bounds_use_only_populated_rows_and_preserve_wire_order() {
    use verum_vbc::{
        deserialize::deserialize_module_validated,
        interpreter::InterpreterImage,
        serialize::{serialize_interpreter_cache, serialize_module},
    };
    for count in [0, 1, 2, 64] {
        let mut module = module_with_bounds(count);
        let bytes = serialize_module(&module).unwrap();
        let decoded = deserialize_module_validated(&bytes).unwrap();
        assert_eq!(serialize_module(&decoded).unwrap(), bytes);
        let cache = serialize_interpreter_cache(&mut module).unwrap();
        let image = InterpreterImage::decode_cache(&cache).unwrap();
        for loaded in [&decoded, image.module()] {
            for params in [
                &loaded.types[0].type_params,
                &loaded.functions[0].type_params,
            ] {
                assert_eq!(params, &module.types[0].type_params);
                assert_eq!(params[0].type_bounds.capacity(), 0);
                assert_eq!(params[1].type_bounds.capacity(), count);
            }
        }
        for offset in parameter_offsets(&decoded) {
            assert_eq!(bytes[offset], 2);
            // Parameter prefix: u32 name, u16 id, variance, protocols, default.
            assert_eq!(bytes[offset + 10], 0);
            assert_eq!(bytes[offset + 20], count as u8);
            for i in 0..count {
                let at = offset + 21 + i * 9;
                let tag = if i % 2 == 0 { 0x04 } else { 0x14 };
                assert_eq!(&bytes[at..at + 9], &[tag, 1, 2, 0, 0, 2, 0, 0, 0]);
            }
        }
    }
}

#[test]
fn malformed_structural_bounds_do_not_narrow_or_skip_validation() {
    use verum_vbc::{
        VbcError, deserialize::deserialize_module_validated, serialize::serialize_module,
    };
    let bytes = serialize_module(&module_with_bounds(2)).unwrap();
    let decoded = deserialize_module_validated(&bytes).unwrap();
    for offset in parameter_offsets(&decoded) {
        let at = offset + 20;
        for count in [65u64, 1 << 32, u64::MAX] {
            let mut mutated = bytes.clone();
            let mut encoded = verum_common::List::new();
            verum_vbc::encoding::write_varint(count, &mut encoded).unwrap();
            mutated[at..at + encoded.len()].copy_from_slice(&encoded);
            assert!(matches!(
                deserialize_module_validated(&mutated),
                Err(VbcError::TableTooLarge { field: "type_param_type_bounds_count", count: seen, max: 64 })
                    if seen == count.min(u64::from(u32::MAX)) as u32
            ));
        }
        let mut bad = bytes.clone();
        bad[at + 10] = 0;
        assert!(matches!(
            deserialize_module_validated(&bad),
            Err(VbcError::InvalidTypeRefTag(0))
        ));
    }
}
