//! A cache image must have the same legal instruction entries as an existing module.
use verum_vbc::{
    FunctionDescriptor, FunctionId, TypeDescriptor, TypeId, TypeKind, TypeRef, VbcError, VbcModule,
    bytecode::{encode_instructions, instruction_size},
    deserialize::{deserialize_module, deserialize_module_validated},
    instruction::{Instruction, Reg, RegRange},
    serialize::serialize_module,
    validate::validate_module,
};

fn append(module: &mut VbcModule, body: &[Instruction]) {
    let id = module.functions.len() as u32;
    let mut desc = FunctionDescriptor::new(module.intern_string(&format!("f{id}")));
    desc.id = FunctionId(id);
    desc.register_count = 2;
    desc.bytecode_offset = module.bytecode.len() as u32;
    desc.bytecode_length = encode_instructions(body, &mut module.bytecode) as u32;
    module.add_function(desc);
    module.header.function_table_count = id + 1;
}

#[test]
fn program_layout_keys_are_canonical_but_fields_keep_their_declared_order() {
    let mut first = VbcModule::new("layouts".into());
    append(&mut first, &[Instruction::RetV]);
    let mut second = first.clone();
    for id in 0..64 {
        let fields = vec!["z".into(), "a".into()];
        first
            .type_field_layouts
            .insert(format!("scope.T{id:02}"), fields.clone());
        second
            .type_field_layouts
            .insert(format!("scope.T{:02}", 63 - id), fields);
    }
    let bytes = serialize_module(&first).unwrap();
    assert_eq!(bytes, serialize_module(&second).unwrap());
    let decoded = deserialize_module_validated(&bytes).unwrap();
    assert_eq!(decoded.type_field_layouts, first.type_field_layouts);
    assert_eq!(serialize_module(&decoded).unwrap(), bytes);

    second
        .type_field_layouts
        .get_mut("scope.T01")
        .unwrap()
        .swap(0, 1);
    assert_ne!(bytes, serialize_module(&second).unwrap());
    let member = verum_vbc::serialize::serialize_archive_member(&second).unwrap();
    assert!(
        deserialize_module_validated(&member)
            .unwrap()
            .type_field_layouts
            .is_empty()
    );
}

fn check_jump(module: &VbcModule, source: u32, target: u32, end: u32, valid: bool) {
    let wire = serialize_module(module).unwrap();
    for result in [
        validate_module(module),
        deserialize_module_validated(&wire).map(|_| ()),
    ] {
        if valid {
            result.unwrap();
        } else {
            assert!(
                matches!(result, Err(VbcError::JumpOutOfBounds { offset, target: actual, max })
                    if offset == source && actual == target as i32 && max == end),
                "branch at {source} to {target}, end {end}: {result:?}"
            );
        }
    }
}

#[test]
fn every_nearby_byte_is_checked_against_only_the_current_body() {
    for displacement in -3..=6 {
        let mut module = VbcModule::new("edges".into());
        append(
            &mut module,
            &[Instruction::Jmp { offset: 0 }, Instruction::RetV],
        );
        let jump = Instruction::Jmp {
            offset: displacement,
        };
        let mov = Instruction::Mov {
            dst: Reg(1),
            src: Reg(0),
        };
        let start = module.bytecode.len() as u32;
        let next = start + instruction_size(&jump) as u32;
        let ret = next + instruction_size(&mov) as u32;
        append(&mut module, &[jump, mov, Instruction::RetV]);
        let end = module.bytecode.len() as u32;
        append(&mut module, &[Instruction::Nop, Instruction::RetV]);

        let target = next.checked_add_signed(displacement).unwrap();
        // The one-past-end exit remains valid. No operand, earlier function,
        // or byte beyond that exit may become a destination.
        let valid = [start, next, ret, end].contains(&target);
        check_jump(&module, start, target, end, valid);
    }
}

#[test]
fn neither_jump_nor_handler_may_bypass_a_bound_receiver() {
    for handler in [false, true] {
        let mut module = VbcModule::new("receiver".into());
        let method_id = module.intern_string("read").0;
        let prefix = Instruction::BindMethodReceiver {
            type_ref: TypeRef::Concrete(TypeId::INT),
        };
        let displacement = instruction_size(&prefix) as i32;
        let branch = if handler {
            Instruction::TryBegin {
                handler_offset: displacement,
            }
        } else {
            Instruction::Jmp {
                offset: displacement,
            }
        };
        let target = instruction_size(&branch) as u32 + displacement as u32;
        let call = Instruction::CallM {
            dst: Reg(1),
            receiver: Reg(0),
            method_id,
            args: RegRange {
                start: Reg(0),
                count: 0,
            },
        };
        append(&mut module, &[branch, prefix, call, Instruction::RetV]);
        check_jump(&module, 0, target, module.bytecode.len() as u32, false);
    }
}

#[test]
fn register_failure_retains_the_function_and_absolute_offset() {
    let mut module = VbcModule::new("registers".into());
    append(&mut module, &[Instruction::RetV]);
    append(
        &mut module,
        &[
            Instruction::JmpIf {
                cond: Reg(2),
                offset: 0,
            },
            Instruction::RetV,
        ],
    );
    let wire = serialize_module(&module).unwrap();
    let error = deserialize_module_validated(&wire).unwrap_err();
    assert!(
        matches!(&error, VbcError::RegisterOutOfBounds { reg: 2, max: 2, context }
        if context == "fn#1@0x1"),
        "{error:?}"
    );
}

#[test]
fn decoded_type_evidence_cannot_outlive_the_checked_descriptor() {
    let mut module = VbcModule::new("types".into());
    let name = module.intern_string("Token");
    module.add_type(TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name,
        ..Default::default()
    });
    let mut wire = serialize_module(&module).unwrap();
    let mut decoded = deserialize_module_validated(&wire).unwrap();
    let is_alias_error = |err: VbcError| {
        assert!(
            matches!(&err, VbcError::Deserialization(message)
            if message.contains("alias without a runtime target")),
            "{err:?}"
        );
    };
    decoded.types[0].kind = TypeKind::Alias;
    is_alias_error(validate_module(&decoded).unwrap_err());

    // The type kind follows the two u32 identities. Both decoders check
    // declaration integrity before the strict path checks the content hash.
    wire[decoded.header.type_table_offset as usize + 8] = TypeKind::Alias as u8;
    is_alias_error(deserialize_module(&wire).unwrap_err());
    is_alias_error(deserialize_module_validated(&wire).unwrap_err());

    // A consistent source descriptor still needs the complete function table
    // to validate its lifetime hooks. Neither route may skip that check.
    module.types[0].drop_fn = Some(17);
    let wire = serialize_module(&module).unwrap();
    let decoded = deserialize_module(&wire).unwrap();
    assert!(matches!(
        validate_module(&decoded),
        Err(VbcError::InvalidFunctionId(17))
    ));
    assert!(matches!(
        deserialize_module_validated(&wire),
        Err(VbcError::InvalidFunctionId(17))
    ));
}

#[test]
fn wrapped_function_end_cannot_supply_sorted_offsets() {
    let mut module = VbcModule::new("overflow".into());
    append(&mut module, &[Instruction::RetV]);
    module.functions[0].bytecode_offset = u32::MAX;
    assert!(matches!(
        validate_module(&module),
        Err(VbcError::InvalidBytecodeOffset {
            offset: u32::MAX,
            ..
        })
    ));
}

#[test]
fn program_tables_round_trip_through_strict_decode() {
    let mut module = VbcModule::new("tables".into());
    append(&mut module, &[Instruction::RetV]);
    append(&mut module, &[Instruction::Nop, Instruction::RetV]);
    let context = module.intern_string("Reader");
    module.global_ctors.push((FunctionId(0), 17));
    module.global_dtors.push((FunctionId(1), 29));
    module.context_names.push(context);
    module.field_id_to_name.push("value".into());
    module
        .type_field_layouts
        .insert("Cell".into(), vec!["value".into()]);
    module.user_function_start = 1;
    module.cfg_keys.push(Default::default());
    let decoded = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    assert_eq!(decoded.global_ctors, module.global_ctors);
    assert_eq!(decoded.global_dtors, module.global_dtors);
    assert_eq!(decoded.context_names, module.context_names);
    assert_eq!(decoded.field_id_to_name, module.field_id_to_name);
    assert_eq!(decoded.type_field_layouts, module.type_field_layouts);
    assert_eq!(decoded.user_function_start, module.user_function_start);
    assert_eq!(decoded.cfg_keys, module.cfg_keys);
}

#[test]
fn variant_descriptors_are_out_of_line_and_keep_the_same_wire_order() {
    use verum_vbc::{
        interpreter::InterpreterImage,
        serialize::serialize_interpreter_cache,
        types::{FieldDescriptor, VariantDescriptor, VariantKind},
    };
    let empty = TypeDescriptor::default();
    assert_eq!(empty.variants.capacity(), 0);
    assert!(std::mem::size_of_val(&empty.variants) < size_of::<VariantDescriptor>());

    for count in [1u32, 4, 5, 4096] {
        let mut module = VbcModule::new("variant_layout".into());
        let name = module.intern_string("Choice");
        let field_name = module.intern_string("value");
        let mut desc = TypeDescriptor {
            id: TypeId(TypeId::FIRST_USER),
            name,
            kind: TypeKind::Sum,
            ..Default::default()
        };
        desc.variants.reserve_exact(count as usize);
        for tag in 0..count {
            let mut variant = VariantDescriptor {
                name: module.intern_string(&format!("Case{tag}")),
                tag,
                ..Default::default()
            };
            if tag == count - 1 {
                variant.kind = VariantKind::Record;
                variant.fields.push(FieldDescriptor {
                    name: field_name,
                    type_ref: TypeRef::Concrete(TypeId::INT),
                    ..Default::default()
                });
            }
            desc.variants.push(variant);
        }
        module.add_type(desc);
        let wire = serialize_module(&module).unwrap();
        let decoded = deserialize_module_validated(&wire).unwrap();
        assert_eq!(decoded.types[0].variants, module.types[0].variants);
        assert_eq!(serialize_module(&decoded).unwrap(), wire);
        let executable = serialize_interpreter_cache(&mut module).unwrap();
        let image = InterpreterImage::decode_cache(&executable).unwrap();
        assert_eq!(image.module().types[0].variants, decoded.types[0].variants);
    }
}

#[test]
fn excessive_variant_counts_are_rejected_before_narrowing() {
    let mut module = VbcModule::new("variant_layout".into());
    let name = module.intern_string("Choice");
    module.add_type(TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name,
        ..Default::default()
    });
    let wire = serialize_module(&module).unwrap();
    let header = deserialize_module_validated(&wire).unwrap().header;
    // ID, name, kind, visibility, size, alignment, no parameters or fields.
    let at = header.type_table_offset as usize + 4 + 4 + 1 + 1 + 4 + 4 + 1 + 1;
    assert_eq!(&wire[at - 2..=at], &[0, 0, 0]);
    for count in [4097u64, 1 << 32, u64::MAX] {
        let mut invalid = wire.clone();
        let mut encoded = verum_common::List::new();
        verum_vbc::encoding::write_varint(count, &mut encoded).unwrap();
        invalid[at..at + encoded.len()].copy_from_slice(&encoded);
        for result in [
            deserialize_module(&invalid),
            deserialize_module_validated(&invalid),
        ] {
            assert!(matches!(result,
                Err(VbcError::TableTooLarge { field: "variants_count", count: observed, max: 4096 })
                    if observed == count.min(u32::MAX as u64) as u32));
        }
    }

    // A bounded but unfulfillable count must still report the first bad arm.
    let mut short = wire;
    let mut encoded = verum_common::List::new();
    verum_vbc::encoding::write_varint(4096, &mut encoded).unwrap();
    let row = at + encoded.len();
    short.as_mut_slice()[at..row].copy_from_slice(&encoded);
    short[row + 8] = u8::MAX;
    assert!(matches!(
        deserialize_module_validated(&short),
        Err(VbcError::InvalidHeader {
            field: "variant_kind",
            ..
        })
    ));
}

fn field_image(payload: bool, count: usize) -> VbcModule {
    use verum_vbc::types::{
        DeclaredFieldVisibility, FieldDescriptor, VariantDescriptor, VariantKind,
    };

    let mut module = VbcModule::new("field_layout".into());
    let mut ty = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: module.intern_string("Layout"),
        kind: if payload {
            TypeKind::Sum
        } else {
            TypeKind::Record
        },
        ..Default::default()
    };
    let fields = if payload {
        ty.variants.push(VariantDescriptor {
            name: module.intern_string("Data"),
            kind: VariantKind::Record,
            ..Default::default()
        });
        &mut ty.variants[0].fields
    } else {
        &mut ty.fields
    };
    for i in 0..count {
        fields.push(FieldDescriptor {
            name: module.intern_string(&format!("f{i}")),
            offset: (8 * i) as u32,
            type_ref: TypeRef::Concrete(TypeId::INT),
            declaration_type: Some(TypeRef::Concrete(TypeId::INT)),
            declared_visibility: Some(DeclaredFieldVisibility::Public),
            ..Default::default()
        });
    }
    module.add_type(ty);
    module
}

#[test]
fn field_storage_preserves_both_layouts_and_exact_wire_order() {
    use verum_vbc::{interpreter::InterpreterImage, serialize::serialize_interpreter_cache};

    for (payload, limit) in [(false, 4096), (true, 1024)] {
        for count in [0, 1, 4, 5, limit] {
            let mut module = field_image(payload, count);
            let wire = serialize_module(&module).unwrap();
            let decoded = deserialize_module_validated(&wire).unwrap();
            let desc = &decoded.types[0];
            let fields = if payload {
                &desc.variants[0].fields
            } else {
                &desc.fields
            };
            assert_eq!(fields.len(), count);
            assert_eq!(fields.capacity(), count);
            assert_eq!(desc, &module.types[0]);
            assert_eq!(serialize_module(&decoded).unwrap(), wire);

            let cache = serialize_interpreter_cache(&mut module).unwrap();
            let image = InterpreterImage::decode_cache(&cache).unwrap();
            assert_eq!(&image.module().types[0], desc);
            if count == 1 {
                // A concrete Int, public visibility, no refinement or spelling,
                // explicit declaration type and declared public visibility.
                let mut row = verum_common::List::new();
                row.push(1u8);
                row.extend_from_slice(&fields[0].name.0.to_le_bytes());
                row.push(1);
                row.extend_from_slice(&TypeId::INT.0.to_le_bytes());
                row.extend_from_slice(&0u32.to_le_bytes());
                row.push(1);
                row.extend_from_slice(&[0; 12]);
                row.extend_from_slice(&[1, 1]);
                row.extend_from_slice(&TypeId::INT.0.to_le_bytes());
                row.push(2);
                let at = decoded.header.type_table_offset as usize + if payload { 32 } else { 19 };
                for bytes in [wire.as_slice(), cache.as_slice()] {
                    assert_eq!(&bytes[at..at + row.len()], row.as_slice());
                }
            }
        }
    }
}

#[test]
fn field_counts_are_bounded_before_narrowing_without_masking_the_first_error() {
    use verum_vbc::{
        encoding::write_varint, interpreter::InterpreterImage,
        serialize::serialize_interpreter_cache,
    };

    for (payload, field, limit) in [
        (false, "fields_count", 4096u32),
        (true, "variant_fields_count", 1024),
    ] {
        let mut module = field_image(payload, 1);
        let wire = serialize_module(&module).unwrap();
        let start = deserialize_module_validated(&wire)
            .unwrap()
            .header
            .type_table_offset as usize;
        // Descriptor prefix through the empty type parameter count. Sum types
        // also have an empty field count and a single bare variant prefix.
        let at = start + if payload { 32 } else { 19 };
        let cache = serialize_interpreter_cache(&mut module).unwrap();
        for (bytes, executable) in [(wire.as_slice(), false), (cache.as_slice(), true)] {
            let failure = |bytes: &[u8]| {
                if executable {
                    InterpreterImage::decode_cache(bytes)
                        .err()
                        .expect("malformed VEX1")
                } else {
                    deserialize_module_validated(bytes).unwrap_err()
                }
            };
            assert_eq!(bytes[at], 1);
            for count in [u64::from(limit) + 1, 1 << 32, u64::MAX] {
                let mut bad = verum_common::List::from(bytes);
                let mut encoded = verum_common::List::new();
                write_varint(count, &mut encoded).unwrap();
                bad.as_mut_slice()[at..at + encoded.len()].copy_from_slice(&encoded);
                assert!(matches!(failure(&bad),
                    VbcError::TableTooLarge { field: key, count: observed, max }
                        if key == field && max == limit && observed == count.min(u64::from(u32::MAX)) as u32));
            }

            let mut short = verum_common::List::from(bytes);
            let mut encoded = verum_common::List::new();
            write_varint(u64::from(limit), &mut encoded).unwrap();
            let row = at + encoded.len();
            short.copy_within(at + 1..at + 15, row);
            short.as_mut_slice()[at..row].copy_from_slice(&encoded);
            short[row + 13] = u8::MAX;
            assert!(matches!(failure(&short),
                VbcError::InvalidHeader { field: "field_visibility", offset } if offset == row + 14));
        }
    }
}
