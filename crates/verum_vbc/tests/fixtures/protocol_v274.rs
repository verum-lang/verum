//! Type-only imports following the 2.74 writer at d0e71af53^ and its 2.75
//! successor. Keep executable code in the caller's format. Only the imported
//! implementation rows cross this wire, with method slots linked by the caller.
use verum_common::List;
use verum_vbc::{
    VbcError, VbcModule,
    deserialize::deserialize_module_validated,
    encoding::write_varint,
    types::{TypeId, TypeParamId, TypeRef},
};

fn image(module: &VbcModule, owners: &[TypeId], minor: u16, include_nullary: bool) -> List<u8> {
    const HEADER: usize = 96;
    let mut bytes = List::from_elem(0u8, HEADER);
    for (text, id) in module.strings.iter() {
        assert_eq!(id.0 as usize, bytes.len() - HEADER);
        bytes.extend_from_slice(&(text.len() as u32).to_le_bytes());
        bytes.extend_from_slice(text.as_bytes());
    }
    let start = bytes.len() as u32;
    let mut ids = List::from(owners.to_vec());
    for &owner in owners {
        for row in &module.get_type(owner).unwrap().protocols {
            let id = TypeId(row.protocol.0);
            if !ids.contains(&id) {
                ids.push(id);
            }
        }
    }
    for &id in &ids {
        let ty = module.get_type(id).unwrap();
        let receiver = owners.contains(&id);
        bytes.extend_from_slice(&id.0.to_le_bytes());
        bytes.extend_from_slice(&ty.name.0.to_le_bytes());
        bytes.extend_from_slice(&[if receiver { 1 } else { 3 }, 1]); // record or protocol, public
        bytes.extend_from_slice(&0u32.to_le_bytes());
        bytes.extend_from_slice(&1u32.to_le_bytes());
        assert!(ty.type_params.len() <= 1);
        bytes.push(ty.type_params.len() as u8);
        for param in &ty.type_params {
            bytes.extend_from_slice(&param.name.0.to_le_bytes());
            bytes.extend_from_slice(&[0, 0, 2, 0, 0, 0]); // slot zero, invariant, unbounded
        }
        bytes.extend_from_slice(&[0; 4]); // fields, variants, drop, clone
        let rows = if receiver {
            ty.protocols.as_slice()
        } else {
            &[]
        };
        write_varint(rows.len() as u64, &mut bytes).unwrap();
        for row in rows {
            bytes.extend_from_slice(&row.protocol.0.to_le_bytes());
            bytes.extend_from_slice(&[0, 0]); // no method slots in a type import, no associated types
            write_varint(row.protocol_args_text.len() as u64, &mut bytes).unwrap();
            for name in &row.protocol_args_text {
                bytes.extend_from_slice(&name.0.to_le_bytes());
            }
            bytes.extend_from_slice(&[0, 1]); // no function bounds, source implementation present
            let source = serde_json::to_vec(row.source_implementation.as_ref().unwrap()).unwrap();
            write_varint(source.len() as u64, &mut bytes).unwrap();
            bytes.extend_from_slice(&source);
            let head = row.application.as_ref().unwrap();
            if head.arguments.is_empty() && !include_nullary {
                bytes.push(0); // 2.74 had no way to encode this scope
            } else {
                bytes.push(1);
                bytes.extend_from_slice(&head.scope);
                match head.arguments.as_slice() {
                    [] => bytes.push(0),
                    [TypeRef::Generic(TypeParamId(0))] => bytes.extend_from_slice(&[1, 2, 0, 0]),
                    other => panic!("unexpected implementation arguments: {other:?}"),
                }
            }
        }
        // Alias, wrapper, alias spelling, origin, layout, unrestricted resource,
        // source declaration, inherent implementations. No later descriptor tails.
        bytes.extend_from_slice(&[0, 0, 0, 0, 0, 1, 0, 0]);
    }
    let code = bytes.len() as u32;
    bytes.push(0); // uncompressed empty bytecode
    let wire = bytes.as_mut_slice();
    wire[..4].copy_from_slice(b"VBC1");
    wire[4..6].copy_from_slice(&2u16.to_le_bytes());
    wire[6..8].copy_from_slice(&minor.to_le_bytes());
    for (offset, value) in [
        (12, module.header.module_name_offset),
        (16, start),
        (20, ids.len() as u32),
        (24, code),
        (32, code),
        (40, HEADER as u32),
        (44, start - HEADER as u32),
        (48, code),
        (52, 1),
        (56, code + 1),
    ] {
        wire[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    let hash = blake3::hash(&wire[HEADER..]);
    wire[72..80].copy_from_slice(&hash.as_bytes()[..8]);
    wire[80..88].copy_from_slice(&blake3::hash(&[]).as_bytes()[..8]);
    bytes
}

pub fn with_legacy_rows(mut caller: VbcModule, names: &[&str]) -> VbcModule {
    assert_eq!(verum_vbc::format::NULLARY_IMPLEMENTATION_SCOPE_VERSION, 75);
    let owners: List<_> = names
        .iter()
        .map(|name| {
            caller
                .types
                .iter()
                .find(|ty| caller.get_string(ty.name) == Some(*name))
                .unwrap()
                .id
        })
        .collect();
    let old = deserialize_module_validated(&image(&caller, &owners, 74, false)).unwrap();
    let scoped = deserialize_module_validated(&image(&caller, &owners, 75, true)).unwrap();
    let error = deserialize_module_validated(&image(&caller, &owners, 74, true)).unwrap_err();
    assert!(
        matches!(&error, VbcError::Deserialization(reason)
        if reason == "invalid applied protocol type argument count"),
        "{error}"
    );

    for id in owners {
        let ty = caller.types.iter_mut().find(|ty| ty.id == id).unwrap();
        let old_rows = &old.get_type(id).unwrap().protocols;
        let scoped_rows = &scoped.get_type(id).unwrap().protocols;
        assert!(!ty.protocols.is_empty());
        assert_eq!(ty.protocols.len(), old_rows.len());
        assert_eq!(ty.protocols.len(), scoped_rows.len());
        for (i, row) in ty.protocols.iter_mut().enumerate() {
            let mut expected = row.clone();
            expected.methods.clear();
            assert_eq!(scoped_rows[i], expected);
            if row.application.as_ref().unwrap().arguments.is_empty() {
                expected.application = None;
            }
            assert_eq!(old_rows[i], expected);
            let methods = std::mem::take(&mut row.methods);
            *row = old_rows[i].clone();
            row.methods = methods;
        }
    }
    caller
}
