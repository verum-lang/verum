//! Direct Map admission must finish before a caller can consume an owned key.
use super::*;
use crate::{
    VbcModule,
    types::{FieldDescriptor, TypeDescriptor, TypeKind},
};
use std::sync::Arc;

fn map_state() -> InterpreterState {
    let mut module = VbcModule::new("core.collections.map".into());
    module.header.version_minor = crate::format::MAP_DIRECT_OPS_VERSION;
    let slot = TypeId(TypeId::FIRST_USER);
    let int = TypeId::INT;
    for (id, name, fields) in [
        (
            slot,
            "core.collections.map.Slot",
            [
                ("key", TypeId::TEXT),
                ("value", int),
                ("hash", int),
                ("psl", int),
            ],
        ),
        (
            TypeId::MAP,
            "core.collections.map.Map",
            [
                ("len", int),
                ("cap", int),
                ("entries", TypeId::PTR),
                ("tombstones", int),
            ],
        ),
    ] {
        let mut desc = TypeDescriptor {
            id,
            name: module.intern_string(name),
            kind: TypeKind::Record,
            size: 32,
            alignment: 8,
            ..Default::default()
        };
        for (i, (name, ty)) in fields.into_iter().enumerate() {
            desc.fields.push(FieldDescriptor {
                name: module.intern_string(name),
                offset: (8 * i) as u32,
                type_ref: TypeRef::Concrete(ty),
                ..Default::default()
            });
        }
        module.types.push(desc);
    }
    let mut state = InterpreterState::new(Arc::new(module));
    state.config.max_instructions = 0;
    state.config.timeout_ms = 0;
    state
}

#[test]
fn map_header_requires_the_entire_live_readable_record() {
    let mut state = map_state();
    let zero = Value::from_i64(0);
    for words in [4, 3, 4] {
        let mut map = state
            .heap
            .alloc(TypeId::MAP, words * size_of::<Value>())
            .unwrap();
        let value = Value::from_ptr(map.as_ptr());
        let original = *map.header();
        // SAFETY: the three words read by the old decoder all exist. Only
        // the trailing tombstone count is missing from the short record.
        unsafe {
            map.data_ptr().cast::<[Value; 3]>().write([zero; 3]);
            if words == 4 {
                map.data_ptr().cast::<Value>().add(3).write(zero);
            }
            map.header_mut().size = 32;
        }
        let read = |s: &mut InterpreterState| read_canonical_map_header(s, value, TypeId::MAP);
        if words == 3 {
            assert!(read(&mut state).is_none());
        } else {
            assert_eq!(read(&mut state), Some((0, zero)));
            // SAFETY: this test exclusively owns all four fields and the live header.
            let fields = map.data_ptr().cast::<Value>();
            unsafe {
                fields.write(Value::from_i64(1));
            }
            assert!(read(&mut state).is_none(), "len cannot exceed capacity");
            // SAFETY: restore the valid length before changing generation.
            unsafe {
                fields.write(zero);
                map.header_mut().generation = 0;
            }
            assert!(read(&mut state).is_none());
            // SAFETY: restore the generation before independently denying READ.
            unsafe {
                *map.header_mut() = original;
                map.header_mut().set_capabilities(Capabilities::WRITE);
            }
            assert!(read(&mut state).is_none());
        }
        // SAFETY: restore the original size and generation before retirement.
        unsafe {
            *map.header_mut() = original;
            state.heap.free(map);
        }
    }
}

#[test]
fn direct_key_admission_keeps_the_release_receipt_and_rejects_references() {
    use crate::interpreter::ObjectFlags;
    let mut state = map_state();
    for key in [
        Value::nil(),
        Value::cbgr_regref(0, 1, false),
        Value::cbgr_regref(0, 1, true),
    ] {
        assert!(validate_owned_text_key(&state, key).unwrap().is_none());
    }
    let mut obj = state.heap.alloc_text(b"owned query").unwrap();
    let key = Value::from_ptr(obj.as_ptr());
    let original = obj.header().flags;
    // SAFETY: the payload remains readable inline but no CBGR allocation
    // backs it. A false producer receipt alone must reject this owner.
    unsafe {
        obj.header_mut().flags.remove(ObjectFlags::TEXT_STORAGE);
        obj.header_mut()
            .flags
            .insert(ObjectFlags::TEXT_OWNED_BUFFER);
    }
    assert!(matches!(validate_owned_text_key(&state, key),
        Err(InterpreterError::InvalidOperand { message }) if message.contains("storage receipt")));
    assert!(state.heap.contains(key.as_ptr()));
    // SAFETY: restore the producer-issued flags before retrying in this VM.
    unsafe {
        obj.header_mut().flags = original;
    }
    let (view, storage) = validate_owned_text_key(&state, key).unwrap().unwrap();
    assert_eq!(view.as_slice(), b"owned query");
    storage.unwrap().destroy(&mut state).unwrap();
    assert!(!state.heap.contains(key.as_ptr()));
}
