use super::*;
use crate::{VbcModule, interpreter::Interpreter};

fn vm() -> Interpreter { Interpreter::new(VbcModule::new("text_lifecycle".into()).into()) }

fn owned(vm: &mut Interpreter, bytes: &[u8], capacity: usize) -> Value {
    assert!(bytes.len() <= capacity);
    let address = super::super::ffi_extended::cbgr_user_allocate(&mut vm.state, capacity as i64 + 1, 1);
    assert_ne!(address, 0);
    // SAFETY: this real allocator supplied capacity+1 writable bytes.
    unsafe {
        std::ptr::write_bytes(address as *mut u8, 0x7f, capacity + 1);
        std::ptr::copy_nonoverlapping(bytes.as_ptr(), address as *mut u8, bytes.len());
    }
    let value = adopt_owned(&mut vm.state, Value::from_i64(address), Value::from_i64(bytes.len() as i64),
        Value::from_i64(capacity as i64)).unwrap();
    // SAFETY: adoption retains the complete live byte allocation in value.
    assert_eq!(unsafe { *((address as *const u8).add(bytes.len())) }, 0);
    value
}

#[test]
fn private_reads_revalidate_the_owned_buffer_even_for_empty_text() {
    use super::super::{byte_ops::BorrowedBytes, ffi_extended::cbgr_user_invalidate};
    use std::sync::atomic::{AtomicU16, Ordering};
    use verum_common::layout::{ALLOCATION_HEADER_CAPABILITIES_OFFSET, ALLOCATION_HEADER_SIZE};

    let mut vm = vm();
    for bytes in [b"".as_slice(), b"real\0bytes"] {
        let value = owned(&mut vm, bytes, 24);
        let storage = TextStorage::checked(&vm.state, value).unwrap();
        let address = storage.data.addr();
        let view = |vm: &Interpreter| {
            BorrowedBytes::from_text(&vm.state, value).map(|v| {
                assert_eq!(v.bytes(), bytes);
                v.charge()
            })
        };
        assert_eq!(view(&vm), Some(heap::OBJECT_HEADER_SIZE + 16));
        // A shorter extent still holds all used bytes, but no longer
        // authenticates the complete allocation including its terminator.
        assert_eq!(vm.state.cbgr_bridge_extents.get(&address), Some(&25));
        vm.state.cbgr_bridge_extents.insert(address, 24);
        assert_eq!(view(&vm), None);
        vm.state.cbgr_bridge_extents.insert(address, 25);
        vm.state.cbgr_mutable_ptrs.insert(address);
        assert_eq!(view(&vm), None);
        vm.state.cbgr_mutable_ptrs.remove(&address);

        let header = address - ALLOCATION_HEADER_SIZE as usize;
        assert!(vm.state.cbgr_allocations.contains(&header));
        let caps = header + ALLOCATION_HEADER_CAPABILITIES_OFFSET as usize;
        // SAFETY: the allocator above owns this live aligned header until
        // destroy. Use the same atomic capability field as bridge readers.
        let caps = unsafe { &*(caps as *const AtomicU16) };
        let saved = caps.swap(Capabilities::WRITE, Ordering::SeqCst);
        assert_eq!(view(&vm), None);
        caps.store(saved, Ordering::SeqCst);
        assert_eq!(view(&vm), Some(heap::OBJECT_HEADER_SIZE + 16));

        assert!(cbgr_user_invalidate(&mut vm.state, address as i64).is_some());
        // Invalidation revokes reads but keeps the release receipt live.
        assert!(storage.validate_release(&vm.state).is_ok());
        assert_eq!(view(&vm), None);
        storage.destroy(&mut vm.state).unwrap();
        assert_eq!(view(&vm), None);
        assert!(!vm.state.cbgr_allocations.contains(&header));
    }
}

#[test]
fn owned_buffer_and_descriptor_are_retired_exactly_once() {
    let mut vm = vm();
    let initial = (vm.state.heap.object_count(), vm.state.cbgr_bridge_extents.len());
    for bytes in [b"".as_slice(), b"retained bytes"] {
        let value = owned(&mut vm, bytes, bytes.len());
        let storage = TextStorage::checked(&vm.state, value).unwrap();
        let data = storage.data as usize;
        storage.destroy(&mut vm.state).unwrap();
        assert!(!vm.state.heap.contains(value.as_ptr()));
        assert!(!vm.state.cbgr_bridge_extents.contains_key(&data));
        assert!(TextStorage::checked(&vm.state, value).is_err());
        assert_eq!((vm.state.heap.object_count(), vm.state.cbgr_bridge_extents.len()), initial);
    }
}

#[test]
fn explicit_release_then_automatic_storage_cleanup_does_not_double_free() {
    let mut vm = vm();
    let value = owned(&mut vm, b"payload", 64);
    TextStorage::checked(&vm.state, value).unwrap().release_contents(&mut vm.state).unwrap();
    assert!(vm.state.heap.contains(value.as_ptr()));
    assert!(vm.state.cbgr_bridge_extents.is_empty());
    let empty = TextStorage::checked(&vm.state, value).unwrap();
    assert_eq!((empty.len, empty.capacity), (0, 0));
    empty.destroy(&mut vm.state).unwrap();
    assert_eq!(vm.state.heap.object_count(), 0);
    assert_eq!(vm.state.heap.stats().total_frees, 1);
}

#[test]
fn inline_storage_releases_its_record_without_treating_interior_bytes_as_cbgr() {
    let mut vm = vm();
    for capacity in [None, Some(64)] {
        let object = match capacity {
            Some(capacity) => vm.state.heap.alloc_text_with_capacity(b"owned inline", capacity),
            None => vm.state.heap.alloc_text(b"owned inline"),
        }.unwrap();
        let value = Value::from_ptr(object.as_ptr().cast::<u8>());
        TextStorage::checked(&vm.state, value).unwrap().destroy(&mut vm.state).unwrap();
        assert!(vm.state.cbgr_bridge_extents.is_empty());
        assert_eq!(vm.state.heap.object_count(), 0);
    }
}

#[test]
fn erasure_respects_access_to_the_original_cbgr_extent() {
    use super::super::cbgr_helpers::{encode_cbgr_ref, encode_cbgr_ref_mut};
    let mut vm = vm();
    let value = owned(&mut vm, b"secret", 17);
    let data = TextStorage::checked(&vm.state, value).unwrap().data;
    let slot = vm.state.registers.push_frame(1);
    vm.state.registers.set_absolute(slot, value);
    let generation = vm.state.registers.get_generation(slot);
    let read = encode_cbgr_ref(slot, generation);
    assert!(matches!(try_zero_owned(&mut vm.state, read), Err(InterpreterError::CapabilityDenied { .. })));
    let write = encode_cbgr_ref_mut(slot, generation);
    assert!(try_zero_owned(&mut vm.state, write).unwrap());
    let storage = TextStorage::checked(&vm.state, value).unwrap();
    assert_eq!((storage.data, storage.len, storage.capacity), (data, 6, 17));
    // SAFETY: this original CBGR allocation remains live, with capacity+1 bytes.
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 8) }, &[0, 0, 0, 0, 0, 0, 0, 0x7f]);
    storage.destroy(&mut vm.state).unwrap();
}

#[test]
fn cached_literal_ownership_survives_local_cleanup() {
    let mut vm = vm();
    let object = vm.state.heap.alloc_text(b"module literal").unwrap();
    // SAFETY: this fixture acts as the module-cache producer on its own object.
    unsafe { (*object.as_ptr()).flags.insert(heap::ObjectFlags::MODULE_LITERAL); }
    let value = Value::from_ptr(object.as_ptr().cast::<u8>());
    TextStorage::checked(&vm.state, value).unwrap().destroy(&mut vm.state).unwrap();
    let live = TextStorage::checked(&vm.state, value).unwrap();
    assert_eq!(live.len, 14);
    assert!(live.release_contents(&mut vm.state).is_err());
    assert_eq!(vm.state.heap.stats().total_frees, 0);
}

#[test]
fn admission_refuses_forged_interior_or_mismatched_allocation_without_consuming_it() {
    let mut vm = vm();
    let address = super::super::ffi_extended::cbgr_user_allocate(&mut vm.state, 17, 1);
    for (pointer, len, cap) in [(address + 1, 9, 15), (address, 9, 15),
        (address, 17, 16), (address, -1, 16), (address, 0, -1), (4096, 0, 0)]
    {
        assert!(adopt_owned(&mut vm.state, Value::from_i64(pointer), Value::from_i64(len),
            Value::from_i64(cap)).is_err());
        assert_eq!(vm.state.heap.object_count(), 0);
        assert_eq!(vm.state.cbgr_bridge_extents.len(), 1);
    }
    super::super::ffi_extended::cbgr_user_deallocate(&mut vm.state, address);
}

#[test]
fn a_text_tag_and_capacity_do_not_authorize_destruction() {
    let mut vm = vm();
    let object = vm.state.heap.alloc(TypeId::TEXT, heap::TEXT_RECORD_SIZE).unwrap();
    // SAFETY: a complete initialized but unreceipted Text-shaped record.
    unsafe {
        let fields = object.data_ptr().cast::<Value>();
        fields.write(Value::nil());
        fields.add(1).write(Value::from_i64(0));
        fields.add(2).write(Value::from_i64(0));
    }
    let value = Value::from_ptr(object.as_ptr().cast::<u8>());
    let storage = TextStorage::checked(&vm.state, value).unwrap();
    assert!(storage.destroy(&mut vm.state).is_err());
    assert!(vm.state.heap.contains(value.as_ptr()));
}

#[test]
fn refused_replacement_preserves_the_owner_and_reclaims_the_unpublished_buffer() {
    use crate::value::{Capabilities, ThinRef};
    let mut vm = vm();
    let previous = owned(&mut vm, b"previous", 16);
    let before = (vm.state.heap.object_count(), vm.state.cbgr_bridge_extents.len());
    let replacement = owned(&mut vm, b"replacement", 32);
    let mut slot = previous;
    let readonly = Value::from_thin_ref(ThinRef::new(
        (&mut slot as *mut Value).cast(), 1, 0, Capabilities::READ_ONLY,
    ));
    assert!(matches!(replace(&mut vm.state, previous, readonly, replacement),
        Err(InterpreterError::CapabilityDenied { .. })));
    assert_eq!(slot, previous);
    assert_eq!((vm.state.heap.object_count(), vm.state.cbgr_bridge_extents.len()), before);
    assert!(!vm.state.heap.contains(replacement.as_ptr()));
    let storage = TextStorage::checked(&vm.state, previous).unwrap();
    // SAFETY: the preserved descriptor still owns the complete checked prefix.
    assert_eq!(unsafe { std::slice::from_raw_parts(storage.data, storage.len) }, b"previous");
    storage.destroy(&mut vm.state).unwrap();
}

#[test]
fn replacement_publishes_before_retiring_old_storage_and_allows_identity() {
    use crate::value::{Capabilities, ThinRef};
    let mut vm = vm();
    let previous = owned(&mut vm, b"previous", 16);
    let replacement = owned(&mut vm, b"replacement", 32);
    let mut slot = previous;
    let writable = Value::from_thin_ref(ThinRef::new(
        (&mut slot as *mut Value).cast(), 1, 0, Capabilities::MUT_EXCLUSIVE,
    ));
    assert!(replace(&mut vm.state, previous, writable, replacement).unwrap());
    assert_eq!(slot, replacement);
    assert!(!vm.state.heap.contains(previous.as_ptr()));
    assert_eq!(vm.state.cbgr_bridge_extents.len(), 1);
    assert!(replace(&mut vm.state, replacement, writable, replacement).unwrap());
    assert_eq!(vm.state.heap.object_count(), 1);
    TextStorage::checked(&vm.state, replacement).unwrap().destroy(&mut vm.state).unwrap();
    assert!(vm.state.cbgr_bridge_extents.is_empty());
}

fn assert_storage(vm: &Interpreter, owner: Value, expected: &[u8], capacity: usize) {
    let live = TextStorage::checked(&vm.state, owner).unwrap();
    assert_eq!((live.len, live.capacity), (expected.len(), capacity));
    // SAFETY: the live reserved buffer includes the terminator slot.
    let bytes = unsafe { std::slice::from_raw_parts(live.data, live.len + 1) };
    assert_eq!(&bytes[..live.len], expected);
    assert_eq!(bytes[live.len], 0);
}

#[test]
fn reserved_append_never_materializes_the_source_or_replaces_the_owner() {
    let mut vm = vm();
    for text in ["", "\n", "é", "abc", "🚀", "abcde", "ééé", "ééé!", "a\0b\0"] {
        let capacity = 1 + text.len();
        let destination = owned(&mut vm, b">", capacity);
        let source = Value::from_small_string(text).unwrap_or_else(|| {
            let object = vm.state.heap.alloc_text(text.as_bytes()).unwrap();
            Value::from_ptr(object.as_ptr())
        });
        let initial = TextStorage::checked(&vm.state, destination).unwrap().data;
        let allocations = vm.state.heap.stats().total_allocs;
        let frees = vm.state.heap.stats().total_frees;
        append_reserved(&vm.state, destination, source).unwrap();
        assert_eq!(vm.state.heap.stats().total_allocs, allocations);
        assert_eq!(vm.state.heap.stats().total_frees, frees);
        assert_eq!(vm.state.cbgr_bridge_extents.len(), 1);
        assert_storage(&vm, destination, format!(">{text}").as_bytes(), capacity);
        let live = TextStorage::checked(&vm.state, destination).unwrap();
        assert_eq!(live.data, initial);
        live.destroy(&mut vm.state).unwrap();
        if !source.is_small_string() {
            let live = TextStorage::checked(&vm.state, source).unwrap();
            // SAFETY: checked confirms the source's initialized byte prefix.
            assert_eq!(unsafe { std::slice::from_raw_parts(live.data, live.len) }, text.as_bytes());
            live.destroy(&mut vm.state).unwrap();
        }
        assert!(vm.state.cbgr_bridge_extents.is_empty());
        assert_eq!(vm.state.heap.object_count(), 0);
    }
}

#[test]
fn reserved_append_checks_the_whole_storage_and_never_writes_on_refusal() {
    let mut vm = vm();
    let destination = owned(&mut vm, b"seed", 12);
    let short = Value::from_small_string("x").unwrap();
    let empty = Value::from_small_string("").unwrap();
    append_reserved(&vm.state, empty, empty).unwrap();
    let source = owned(&mut vm, b"", 9);
    append_reserved(&vm.state, source, source).unwrap();
    assert_storage(&vm, source, b"", 9);
    let too_long = owned(&mut vm, b"123456789", 9);
    let literal = Value::from_ptr(vm.state.heap.alloc_text(b"borrowed").unwrap().as_ptr());
    for (out, input) in [(destination, destination), (destination, too_long), (literal, short),
                         (short, short), (destination, Value::from_i64(7)), (Value::nil(), empty)] {
        assert!(append_reserved(&vm.state, out, input).is_err());
    }
    let storage = TextStorage::checked(&vm.state, destination).unwrap();
    let view = vm.state.heap.alloc(TypeId::TEXT, heap::TEXT_RECORD_SIZE).unwrap();
    // SAFETY: a complete borrowed descriptor pointing into the destination's
    // spare bytes, disjoint from the actual write but inside its reservation.
    let fields = view.data_ptr().cast::<Value>();
    unsafe {
        fields.write(Value::from_ptr(storage.data.add(10).cast_mut()));
        fields.add(1).write(Value::from_i64(2));
        fields.add(2).write(Value::from_i64(0));
        (*view.as_ptr()).flags.insert(heap::ObjectFlags::TEXT_BORROWED);
    }
    let view = Value::from_ptr(view.as_ptr());
    let error = append_reserved(&vm.state, destination, view).unwrap_err();
    assert!(matches!(error, InterpreterError::InvalidOperand { message } if message.contains("disjoint")));
    // SAFETY: only the length of the live descriptor is forged. The source
    // would exceed the backing by one byte and must fail before any read.
    unsafe { fields.add(1).write(Value::from_i64(4)) };
    assert!(append_reserved(&vm.state, destination, view).is_err());
    assert_storage(&vm, destination, b"seed", 12);
    assert_storage(&vm, too_long, b"123456789", 9);
    for owner in [destination, source, too_long] {
        TextStorage::checked(&vm.state, owner).unwrap().destroy(&mut vm.state).unwrap();
    }
}

#[test]
fn reserved_append_validates_both_borrows_before_publishing_any_byte() {
    use super::super::cbgr_helpers::{encode_cbgr_ref, encode_cbgr_ref_mut};
    let mut vm = vm();
    vm.state.config.cbgr_enabled = true;
    let destination = owned(&mut vm, b"seed", 12);
    let source = owned(&mut vm, b"!", 1);
    let slot = vm.state.registers.push_frame(2);
    vm.state.registers.set_absolute(slot, destination);
    vm.state.registers.set_absolute(slot + 1, source);
    let readonly = encode_cbgr_ref(slot, vm.state.registers.get_generation(slot));
    let writable = encode_cbgr_ref_mut(slot, vm.state.registers.get_generation(slot));
    let old = encode_cbgr_ref(slot + 1, vm.state.registers.get_generation(slot + 1));
    vm.state.registers.bump_generation(slot + 1);
    let projection_owner = vm.state.heap.alloc_array(TypeId::TUPLE, 1).unwrap();
    // SAFETY: the fixture initializes one Value in its fresh tuple.
    unsafe { projection_owner.data_ptr().cast::<Value>().write(source) };
    let projection = vm.state.heap.project_object_field(
        projection_owner.as_ptr() as usize, 0, Capabilities::READ_ONLY,
    ).unwrap();
    // SAFETY: retire the container, retaining its old projection only for rejection.
    unsafe { vm.state.heap.free(projection_owner) };
    assert!(matches!(append_reserved(&vm.state, readonly, source), Err(InterpreterError::CapabilityDenied { .. })));
    for stale in [old, projection] {
        assert!(append_reserved(&vm.state, writable, stale).is_err());
    }
    let original = TextStorage::checked(&vm.state, source).unwrap();
    let rights = original.object.header().capabilities;
    // SAFETY: the fixture temporarily restricts its own live descriptor.
    unsafe { (*original.object.as_ptr()).capabilities = Capabilities::WRITE };
    assert!(matches!(append_reserved(&vm.state, writable, source), Err(InterpreterError::CapabilityDenied { .. })));
    // SAFETY: restore the descriptor before testing the backing separately.
    unsafe { (*original.object.as_ptr()).capabilities = rights };
    assert!(super::super::ffi_extended::cbgr_user_invalidate(&mut vm.state, original.data as i64).is_some());
    assert!(append_reserved(&vm.state, writable, source).is_err());
    assert_storage(&vm, destination, b"seed", 12);
    original.destroy(&mut vm.state).unwrap();
    TextStorage::checked(&vm.state, destination).unwrap().destroy(&mut vm.state).unwrap();
}
