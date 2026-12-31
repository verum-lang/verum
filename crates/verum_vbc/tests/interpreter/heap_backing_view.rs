//! Internal heap authority controls; included by interpreter::heap.
use super::*;
use verum_common::List;

#[test]
fn base_and_exact_data_share_one_tracked_payload() {
    let mut heap = Heap::new();
    let object = heap.alloc(TypeId::BYTE_LIST, 16).unwrap();
    let base = object.as_ptr() as *mut u8;
    let data = unsafe { base.add(OBJECT_HEADER_SIZE) };
    for address in [base, data] {
        let backing = heap.backing_view(address);
        assert_eq!(backing.data, data);
        assert_eq!(backing.owner, Some(base));
        assert_eq!(backing.payload_size, Some(16));
    }
}
#[test]
fn raw_empty_and_foreign_heap_addresses_do_not_invent_headers() {
    let heap = Heap::new();
    let mut raw = [0u8; 64];
    let mut foreign = Heap::new();
    let object = foreign.alloc(TypeId::BYTE_LIST, 16).unwrap();
    for address in [
        std::ptr::null_mut(),
        raw.as_mut_ptr(),
        object.as_ptr() as *mut u8,
    ] {
        let backing = heap.backing_view(address);
        assert_eq!(backing.data, address);
        assert_eq!(backing.owner, None);
        assert_eq!(backing.payload_size, None);
    }
}
#[test]
fn managed_copy_never_exceeds_payload_even_when_generic_size_is_erased() {
    let mut heap = Heap::new();
    let object = heap.alloc(TypeId::BYTE_LIST, 16).unwrap();
    let backing = heap.backing_view(object.as_ptr() as *mut u8);
    assert_eq!(backing.copy_len(128, 24), 16);
    assert_eq!(backing.copy_len(128, 4), 4);
    assert_eq!(backing.copy_len(2, 24), 2);
}

#[test]
fn backing_membership_tracks_free_clear_and_new_allocations() {
    let mut heap = Heap::new();
    let first = heap.alloc(TypeId::BYTE_LIST, 16).unwrap();
    let base = first.as_ptr() as *mut u8;
    let data = first.data_ptr();
    assert_eq!(heap.object_count(), 1);
    assert_eq!(heap.backing_view(unsafe { data.add(1) }).owner, None);
    unsafe { heap.free(first) };
    assert_eq!(heap.object_count(), 0);
    assert_eq!(heap.backing_view(base).owner, None);
    assert_eq!(heap.backing_view(data).owner, None);

    let second = heap.alloc(TypeId::BYTE_LIST, 16).unwrap();
    let second_base = second.as_ptr() as *mut u8;
    let second_data = second.data_ptr();
    assert_eq!(heap.backing_view(second_data).owner, Some(second_base));
    unsafe { heap.clear() };
    assert_eq!(heap.object_count(), 0);
    assert_eq!(heap.backing_view(second_base).owner, None);
    assert_eq!(heap.backing_view(second_data).owner, None);
    let third = heap.alloc(TypeId::BYTE_LIST, 32).unwrap();
    assert_eq!(heap.object_count(), 1);
    assert_eq!(
        heap.backing_view(third.data_ptr()).owner,
        Some(third.as_ptr() as *mut u8)
    );
}

fn assert_exact_membership(heap: &Heap) {
    for object in heap.objects.iter() {
        assert!(heap.contains(object.as_ptr()));
    }
}

#[test]
fn retiring_front_middle_and_tail_preserves_other_live_payloads() {
    let mut heap = Heap::new();
    let mut objects: List<_> = (0u64..17).map(|value| {
        Some(heap.alloc_with_init(TypeId::U64, 8, |bytes| {
            bytes.copy_from_slice(&value.to_ne_bytes());
        }).unwrap())
    }).collect();
    let mut retired = verum_common::Set::new();
    for index in [0, 8, 16, 15, 1, 7, 9] {
        let object = objects[index].take().unwrap();
        let address = object.as_ptr();
        // SAFETY: each selected object is live, belongs to this heap, and is
        // not dereferenced after retirement.
        unsafe { heap.free(object) };
        retired.insert(index);
        assert!(!heap.contains(address));
        assert_exact_membership(&heap);
        for (index, object) in objects.iter().enumerate() {
            let Some(object) = object else { continue; };
            assert!(heap.contains(object.as_ptr()));
            // SAFETY: membership establishes this original eight-byte payload.
            assert_eq!(unsafe { object.data_ptr().cast::<u64>().read_unaligned() }, index as u64);
        }
    }
    assert_eq!(heap.allocated(), (17 - retired.len()) * (OBJECT_HEADER_SIZE + 8));
    assert_eq!(heap.stats().total_frees, retired.len() as u64);
    // SAFETY: the test retains no references into the remaining allocations.
    unsafe { heap.clear() };
    assert_exact_membership(&heap);
    assert_eq!(heap.allocated(), 0);
    let next = heap.alloc(TypeId::I64, 8).unwrap();
    assert!(heap.contains(next.as_ptr()));
    assert_exact_membership(&heap);
}

#[test]
fn permuted_retirement_releases_every_owner_exactly_once() {
    let mut heap = Heap::new();
    const COUNT: usize = 2048;
    let mut objects: List<_> = (0..COUNT).map(|_| Some(heap.alloc(TypeId::I64, 8).unwrap())).collect();
    // An odd multiplier permutes the original allocation order modulo COUNT;
    // it is independent of the live allocation set's storage order.
    for step in 0..COUNT {
        let object = objects[(step * 4051) % COUNT].take().unwrap();
        let address = object.as_ptr();
        // SAFETY: the permutation visits each live owner once.
        unsafe { heap.free(object) };
        assert!(!heap.contains(address));
        assert_eq!(heap.object_count(), COUNT - step - 1);
        assert_exact_membership(&heap);
    }
    assert_eq!(heap.allocated(), 0);
    assert_eq!(heap.stats().total_allocs, COUNT as u64);
    assert_eq!(heap.stats().total_frees, COUNT as u64);
}

#[test]
fn flat_bucket_grants_conflict_only_on_the_same_live_cell() {
    use crate::value::{Capabilities, Value};
    use crate::interpreter::{CbgrViolationKind, InterpreterError};

    let mut heap = Heap::new();
    let stride = std::mem::size_of::<Value>();
    let owner = heap.alloc_array(TypeId::MAP, 4).unwrap();
    let entries = heap.alloc_array(TypeId::ARRAY, 4).unwrap();
    let owner_base = owner.as_ptr() as usize;
    let entry_base = entries.as_ptr() as usize;
    // SAFETY: the fresh owner and entry arrays each contain four live Value slots.
    unsafe {
        owner.data_ptr().cast::<Value>().add(2).write(Value::from_ptr(entries.as_ptr()));
        for (index, n) in [1, 11, 17, 21].into_iter().enumerate() {
            entries.data_ptr().cast::<Value>().add(index).write(Value::from_i64(n));
        }
    }
    let read = Capabilities::READ_ONLY;
    let write = Capabilities::new(Capabilities::READ | Capabilities::WRITE);
    let key = heap.project_slot(owner_base, 2, entry_base, 0, read).unwrap();
    let first = heap.project_slot(owner_base, 2, entry_base, stride, write).unwrap();
    let second = heap.project_slot(owner_base, 2, entry_base, 3 * stride, write).unwrap();
    heap.write_projected_element(first, Value::from_i64(12)).unwrap();
    heap.write_projected_element(second, Value::from_i64(38)).unwrap();
    assert_eq!(heap.read_projected_element(key).unwrap().as_i64(), 1);
    assert_eq!(heap.read_projected_element(second).unwrap().as_i64(), 38);
    assert!(matches!(heap.write_projected_element(key, Value::from_i64(99)),
        Err(InterpreterError::CapabilityDenied { .. })));

    let same = heap.project_slot(owner_base, 2, entry_base, stride, read).unwrap();
    assert_eq!(heap.read_projected_element(same).unwrap().as_i64(), 12);
    assert!(matches!(heap.read_projected_element(first),
        Err(InterpreterError::CbgrViolation { kind: CbgrViolationKind::UseAfterFree, .. })));
    assert_eq!(heap.read_projected_element(second).unwrap().as_i64(), 38);

    heap.revoke_projections(owner_base);
    for ticket in [same, second, key] {
        assert!(matches!(heap.read_projected_element(ticket),
            Err(InterpreterError::CbgrViolation { kind: CbgrViolationKind::UseAfterFree, .. })));
    }
}

#[test]
fn interior_byte_loans_end_at_the_last_initialized_byte_and_expire_on_retirement() {
    let mut heap = Heap::new();
    for size in [1, 8, 24, 37, 48, 64, 65, 8_193] {
        let raw = List::from(vec![0u8; size]);
        for (object, metadata) in [
            (heap.alloc(TypeId::U8, size).unwrap(), 0),
            (heap.alloc_text(&raw).unwrap(), TEXT_RECORD_SIZE),
            (heap.alloc_byte_literal(&raw).unwrap(), 16),
        ] {
            let first = object.data_ptr().wrapping_add(metadata);
            let last = first.wrapping_add(size - 1);
            assert!(heap.covers_byte_view(first, size));
            assert!(heap.covers_byte_view(last, 1));
            assert!(!heap.covers_byte_view(last, 2));
            assert!(!heap.covers_byte_view(first.wrapping_sub(1), 1));
            assert!(!heap.covers_byte_view(first, usize::MAX));
            // SAFETY: the owner is unique. Neither address is dereferenced after free.
            unsafe { heap.free(object) };
            assert!(!heap.covers_byte_view(first, 1));
            assert!(!heap.covers_byte_view(last, 1));
        }
    }
}

#[test]
fn neighboring_objects_and_page_reuse_do_not_grant_readable_bytes() {
    let mut heap = Heap::new();
    let objects: List<_> = (0..700)
        .map(|_| heap.alloc(TypeId::U8, 64).unwrap())
        .collect();
    let addresses: List<_> = objects
        .iter()
        .map(|o| o.data_ptr().wrapping_add(63))
        .collect();
    for (i, obj) in objects.into_iter().enumerate() {
        let last = addresses[i];
        assert!(heap.covers_byte_view(last, 1));
        assert!(!heap.covers_byte_view(last, 2));
        // SAFETY: each entry owns a distinct allocation and is retired once.
        unsafe { heap.free(obj) };
        assert!(!heap.covers_byte_view(last, 1));
    }
    for n in [64, 65] {
        let unrelated = heap.alloc(TypeId::LIST, n).unwrap();
        assert!(!heap.covers_byte_view(unrelated.data_ptr(), 1));
    }
}

#[test]
fn lookup_hint_never_supplies_membership_or_length() {
    let mut heap = Heap::new();
    let other = Heap::new();
    for len in [0, 8, 63, 64, 65, 72, 392] {
        let mut obj = heap.alloc(TypeId::UNIT, len).unwrap();
        let base = obj.as_ptr().cast::<u8>();
        let data = obj.data_ptr();
        for hint in [0, 8, len, 64, 65, usize::MAX] {
            for address in [base, data] {
                let view = heap.backing_view_for(address, hint);
                assert_eq!(view.owner, Some(base));
                assert_eq!(view.data, data);
                assert_eq!(view.payload_size, Some(len));
                assert_eq!(other.backing_view_for(address, hint).owner, None);
            }
            for address in [base.wrapping_add(8), data.wrapping_add(1), std::ptr::null_mut()] {
                let view = heap.backing_view_for(address, hint);
                assert_eq!(view.owner, None);
                assert_eq!(view.payload_size, None);
                assert_eq!(view.data, address);
            }
        }
        let generation = obj.header().generation;
        // SAFETY: exclusive, unpublished test object. The invalid generation
        // must not grant a data-pointer lookup under either search order.
        unsafe { obj.header_mut().generation = 0 };
        for hint in [8, 392] {
            assert!(heap.get_object(data).is_none());
            assert!(heap.backing_view_for(data, hint).owner.is_none());
        }
        // SAFETY: restore the generation before any lifetime operation.
        unsafe { obj.header_mut().generation = generation };
        // SAFETY: exclusive access to this live test object. No payload
        // access occurs through the forged length. Restore before retirement.
        unsafe { obj.header_mut().size = u32::MAX };
        assert_eq!(heap.backing_view_for(data, 392).payload_size, Some(len));
        // SAFETY: same exclusive object, restoring its original size.
        unsafe { obj.header_mut().size = len as u32 };
        // SAFETY: the sole owner retires it once. Later queries use keys only.
        unsafe { heap.free(obj) };
        for address in [base, data] {
            assert_eq!(heap.backing_view_for(address, 392).owner, None);
        }
    }
}

#[test]
fn data_candidates_cannot_wrap_into_an_occupied_page_tail() {
    let mut heap = Heap::new();
    // Fill a page of 32-byte slots. Subtracting a header from an
    // interior address in slot zero must stop at the page boundary.
    let first = heap.alloc(TypeId::UNIT, 8).unwrap();
    for _ in 1..512 {
        heap.alloc(TypeId::UNIT, 8).unwrap();
    }
    let interior = first.as_ptr().cast::<u8>().wrapping_add(16);
    for hint in [8, 72] {
        assert_eq!(heap.backing_view_for(interior, hint).owner, None);
    }
}

#[test]
fn tracing_raw_backing_does_not_grant_byte_access_or_index_canonical_storage() {
    let mut heap = Heap::new();
    let probe = [0u8; 513];
    for n in [8usize, 9, 513] {
        let canonical = heap.alloc_byte_literal(&probe[..n]).unwrap();
        let mut trace = ByteTrace::default();
        let tail = canonical.data_ptr().wrapping_add(17);
        assert_eq!(
            heap.byte_view_owner(tail, n - 1, &mut trace)
                .unwrap()
                .as_ptr(),
            canonical.as_ptr()
        );
        assert!(trace.starts.is_none());
        for ty in [TypeId::UNIT, TypeId::BYTE_LIST] {
            let owner = heap.alloc(ty, n).unwrap();
            let mut trace = ByteTrace::default();
            let data = owner.data_ptr();
            let tail = data.wrapping_add(1);
            assert_eq!(
                heap.byte_view_owner(data, n, &mut trace).unwrap().as_ptr(),
                owner.as_ptr()
            );
            assert!(trace.starts.is_none());
            assert_eq!(
                heap.byte_view_owner(tail, n - 1, &mut trace)
                    .unwrap()
                    .as_ptr(),
                owner.as_ptr()
            );
            assert_eq!(trace.starts.is_some(), n > 512);
            assert!(!heap.covers_byte_view(data, n));
            assert!(!heap.covers_byte_view(tail, n - 1));
            assert!(heap.byte_view_owner(tail, n, &mut trace).is_none());
            assert!(heap.byte_view_owner(data, usize::MAX, &mut trace).is_none());
            assert!(
                heap.byte_view_owner(owner.as_ptr().cast(), 1, &mut trace)
                    .is_none()
            );
        }
    }
}

#[test]
fn native_header_lookup_attests_the_live_allocation_and_physical_size() {
    let mut heap = Heap::new();
    let foreign = Heap::new();
    for bytes in [0, 16, 4096] {
        let object = heap.alloc(TypeId::UNIT, bytes).unwrap();
        let base = object.as_ptr().cast::<u8>();
        let data = object.data_ptr();
        let view = heap.exact_backing(base).unwrap();
        assert_eq!(view.owner, Some(base));
        assert_eq!(view.data, data);
        assert_eq!(view.payload_size, Some(bytes));
        assert!(foreign.exact_backing(base).is_none());
        assert!(heap.exact_backing(data).is_none());
        assert!(heap.exact_backing(base.wrapping_add(1)).is_none());
        // SAFETY: the fixture owns this occupied allocation, and restores
        // the size before any operation other than checking its extent.
        unsafe {
            for declared in [bytes + 8, bytes / 2] {
                (*object.as_ptr()).size = declared as u32;
                assert_eq!(
                    heap.exact_backing(base).unwrap().payload_size,
                    Some(bytes.min(declared))
                );
            }
            (*object.as_ptr()).size = bytes as u32;
            heap.free(object);
        }
        assert!(heap.exact_backing(base).is_none());
    }
}
