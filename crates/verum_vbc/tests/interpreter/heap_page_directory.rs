//! Exercise the speculative index against the authoritative owner directory.
use super::super::Heap;
use super::{HINTS, Objects, PAGE_BYTES, SizeClass};
use crate::{TypeId, Value};

#[test]
fn failed_initial_backing_reservation_restores_generation_before_an_ordinary_push() {
    use super::OBJECT_HEADER_SIZE;
    let mut heap = Heap::new();
    let descriptor = heap.alloc(TypeId::LIST, 3 * size_of::<Value>()).unwrap();
    let first = heap.generation;
    let before = heap.stats().clone();
    let live = heap.allocated();
    let seed = Value::from_i64(9);
    // Eight words occupy the last small class. Only that page reservation
    // fails. No medium standalone allocation can bypass the injected miss.
    heap.objects.deny_next_page = true;
    assert!(heap.counted_growth(2, 8, seed, None).is_none());
    assert!(!heap.objects.deny_next_page);
    assert_eq!(heap.generation, first);
    assert_eq!(heap.object_count(), 1);
    assert!(heap.contains(descriptor.as_ptr()));
    assert_eq!(heap.allocated(), live);
    let rejected = heap.stats();
    assert_eq!(rejected.total_allocs, before.total_allocs);
    assert_eq!(rejected.total_frees, before.total_frees);
    assert_eq!(rejected.total_bytes, before.total_bytes);
    assert_eq!(rejected.peak_bytes, before.peak_bytes);
    assert_eq!(rejected.elided_allocs, before.elided_allocs);
    assert_eq!(rejected.elided_bytes, before.elided_bytes);

    let original = heap.alloc_array(TypeId::LIST, 2).unwrap();
    assert_eq!(original.generation(), first);
    let (last, capacity) = heap.counted_growth(2, 8, seed, Some(&original)).unwrap();
    assert_eq!(capacity, 8);
    assert_eq!(last.generation(), first + 2);
    // SAFETY: the test owns the original allocation exclusively. No guest
    // or descriptor received its address.
    unsafe { heap.free(original) };
    assert_eq!(heap.object_count(), 2);
    let stats = heap.stats();
    assert_eq!(
        (stats.total_allocs, stats.total_frees, stats.elided_allocs),
        (4, 2, 1)
    );
    assert_eq!(
        stats.total_bytes,
        (4 * OBJECT_HEADER_SIZE + (3 + 2 + 4 + 8) * size_of::<Value>()) as u64
    );
    assert_eq!(
        stats.elided_bytes,
        (OBJECT_HEADER_SIZE + 4 * size_of::<Value>()) as u64
    );
}

#[test]
fn counted_reuse_reinitializes_exact_bits_and_revokes_the_previous_generation() {
    use super::super::ObjectFlags;
    use super::OBJECT_HEADER_SIZE;

    let mut heap = Heap::new();
    let mut retired = None;
    let bytes = |n| OBJECT_HEADER_SIZE + n * size_of::<Value>();
    for (round, (len, seed)) in [
        (8, Value::from_i64(-17)),
        (5, Value::from_f64(-0.0)),
        (7, Value::from_f64(0.0)),
        (6, Value::from_i64(0)),
    ]
    .into_iter()
    .enumerate()
    {
        let next = heap.generation;
        let (backing, cap) = heap.counted_growth(2, len, seed, None).unwrap();
        assert_eq!(cap, 8);
        assert_eq!(backing.generation(), next + 2);
        assert!(backing.header().flags.contains(ObjectFlags::HAS_REFS));
        if let Some((ptr, generation, epoch)) = retired {
            assert_eq!(backing.data_ptr(), ptr);
            assert!(
                heap.resolve_live_ref_owner(ptr, generation, epoch)
                    .is_none()
            );
        }
        assert!(
            heap.resolve_live_ref_owner(backing.data_ptr(), backing.generation(), backing.epoch())
                .is_some()
        );
        let slots = backing.data_slice().chunks_exact(size_of::<Value>());
        assert_eq!(slots.len(), cap);
        for (index, slot) in slots.enumerate() {
            let expected = if index < len { seed.to_bits() } else { 0 };
            assert_eq!(slot, expected.to_ne_bytes());
        }
        let turns = round as u64 + 1;
        let stats = heap.stats();
        assert_eq!(stats.total_allocs, 3 * turns);
        assert_eq!(stats.total_frees, 3 * turns - 1);
        assert_eq!(stats.elided_allocs, 2 * turns);
        assert_eq!(
            stats.total_bytes,
            turns * (bytes(2) + bytes(4) + bytes(8)) as u64
        );
        assert_eq!(stats.peak_bytes, bytes(4) + bytes(8));
        retired = Some((backing.data_ptr(), backing.generation(), backing.epoch()));
        // SAFETY: no guest has seen the backing. The saved address is
        // only used to query the directory, never dereferenced.
        unsafe { heap.free(backing) };
        assert_eq!(heap.allocated(), 0);
    }

    // The ordinary allocation path must not expose the previous seed.
    let cleared = heap.alloc_array(TypeId::UNIT, 8).unwrap();
    assert_eq!(cleared.data_ptr(), retired.unwrap().0);
    assert!(cleared.data_slice().iter().all(|&byte| byte == 0));
}

#[test]
fn oversized_fill_prefix_is_rejected_before_reservation() {
    let mut heap = Heap::new();
    let first = heap.generation;
    assert!(
        heap.alloc_array_prefix(TypeId::UNIT, 1, 2, Value::from_f64(0.0))
            .is_err()
    );
    assert_eq!(heap.generation, first);
    assert_eq!(heap.stats().total_allocs, 0);
    assert_eq!(heap.object_count(), 0);
}

#[test]
fn reservation_rejects_invalid_header_layouts_before_creating_storage() {
    use super::{Layout, MIN_ALIGNMENT, OBJECT_HEADER_SIZE};

    let mut objects = Objects::default();
    for (bytes, alignment) in [
        (OBJECT_HEADER_SIZE - 1, MIN_ALIGNMENT),
        (OBJECT_HEADER_SIZE + 1, 1),
        (OBJECT_HEADER_SIZE + 8, 2 * MIN_ALIGNMENT),
    ] {
        assert!(
            objects
                .reserve(Layout::from_size_align(bytes, alignment).unwrap())
                .is_none()
        );
    }
    assert!(objects.pages.is_empty());
    assert!(objects.standalone.is_empty());
    assert_eq!(objects.len(), 0);
}

#[test]
fn exact_membership_and_byte_extent_agree_on_owners_but_not_interiors() {
    use super::OBJECT_HEADER_SIZE;

    let mut heap = Heap::new();
    for size in [0, 1, 8, 16, 64, 65, 72, 128, 256, 257, 512, 513] {
        let object = heap.alloc(TypeId::U8, size).unwrap();
        let base = object.as_ptr().cast::<u8>();
        let data = object.data_ptr();
        // Cover every residue class, including aligned payload interiors.
        for offset in 0..(OBJECT_HEADER_SIZE + size.max(1)) {
            let p = base.wrapping_add(offset);
            let member = heap
                .objects
                .iter()
                .find(|owner| owner.as_ptr().cast::<u8>() == p);
            assert_eq!(heap.objects.get(p.cast()), member);
            assert_eq!(heap.contains(p.cast()), offset == 0);
            let expected = (offset == 0 || p == data).then_some((base, size));
            for requested in [0, usize::MAX] {
                let found = heap.objects.backing(p.addr(), requested);
                assert_eq!(
                    found.map(|(ptr, bytes)| (ptr.as_ptr().cast::<u8>(), bytes)),
                    expected
                );
            }
            if offset >= OBJECT_HEADER_SIZE {
                let remaining = size - (offset - OBJECT_HEADER_SIZE);
                assert!(heap.covers_byte_view(p, remaining));
                assert!(!heap.covers_byte_view(p, remaining + 1));
            } else {
                assert!(!heap.covers_byte_view(p, 1));
            }
        }
        // SAFETY: no other handles are live. Only query the retired addresses.
        unsafe { heap.free(object) };
        assert!(!heap.contains(base.cast()));
        assert!(heap.objects.backing(data.addr(), size).is_none());
        assert!(!heap.covers_byte_view(data, 1));
    }
}

#[test]
fn full_page_key_and_bitmap_are_required_even_on_a_warm_line() {
    let mut heap = Heap::new();
    let first = heap.alloc(TypeId::U64, 8).unwrap();
    let second = heap.alloc(TypeId::U64, 16).unwrap();
    let other = heap.alloc(TypeId::BYTE_LIST, 71).unwrap();
    let p = first.as_ptr();
    let q = second.as_ptr();
    let key = p.addr() / PAGE_BYTES;
    let line = Objects::line(key);
    let objects = &mut heap.objects;
    objects.remember(key, 0);
    assert_eq!(objects.hints[line], 1);
    assert_eq!(objects.get(p).unwrap().as_ptr(), p);
    assert!(objects.get(first.data_ptr().cast()).is_none());
    assert!(objects.get(objects.pages[0].pointer(1).as_ptr()).is_none());

    // The wrong page has a live object at the same offset. The input
    // address must never be accepted as a member of that page.
    for candidate in [2, u32::MAX, 0] {
        objects.hints[line] = candidate;
        assert_eq!(objects.get(p).unwrap().as_ptr(), p);
        assert_eq!(objects.get(q).unwrap().as_ptr(), q);
        assert!(objects.get(objects.pages[0].pointer(1).as_ptr()).is_none());
    }
    let outside = other.as_ptr();
    objects.remember(outside.addr() / PAGE_BYTES, 0);
    assert_eq!(objects.get(outside).unwrap().as_ptr(), outside);
    assert!(objects.get(other.data_ptr().cast()).is_none());
    let mut foreign = Heap::new();
    foreign.alloc(TypeId::U64, 8).unwrap();
    foreign.objects.remember(key, 0);
    assert!(!foreign.contains(p));
}

#[test]
fn real_collisions_preserve_exact_owners_and_padding_rejection() {
    let mut heap = Heap::new();
    // More pages than lines force a collision independent of virtual layout.
    let payload = 64;
    let stride = super::OBJECT_HEADER_SIZE + payload;
    for _ in 0..=HINTS * (PAGE_BYTES / stride) {
        heap.alloc(TypeId::BYTE_LIST, payload).unwrap();
    }
    let objects = &heap.objects;
    assert_eq!(objects.pages.len(), HINTS + 1);
    let mut collisions = 0;
    for (index, page) in objects.pages.iter().enumerate() {
        let base = page.pointer(0).as_ptr();
        let key = base.addr() / PAGE_BYTES;
        let hint = objects.hints[Objects::line(key)] as usize;
        assert_ne!(hint, 0);
        if hint != index + 1 {
            collisions += 1;
        }
        assert_eq!(objects.page_index(base.addr()), Some(index));
        assert_eq!(objects.get(base).unwrap().as_ptr(), base);
        let padding = page.capacity() * stride;
        assert!(padding < PAGE_BYTES);
        assert!(
            objects
                .get(base.cast::<u8>().wrapping_add(padding).cast())
                .is_none()
        );
    }
    assert!(collisions > 0);
}

#[test]
fn swapping_page_metadata_repairs_the_hint_without_moving_the_live_object() {
    let mut heap = Heap::new();
    heap.objects.add_page(SizeClass::for_size(8).unwrap(), false).unwrap();
    heap.objects.add_page(SizeClass::for_size(8).unwrap(), false).unwrap();
    let removed = heap.objects.pages[0].pointer(0).as_ptr();
    let live = heap.alloc(TypeId::U64, 16).unwrap();
    let ptr = live.as_ptr();
    let key = ptr.addr() / PAGE_BYTES;
    let line = Objects::line(key);
    assert_eq!(heap.objects.hints[line], 3);
    heap.objects.remove_empty(0);
    assert_eq!(heap.objects.hints[line], 1);
    assert_eq!(heap.objects.index.get(&key), Some(&0));
    assert_eq!(heap.objects.get(ptr).unwrap().as_ptr(), ptr);
    assert!(!heap.contains(removed));
    assert!(heap.contains(live.as_ptr()));
}

#[test]
fn independent_projection_directories_revoke_only_the_requested_owner() {
    let mut heap = Heap::new();
    let mut slots = [Value::unit(); 2];
    let width = size_of::<Value>();
    let a = slots.as_mut_ptr().addr();
    let b = a + width;
    heap.export_value_array(a, a, width);
    assert!(heap.has_projections(a));
    assert!(heap.is_exposed_value_field(a));
    heap.revoke_projections(a);
    assert!(!heap.has_projections(a));
    assert!(!heap.is_exposed_value_field(a));
    heap.expose_raw_field(a, width, 0).unwrap();
    heap.export_value_array(b, b, width);
    assert!(heap.has_projections(a));
    assert!(heap.has_projections(b));
    assert!(heap.is_exposed_value_field(a));
    assert!(heap.is_exposed_value_field(b));
    heap.revoke_projections(b);
    assert!(heap.has_projections(a));
    assert!(!heap.has_projections(b));
    assert!(heap.is_exposed_value_field(a));
    assert!(!heap.is_exposed_value_field(b));
    heap.revoke_projections(a);
    assert!(!heap.is_exposed_value_field(a));
    heap.revoke_projections(a);
}

#[test]
fn a_relocated_full_page_reopens_its_slot_without_reviving_the_old_owner() {
    use super::super::OwnedPayload;
    use crate::TypeRef;

    let mut heap = Heap::new();
    // Keep an empty sibling when removing the first page. Force a real
    // collision among fully populated pages, independent of their addresses.
    heap.objects
        .add_page(SizeClass::for_size(16).unwrap(), false)
        .unwrap();
    heap.objects
        .add_page(SizeClass::for_size(16).unwrap(), false)
        .unwrap();
    let per_page = PAGE_BYTES / (super::OBJECT_HEADER_SIZE + 64);
    for _ in 0..(HINTS + 1) * per_page {
        heap.alloc(TypeId::BYTE_LIST, 64).unwrap();
    }
    let displaced = heap
        .objects
        .pages
        .iter()
        .enumerate()
        .skip(2)
        .find_map(|(i, page)| {
            let p = page.pointer(0).as_ptr();
            let line = Objects::line(p.addr() / PAGE_BYTES);
            (heap.objects.hints[line] as usize != i + 1).then_some(p)
        })
        .expect("more live pages than lines");
    assert!(heap.contains(displaced));

    // A packet lets the real consuming operation retire the first slot.
    let ticket = heap
        .alloc_owned_packet(OwnedPayload {
            value: Value::from_i64(73),
            declaration: TypeRef::Concrete(TypeId::I64),
        })
        .unwrap();
    let last = heap.objects.pages.len() - 1;
    let capacity = heap.objects.pages[last].capacity();
    for _ in 1..capacity {
        heap.alloc(TypeId::U64, 8).unwrap();
    }
    let ptr = heap.objects.pages[last].pointer(0).as_ptr();
    let data = ptr.cast::<u8>().wrapping_add(super::OBJECT_HEADER_SIZE);
    let (generation, epoch) = {
        let old = heap.get_object(data).unwrap();
        (old.generation(), old.epoch())
    };
    assert_eq!(heap.objects.pages[last].count, capacity);
    heap.objects.remove_empty(0);
    assert_eq!(heap.objects.page_index(ptr.addr()), Some(0));
    assert_eq!(heap.objects.pages[0].count, capacity);
    assert!(heap.objects.available[1].is_empty());
    assert_eq!(
        heap.take_owned_packet(ticket).unwrap().value.try_as_i64(),
        Some(73)
    );
    assert!(!heap.contains(ptr));
    assert_eq!(heap.objects.available[1].last(), Some(&0));

    heap.advance_epoch();
    let fresh = heap.alloc(TypeId::U64, 8).unwrap();
    assert_eq!(fresh.as_ptr(), ptr);
    assert!(heap.objects.available[1].is_empty());
    assert!(heap.contains(displaced));
    assert!(heap.borrow_owned_packet(ticket).is_err());
    assert_ne!(fresh.generation(), generation);
    assert_ne!(fresh.epoch(), epoch);
    assert!(
        heap.validate_reference(&fresh, generation, fresh.epoch())
            .is_err()
    );
    assert!(
        heap.validate_reference(&fresh, fresh.generation(), epoch)
            .is_err()
    );
    heap.validate_reference(&fresh, fresh.generation(), fresh.epoch())
        .unwrap();
}

#[test]
fn only_exact_dense_classes_can_share_a_page() {
    let expected_classes = [
        0usize, 8, 16, 24, 32, 40, 48, 56, 64,
        80, 96, 112, 128,
        160, 192, 224, 256,
        320, 384, 448, 512,
    ];
    assert_eq!(expected_classes.len(), super::CLASSES);
    for size in 0..=super::PAGED_MAX * 2 {
        let class = SizeClass::for_size(size);
        assert_eq!(class.is_some(), size <= super::PAGED_MAX, "{size}");
        if let Some(class) = class {
            let expected_idx = expected_classes.partition_point(|&cap| cap < size);
            let expected_bytes = expected_classes[expected_idx];
            assert_eq!(class.bytes(), expected_bytes, "{size}");
            assert_eq!(class.index(), expected_idx, "{size}");
            assert!(expected_bytes - size <= super::MAX_CLASS_SLACK, "{size}");
        }
    }
    assert!(SizeClass::for_size(usize::MAX).is_none());
}

#[test]
fn backing_pages_return_full_slots_preserving_extent_and_generation() {
    use verum_common::List;
    for size in [128, 256, 512] {
        let mut heap = Heap::new();
        let stride = super::OBJECT_HEADER_SIZE + size;
        let capacity = PAGE_BYTES / stride;
        let early = heap.alloc(TypeId::U8, size).unwrap();
        for _ in 1..capacity {
            let temporary = heap.alloc(TypeId::U8, size).unwrap();
            // SAFETY: each short-lived object has one owner.
            unsafe { heap.free(temporary) };
        }
        assert!(heap.objects.pages.is_empty());
        let aborted = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = heap.alloc_with_init(TypeId::U8, size, |bytes| {
                bytes.fill(0xff);
                panic!("interrupted medium allocation");
            });
        }));
        assert!(aborted.is_err());
        assert_eq!(heap.object_count(), 1);
        assert_eq!(heap.allocated(), stride);
        assert_eq!(heap.objects.pages.len(), 1);
        assert_eq!(heap.objects.pages[0].count, 0);
        let mut live = List::new();
        for _ in 0..2 * capacity + 1 {
            live.push(heap.alloc(TypeId::U8, size).unwrap());
        }
        assert!(live[0].data_slice().iter().all(|&byte| byte == 0));
        assert_eq!(heap.objects.pages.len(), 3);
        assert_eq!(heap.objects.standalone.len(), 1);
        assert!(heap.contains(early.as_ptr()));
        assert!(heap.covers_byte_view(early.data_ptr(), size));
        assert_eq!(
            heap.backing_view_for(early.data_ptr(), size).payload_size,
            Some(size)
        );
        // SAFETY: early is the only owner of the retained warm-up allocation.
        unsafe { heap.free(early) };
        assert!(heap.objects.standalone.is_empty());
        assert_eq!(heap.objects.iter().count(), live.len());
        assert_eq!(heap.allocated(), live.len() * stride);
        for page in &heap.objects.pages {
            assert_eq!(page.capacity(), capacity);
            let tail = page
                .pointer(0)
                .as_ptr()
                .cast::<u8>()
                .wrapping_add(capacity * stride);
            assert!(!heap.contains(tail.cast()));
        }
        let mut owner = live.swap_remove(capacity - 1);
        let base = owner.as_ptr();
        let data = owner.data_ptr();
        let old = (owner.generation(), owner.epoch());
        // The physical bound remains allocator-owned even when the logical
        // view is shortened. Never extend it beyond initialized bytes.
        // SAFETY: this live U8 object has no aliases or drop requirements.
        unsafe { owner.header_mut().size = 5 };
        for ptr in [base.cast::<u8>(), data] {
            for hint in [0, size, usize::MAX] {
                assert_eq!(heap.backing_view_for(ptr, hint).payload_size, Some(5));
                assert_eq!(heap.objects.backing(ptr.addr(), hint).unwrap().1, size);
            }
        }
        assert!(heap.covers_byte_view(data.wrapping_add(1), 4));
        assert!(!heap.covers_byte_view(data, 6));
        // SAFETY: restore the original extent of the same live owner.
        unsafe { owner.header_mut().size = size as u32 };
        assert!(heap.covers_byte_view(data, size));
        assert!(!heap.covers_byte_view(data, size + 1));
        // SAFETY: the sole owner is retired, the stale address is only compared.
        unsafe { heap.free(owner) };
        assert_eq!(heap.allocated(), live.len() * stride);
        assert!(!heap.contains(base));
        assert!(heap.get_object(data).is_none());
        let fresh = heap.alloc(TypeId::U8, size).unwrap();
        assert_eq!(fresh.as_ptr(), base);
        assert!(heap.validate_reference(&fresh, old.0, old.1).is_err());
        live.push(fresh);
        for object in live {
            assert!(heap.contains(object.as_ptr()));
            // SAFETY: each allocation has exactly one handle in this list.
            unsafe { heap.free(object) };
        }
        assert_eq!(heap.allocated(), 0);
        assert_eq!(heap.object_count(), 0);
        assert_eq!(heap.stats().total_allocs, heap.stats().total_frees);
        assert_eq!(heap.objects.pages.len(), 1);
    }
}

#[test]
fn exhausted_page_storage_preserves_exact_single_allocation_and_future_promotion() {
    for size in [128, 256, 512] {
        let mut heap = Heap::new();
        let stride = super::OBJECT_HEADER_SIZE + size;
        for _ in 0..PAGE_BYTES / stride {
            let cold = heap.alloc(TypeId::U8, size).unwrap();
            // SAFETY: sole live handle to this warm-up allocation.
            unsafe { heap.free(cold) };
        }
        let allocs = heap.stats().total_allocs;
        heap.objects.deny_next_page = true;
        let single = heap.alloc(TypeId::U8, size).unwrap();
        assert!(heap.objects.pages.is_empty());
        assert_eq!(heap.objects.standalone.len(), 1);
        assert_eq!(heap.stats().total_allocs, allocs + 1);
        let paged = heap.alloc(TypeId::U8, size).unwrap();
        assert_eq!(heap.objects.pages.len(), 1);
        assert_eq!(heap.allocated(), 2 * stride);
        assert_eq!(heap.object_count(), 2);
        for object in [single, paged] {
            assert!(heap.contains(object.as_ptr()));
            assert!(heap.covers_byte_view(object.data_ptr().wrapping_add(1), size - 1));
            assert!(!heap.covers_byte_view(object.data_ptr().wrapping_add(1), size));
            // SAFETY: exactly one handle for each independently issued object.
            unsafe { heap.free(object) };
        }
        assert_eq!(heap.stats().total_allocs, heap.stats().total_frees);
        assert_eq!(heap.allocated(), 0);
    }
}

#[cfg(feature = "heap_census")]
#[test]
fn mixed_backing_census_preserves_exact_slot_identity_on_swap_and_clear() {
    use verum_common::List;

    let mut heap = Heap::new();
    let mut grouped = List::new();
    let mut expected_bytes = 0;
    let mut expected_slots = 0;
    for size in [128, 256, 512] {
        let stride = super::OBJECT_HEADER_SIZE + size;
        let capacity = PAGE_BYTES / stride;
        // One page worth in the standalone warm-up, two full pages, and
        // one spare live slot on a third page to force index repair.
        let mut handles = List::new();
        for _ in 0..3 * capacity + 1 {
            handles.push(heap.alloc(TypeId::U8, size).unwrap());
            expected_bytes += stride;
        }
        grouped.push((handles, capacity, stride));
        expected_slots += 3 * capacity;
    }
    let census = heap.census();
    assert!(census.complete);
    assert_eq!(census.live_bytes, expected_bytes);
    assert_eq!(heap.objects.issue_slots, expected_slots);
    assert_eq!(heap.objects.issued().count(), census.live_objects);
    for (handles, capacity, stride) in &mut grouped {
        let capacity = *capacity;
        for object in handles.drain(capacity..2 * capacity) {
            // SAFETY: only this loop has access to each removed owner.
            unsafe { heap.free(object) };
            expected_bytes -= *stride;
        }
        expected_slots -= capacity;
        let census = heap.census();
        assert!(census.complete);
        assert_eq!(census.live_bytes, expected_bytes);
        assert_eq!(heap.objects.issue_slots, expected_slots);
        assert_eq!(heap.objects.issued().count(), census.live_objects);
        for object in &*handles {
            assert!(heap.contains(object.as_ptr()));
        }
    }
    drop(grouped);
    // SAFETY: the last outstanding guest handles were discarded above.
    unsafe { heap.clear() };
    let census = heap.census();
    assert!(census.complete);
    assert_eq!(census.live_bytes, 0);
    assert_eq!(census.live_objects, 0);
    assert_eq!(heap.objects.issue_slots, 0);
    assert_eq!(heap.objects.issued().count(), 0);
}

#[test]
fn sparse_medium_owners_have_a_page_budget_and_reuse_vacancies() {
    use super::{MEDIUM_CLASSES, MEDIUM_PAGE_LIMIT, OBJECT_HEADER_SIZE};
    use verum_common::List;

    let mut heap = Heap::new();
    let limit = usize::from(MEDIUM_PAGE_LIMIT);
    let mut survivors = List::new();
    let medium_sizes = [80usize, 96, 112, 128, 160, 192, 224, 256, 320, 384, 448, 512];
    assert_eq!(medium_sizes.len(), MEDIUM_CLASSES);
    for (index, size) in medium_sizes.into_iter().enumerate() {
        let capacity = PAGE_BYTES / (OBJECT_HEADER_SIZE + size);
        for _ in 0..capacity {
            let warm = heap.alloc(TypeId::U8, size).unwrap();
            // SAFETY: warm has no other owner.
            unsafe { heap.free(warm) };
        }
        let mut page_owners = List::new();
        for _ in 0..capacity * limit {
            page_owners.push(heap.alloc(TypeId::U8, size).unwrap());
        }
        assert_eq!(heap.objects.medium_pages[index], MEDIUM_PAGE_LIMIT);
        let overflow = heap.alloc(TypeId::U8, size).unwrap();
        assert_eq!(heap.objects.standalone.len(), 1);
        assert!(heap.covers_byte_view(overflow.data_ptr(), size));
        assert!(!heap.covers_byte_view(overflow.data_ptr(), size + 1));
        let last = page_owners.pop().unwrap();
        let addr = last.as_ptr();
        // SAFETY: last was removed from the list. Keep only its address.
        unsafe { heap.free(last) };
        let reused = heap.alloc(TypeId::U8, size).unwrap();
        assert_eq!(reused.as_ptr(), addr);
        assert!(heap.contains(overflow.as_ptr()));
        page_owners.push(reused);
        // SAFETY: overflow has independent storage and no aliases.
        unsafe { heap.free(overflow) };
        for (i, object) in page_owners.into_iter().enumerate() {
            if i % capacity == 0 {
                survivors.push(object);
            } else {
                // SAFETY: the object was moved out of its sole owner.
                unsafe { heap.free(object) };
            }
        }
    }
    assert_eq!(heap.objects.pages.len(), MEDIUM_CLASSES * limit);
    assert_eq!(heap.object_count(), survivors.len());
    for object in survivors {
        assert!(heap.contains(object.as_ptr()));
        // SAFETY: survivors exclusively owns the retained handles.
        unsafe { heap.free(object) };
    }
    assert_eq!(heap.objects.medium_pages, [1; MEDIUM_CLASSES]);
    assert_eq!(heap.object_count(), 0);
    assert!(heap.objects.standalone.is_empty());
}

#[test]
fn split_fragments_share_pages_without_sharing_bounds_or_authority() {
    use super::{super::TEXT_RECORD_SIZE, FRAGMENT_MIN_FIELDS, OBJECT_HEADER_SIZE};
    use crate::value::Capabilities;
    use verum_common::List;

    // Exercise a medium unaligned split field (> SMALL_MAX, <= FRAGMENT_MAX)
    // so fragment overflow pages, rounded class stride, and exact per-slot
    // extents are all verified together.
    let mut heap = Heap::new();
    let fields = FRAGMENT_MIN_FIELDS;
    let mut bytes = [b'a'; 73];
    bytes[5] = 0;
    bytes[6] = 0xff;
    let size = TEXT_RECORD_SIZE + bytes.len(); // 97 -> rounded class 112 (slack 15)
    let class = SizeClass::for_size(size).unwrap();
    assert_eq!(class.bytes(), 112);
    let charge = OBJECT_HEADER_SIZE + size;
    let stride = class.stride();
    let per_page = PAGE_BYTES / stride;
    let warm = (PAGE_BYTES / 4).div_ceil(charge);
    let total = warm + per_page + 1;
    let mut live = List::new();
    for _ in 0..total {
        live.push(heap.alloc_split_text(&bytes, fields).unwrap());
    }
    assert_eq!(heap.objects.fragment_pages, 2);
    assert_eq!(heap.objects.standalone.len(), warm);
    assert_eq!(heap.stats().total_allocs, total as u64);
    assert_eq!(heap.allocated(), total * charge);
    let base = live[warm].as_ptr();
    let neighbor = live[warm + 1].as_ptr();
    assert_eq!(neighbor.addr() - base.addr(), stride);
    let old = (live[warm].generation(), live[warm].epoch());
    let loan = heap
        .project_object_field(base.addr(), 0, Capabilities::READ_ONLY)
        .unwrap();
    let other = heap
        .project_object_field(neighbor.addr(), 0, Capabilities::READ_ONLY)
        .unwrap();
    let data = live[warm].data_ptr();
    let text = data.wrapping_add(TEXT_RECORD_SIZE);
    // A forged header must never expose any rounding or alignment slack.
    // SAFETY: exclusively change the size word of this live test object.
    unsafe { live[warm].header_mut().size = class.bytes() as u32 };
    assert_eq!(
        heap.backing_view_for(data, usize::MAX).payload_size,
        Some(size)
    );
    assert!(heap.covers_byte_view(text, bytes.len()));
    assert!(!heap.covers_byte_view(text, bytes.len() + 1));
    for off in charge..stride {
        let tail = base.cast::<u8>().wrapping_add(off);
        assert!(!heap.contains(tail.cast()));
        assert!(heap.objects.backing(tail.addr(), 0).is_none());
        assert!(!heap.covers_byte_view(tail, 1));
    }
    // SAFETY: restore the only changed word before transferring ownership.
    unsafe { live[warm].header_mut().size = size as u32 };
    let retired = live.remove(warm);
    // SAFETY: both loans are opaque tickets, neither is dereferenced here.
    unsafe { heap.free(retired) };
    assert!(heap.thin_ref(loan).is_err());
    assert!(heap.thin_ref(other).is_ok());
    assert_eq!(heap.allocated(), (total - 1) * charge);

    // Replace with a DIFFERENT length (77 bytes -> size 101, same 112B class)
    // to prove per-slot slack updates independently on slot reuse.
    let rep_bytes = [b'9'; 77];
    let rep_size = TEXT_RECORD_SIZE + rep_bytes.len();
    let rep_charge = OBJECT_HEADER_SIZE + rep_size;
    let replacement = heap.alloc_split_text(&rep_bytes, fields).unwrap();
    assert_eq!(replacement.as_ptr(), base);
    assert!(heap.validate_reference(&replacement, old.0, old.1).is_err());
    assert!(heap.thin_ref(loan).is_err());
    assert!(heap.thin_ref(other).is_ok());
    assert_eq!(&replacement.data_slice()[TEXT_RECORD_SIZE..], &rep_bytes);
    assert_eq!(&live[warm].data_slice()[TEXT_RECORD_SIZE..], &bytes);
    assert_eq!(
        heap.backing_view_for(replacement.data_ptr(), usize::MAX).payload_size,
        Some(rep_size)
    );
    assert_eq!(
        heap.backing_view_for(live[warm].data_ptr(), usize::MAX).payload_size,
        Some(size)
    );
    // SAFETY: every handle is removed once. Removing the first page
    // relocates metadata for the live slot on the second page.
    unsafe { heap.free(replacement) };
    for owner in live.drain(warm..warm + per_page - 1) {
        // SAFETY: drain transfers the remaining first-page owners exclusively.
        unsafe { heap.free(owner) };
    }
    assert!(heap.thin_ref(other).is_err());
    assert_eq!(heap.objects.fragment_pages, 1);
    assert!(heap.contains(live[warm].as_ptr()));
    assert_eq!(heap.allocated(), (warm + 1) * charge);
    #[cfg(feature = "heap_census")]
    {
        let c = heap.census();
        assert!(c.complete);
        assert_eq!(
            (c.live_objects, c.live_bytes),
            (warm + 1, (warm + 1) * charge)
        );
    }
    for owner in live {
        // SAFETY: only these remaining owners are live.
        unsafe { heap.free(owner) };
    }
    assert_eq!(heap.objects.fragment_pages, 0);
    assert_eq!(heap.allocated(), 0);
    assert_eq!(heap.stats().total_allocs, heap.stats().total_frees);
    assert_eq!(heap.stats().total_bytes, (total * charge + rep_charge) as u64);
    #[cfg(feature = "heap_census")]
    assert!(heap.census().complete);
}

#[test]
fn fragment_policy_never_changes_ordinary_or_transient_slot_selection() {
    use super::{
        super::TEXT_RECORD_SIZE, FRAGMENT_MIN_FIELDS, OBJECT_HEADER_SIZE,
    };

    // Medium unaligned text (> SMALL_MAX) stays warm-gated for fragment pages,
    // falls back to standalone when page creation is denied, and releases
    // fragment pages immediately when empty while never perturbing transient_text
    // on a cold/empty fragment page.
    let mut heap = Heap::new();
    let bytes = [b'u'; 73]; // size = 97 -> medium class 112
    let size = TEXT_RECORD_SIZE + bytes.len();
    let class = SizeClass::for_size(size).unwrap();
    let fields = FRAGMENT_MIN_FIELDS;
    let charge = OBJECT_HEADER_SIZE + size;
    let warm = (PAGE_BYTES / 4).div_ceil(charge);
    for _ in 0..warm {
        let small = heap.alloc_split_text(&bytes, fields - 1).unwrap();
        let ordinary = heap.alloc_text(&bytes).unwrap();
        // SAFETY: both test allocations are distinct and exclusive.
        unsafe {
            heap.free(small);
            heap.free(ordinary);
        }
    }
    assert_eq!(heap.objects.fragment_pages, 0);
    for _ in 0..warm {
        let prior = heap.alloc_split_text(&bytes, fields).unwrap();
        // SAFETY: one fresh standalone warm-up extent.
        unsafe { heap.free(prior) };
    }
    heap.objects.deny_next_page = true;
    let fallback = heap.alloc_split_text(&bytes, fields).unwrap();
    assert!(!heap.objects.deny_next_page);
    assert_eq!(heap.objects.standalone.len(), 1);
    assert_eq!(heap.objects.fragment_pages, 0);
    let first = heap.alloc_split_text(&bytes, fields).unwrap();
    assert_eq!(heap.objects.fragment_pages, 1);
    // While `first` pins the fragment page (count == 1), a declined transient
    // probe must leave generation and next vacancy untouched.
    let ordinal = heap.generation;
    assert!(heap.transient_text(bytes.len(), |_| false).is_none());
    assert_eq!(heap.generation, ordinal);
    let second = heap.alloc_split_text(&bytes, fields).unwrap();
    let stride = class.stride();
    assert_eq!(second.as_ptr().addr(), first.as_ptr().addr() + stride);
    assert_eq!(second.generation(), ordinal);
    assert_eq!(heap.allocated(), 3 * charge);
    for owner in [fallback, first, second] {
        // SAFETY: the test still owns one live handle per object.
        unsafe { heap.free(owner) };
    }
    assert_eq!(heap.allocated(), 0);
    assert_eq!(heap.objects.fragment_pages, 0);
    assert!(heap.objects.pages.is_empty());
}

#[test]
fn split_fragment_limit_reuses_slots_and_releases_every_page_except_the_survivor() {
    use super::{
        super::TEXT_RECORD_SIZE, FRAGMENT_MIN_FIELDS, FRAGMENT_PAGE_LIMIT,
        OBJECT_HEADER_SIZE,
    };
    use crate::value::Capabilities;
    use verum_common::List;

    // Three distinct medium rounded classes:
    //   len 91  -> size 115 -> class 128 (stride 152, capacity 107)
    //   len 155 -> size 179 -> class 192 (stride 216, capacity 75)
    //   len 203 -> size 227 -> class 256 (stride 280, capacity 58)
    // `last = 511`, `511 % 3 == 1` -> uses class 192 (capacity 75 > 64 ->
    // survivor occupies bitmap word 1!).
    let lengths = [91usize, 155, 203];
    let bytes = [b'x'; 203];
    let charge = |len: usize| OBJECT_HEADER_SIZE + TEXT_RECORD_SIZE + len;
    let class_of = |len: usize| SizeClass::for_size(TEXT_RECORD_SIZE + len).unwrap();
    let mut heap = Heap::new();
    let mut pages = List::new();
    let mut overflow = List::new();
    let mut live_bytes = 0usize;
    for len in lengths {
        for _ in 0..(PAGE_BYTES / 4).div_ceil(charge(len)) {
            let field = heap
                .alloc_split_text(&bytes[..len], FRAGMENT_MIN_FIELDS)
                .unwrap();
            // SAFETY: discard this unique warm-up owner immediately.
            unsafe { heap.free(field) };
        }
    }

    for index in 0..FRAGMENT_PAGE_LIMIT {
        let len = lengths[index % lengths.len()];
        let capacity = PAGE_BYTES / class_of(len).stride();
        let mut fields = List::with_capacity(capacity);
        for _ in 0..capacity {
            fields.push(
                heap.alloc_split_text(&bytes[..len], FRAGMENT_MIN_FIELDS)
                    .unwrap(),
            );
        }
        live_bytes += capacity * charge(len);
        let page = &heap.objects.pages[index];
        assert_eq!(page.count, capacity);
        for (i, &word) in page.live.iter().enumerate() {
            let used = capacity.saturating_sub(i * 64).min(64);
            assert_eq!(word, u64::MAX.checked_shr((64 - used) as u32).unwrap_or(0));
        }
        pages.push(fields);
    }
    assert_eq!(heap.objects.fragment_pages, FRAGMENT_PAGE_LIMIT);
    assert_eq!(heap.objects.pages.len() * PAGE_BYTES, 8 * 1024 * 1024);
    assert!(heap.objects.standalone.is_empty());
    for len in lengths {
        for _ in 0..128 {
            let field = heap
                .alloc_split_text(&bytes[..len], FRAGMENT_MIN_FIELDS)
                .unwrap();
            assert_eq!(heap.objects.page_index(field.as_ptr().addr()), None);
            assert!(heap.objects.standalone.contains_key(&field.as_ptr().addr()));
            live_bytes += charge(len);
            overflow.push(field);
        }
    }
    assert_eq!(heap.allocated(), live_bytes);
    assert_eq!(heap.objects.standalone.len(), overflow.len());
    assert_eq!(heap.objects.fragment_pages, FRAGMENT_PAGE_LIMIT);

    // Refill the only vacancy at the global limit before opening all pages.
    let last = FRAGMENT_PAGE_LIMIT - 1;
    let len = lengths[last % lengths.len()];
    let expected_slot = PAGE_BYTES / class_of(len).stride() - 1;
    assert!(expected_slot >= 64);
    let retired = pages[last].pop().unwrap();
    let address = retired.as_ptr().addr();
    let old = (retired.generation(), retired.epoch());
    // SAFETY: the removed slot is uniquely owned by retired.
    unsafe { heap.free(retired) };
    let kept = heap
        .alloc_split_text(&bytes[..len], FRAGMENT_MIN_FIELDS)
        .unwrap();
    assert_eq!(kept.as_ptr().addr(), address);
    assert!(heap.validate_reference(&kept, old.0, old.1).is_err());
    let loan = heap
        .project_object_field(address, 0, Capabilities::READ_ONLY)
        .unwrap();
    let number = address / PAGE_BYTES;
    assert_eq!(heap.objects.hints[Objects::line(number)] as usize, last + 1);
    for fields in &mut pages {
        // SAFETY: pop removes each uniquely owned last field from this page.
        unsafe { heap.free(fields.pop().unwrap()) };
    }
    // Empty the first page first. Both the page and availability directories
    // must repair moved indices without disturbing the last page's hint.
    for fields in pages {
        for field in fields {
            // SAFETY: all remaining owners except kept are consumed once.
            unsafe { heap.free(field) };
        }
    }
    assert_eq!(heap.objects.fragment_pages, 1);
    assert_eq!(heap.objects.pages.len(), 1);
    assert_eq!(heap.objects.hints[Objects::line(number)], 1);
    assert_eq!(heap.objects.index.get(&number), Some(&0));
    let page = &heap.objects.pages[0];
    assert_eq!(page.count, 1);
    assert_eq!(page.locate(address), Some(expected_slot));
    assert_eq!(page.live[expected_slot / 64], 1u64 << (expected_slot % 64));
    assert_eq!(page.iter().count(), 1);
    assert_eq!(heap.objects.available[page.class.index()].as_slice(), &[0]);
    assert!(heap.thin_ref(loan).is_ok());
    assert_eq!(&kept.data_slice()[TEXT_RECORD_SIZE..], &bytes[..len]);

    // Returning pages must restore capacity independently of live spillovers.
    let fresh = heap.alloc_split_text(&bytes, FRAGMENT_MIN_FIELDS).unwrap();
    assert_eq!(heap.objects.fragment_pages, 2);
    assert_eq!(heap.objects.page_index(fresh.as_ptr().addr()), Some(1));
    // SAFETY: fresh is the unique field on this newly acquired page.
    unsafe { heap.free(fresh) };
    for field in overflow {
        assert!(heap.contains(field.as_ptr()));
        // SAFETY: these are the mutually disjoint standalone owners.
        unsafe { heap.free(field) };
    }
    assert!(heap.objects.byte_ends.is_empty());
    assert_eq!(heap.allocated(), charge(len));
    assert_eq!(heap.object_count(), 1);
    assert!(heap.thin_ref(loan).is_ok());
    // SAFETY: the sole surviving owner is retired with no active readers.
    unsafe { heap.free(kept) };
    assert!(heap.thin_ref(loan).is_err());
    assert!(heap.objects.pages.is_empty());
    assert!(heap.objects.index.is_empty());
    assert_eq!(heap.objects.hints, [0; HINTS]);
    assert_eq!(heap.objects.fragment_pages, 0);
    assert_eq!(heap.allocated(), 0);
    assert_eq!(heap.object_count(), 0);
    assert_eq!(heap.stats().total_allocs, heap.stats().total_frees);
    #[cfg(feature = "heap_census")]
    {
        assert_eq!(heap.objects.issue_slots, 0);
        assert!(heap.census().complete);
    }
}

#[test]
fn private_slots_follow_rounded_classes_across_sparse_bitmap_words() {
    let mut heap = Heap::new();
    heap.alloc(TypeId::U64, 8).unwrap();
    for _ in 0..63 {
        heap.alloc(TypeId::U64, 24).unwrap();
    }
    let first = heap.alloc(TypeId::U64, 24).unwrap();
    for _ in 64..128 {
        heap.alloc(TypeId::U64, 24).unwrap();
    }
    let second = heap.alloc(TypeId::U64, 24).unwrap();
    heap.alloc(TypeId::U64, 24).unwrap();
    // SAFETY: these two test-owned slots have never been lent or published to a guest.
    unsafe {
        heap.free(first);
        heap.free(second);
    }

    let sizes = [17, 8, 24, 19];
    let hints = heap.objects.hints;
    let generation = heap.generation;
    let slots = heap.objects.private_slots(sizes).unwrap();
    assert_eq!(slots.map(|(_, slot, _)| slot), [63, 1, 128, 130]);
    assert_eq!(heap.objects.private_slots(sizes), Some(slots));
    assert!(heap.objects.private_slots([8, 0]).is_none());
    assert!(heap.objects.private_slots([8, usize::MAX]).is_none());
    assert_eq!(heap.objects.hints, hints);
    assert_eq!(heap.generation, generation);
    for (size, (index, slot, address)) in sizes.into_iter().zip(slots) {
        let obj = heap.alloc(TypeId::U64, size).unwrap();
        assert_eq!(obj.as_ptr().addr(), address);
        assert_eq!(heap.objects.pages[index].slot_bytes(slot), size);
    }
}

#[test]
fn private_slots_stop_at_a_cold_page_and_resume_in_availability_order() {
    let mut heap = Heap::new();
    let class = SizeClass::for_size(16).unwrap();
    for _ in 1..class.capacity() {
        heap.alloc(TypeId::U64, 16).unwrap();
    }
    let end = heap.objects.private_slot(16).unwrap();
    assert_eq!(end.1, class.capacity() - 1);
    heap.objects.deny_next_page = true;
    assert!(heap.objects.private_slots([9, 16]).is_none());
    assert!(heap.objects.deny_next_page);
    assert_eq!(heap.objects.pages.len(), 1);
    assert_eq!(heap.objects.private_slot(16), Some(end));
    heap.objects.deny_next_page = false;
    let last = heap.alloc(TypeId::U64, 9).unwrap();
    assert_eq!(last.as_ptr().addr(), end.2);
    heap.alloc(TypeId::U64, 16).unwrap();
    // SAFETY: last is an exclusive allocation on the first, now full page.
    unsafe { heap.free(last) };
    let sizes = [16, 9, 11];
    let slots = heap.objects.private_slots(sizes).unwrap();
    assert_eq!(slots[0], end);
    assert_eq!(slots.map(|(p, _, _)| p), [0, 1, 1]);
    for (size, (_, _, address)) in sizes.into_iter().zip(slots) {
        assert_eq!(heap.alloc(TypeId::U64, size).unwrap().as_ptr().addr(), address);
    }
}

#[test]
fn private_slots_require_ordinary_medium_warmup_even_with_a_live_fragment() {
    use super::{super::TEXT_RECORD_SIZE, FRAGMENT_MIN_FIELDS, OBJECT_HEADER_SIZE};
    let mut heap = Heap::new();
    let bytes = [b'u'; 73];
    let size = TEXT_RECORD_SIZE + bytes.len();
    let class = SizeClass::for_size(size).unwrap();
    for _ in 0..=(PAGE_BYTES / 4).div_ceil(OBJECT_HEADER_SIZE + size) {
        heap.alloc_split_text(&bytes, FRAGMENT_MIN_FIELDS).unwrap();
    }
    let single = heap.objects.private_slot(size).unwrap();
    assert!(heap.objects.pages[single.0].fragment);
    for _ in 0..class.capacity() {
        assert!(heap.objects.private_slots([size, size]).is_none());
        let ordinary = heap.alloc(TypeId::U64, size).unwrap();
        assert_ne!(ordinary.as_ptr().addr(), single.2);
    }
    let pair = heap.objects.private_slots([size, size]).unwrap();
    assert_eq!(pair[0], single);
    for (_, _, address) in pair {
        assert_eq!(heap.alloc(TypeId::U64, size).unwrap().as_ptr().addr(), address);
    }
}

#[test]
fn private_slots_match_maximum_interleaved_batch_for_all_small_classes() {
    for bytes in (8..=super::SMALL_MAX).step_by(8) {
        let mut heap = Heap::new();
        for size in [0, bytes, 8] {
            heap.alloc(TypeId::U64, size).unwrap();
        }
        let sizes = [bytes, bytes - 1, 0, 8, bytes - 7, 0, bytes, 8];
        let preview = heap.objects.private_slots(sizes).expect("warm pages");
        let before = heap.allocated();
        assert_eq!(heap.objects.private_slots(sizes), Some(preview));
        assert_eq!(heap.allocated(), before);
        for (size, (_, _, address)) in sizes.into_iter().zip(preview) {
            let actual = heap.alloc(TypeId::U64, size).unwrap();
            assert_eq!(actual.as_ptr().addr(), address, "size={size}, batch={sizes:?}");
        }
    }
}
