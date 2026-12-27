//! Exercise the speculative index against the authoritative owner directory.
use super::super::Heap;
use super::{HINTS, Objects, PAGE_BYTES};
use crate::{TypeId, Value};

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
    heap.objects.add_page(1).unwrap();
    heap.objects.add_page(1).unwrap();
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
    heap.objects.add_page(2).unwrap();
    heap.objects.add_page(2).unwrap();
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
