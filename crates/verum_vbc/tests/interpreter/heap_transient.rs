//! A skipped shell must consume the same logical resources and leave the
//! exact same vacancy as an adjacent allocation and retirement.
use super::*;

#[test]
fn transient_vacancy_preserves_slot_clock_and_page_accounting() {
    for arity in [0, 1] {
        let size = 8 + arity as usize * std::mem::size_of::<Value>();
        let total = OBJECT_HEADER_SIZE + size;
        // Exercise the bitmap boundary and the last vacancy in a page.
        for count in [1, 63, 64, (16 * 1024 / total) - 1] {
            let mut heap = Heap::new();
            assert!(heap.transient_variant(arity, |_| true).is_none());
            for _ in 0..count {
                heap.alloc(TypeId::U64, size).unwrap();
            }
            heap.generation = verum_common::cbgr::GEN_MAX;
            let old_epoch = heap.current_epoch();
            let bits = heap.transient_variant(arity, |_| true).unwrap();
            let vacancy = bits.as_ptr::<ObjectHeader>();
            assert!(!heap.contains(vacancy));
            assert_eq!(heap.object_count(), count);
            assert_eq!(heap.allocated(), total * count);
            assert_eq!(heap.stats().total_allocs, count as u64 + 1);
            assert_eq!(heap.stats().elided_allocs, 1);
            assert_eq!(heap.stats().elided_bytes, total as u64);
            assert_eq!(heap.stats().total_frees, 1);
            assert_eq!(heap.stats().total_bytes, (total * (count + 1)) as u64);
            assert_eq!(heap.stats().peak_bytes, total * (count + 1));

            let fresh = heap.alloc_variant(TypeId::MAYBE, 1, arity).unwrap();
            assert_eq!(heap.stats().total_allocs, count as u64 + 2);
            assert_eq!(heap.stats().elided_allocs, 1);
            assert_eq!(heap.stats().elided_bytes, total as u64);
            assert_eq!(fresh.as_ptr(), vacancy);
            assert!(heap.contains(vacancy));
            assert_eq!(fresh.generation(), verum_common::cbgr::GEN_INITIAL);
            assert_eq!(fresh.epoch(), old_epoch.wrapping_add(1));
        }
    }
}

#[test]
fn rejected_transient_reservations_do_not_touch_the_heap() {
    let mut heap = Heap::new();
    heap.alloc(TypeId::U64, 16).unwrap();
    let generation = heap.generation;
    let bytes = heap.allocated();
    let mut refused = None;
    assert!(
        heap.transient_variant(1, |address| {
            refused = Some(address);
            false
        })
        .is_none()
    );
    assert!(heap.transient_variant(2, |_| true).is_none());
    heap.threshold = bytes;
    assert!(heap.transient_variant(1, |_| true).is_none());
    assert_eq!(heap.allocated(), bytes);
    assert_eq!(heap.stats().peak_bytes, bytes);
    assert_eq!(heap.stats().total_allocs, 1);
    assert_eq!(heap.stats().elided_allocs, 0);
    assert_eq!(heap.stats().elided_bytes, 0);
    assert_eq!(heap.stats().total_frees, 0);
    assert_eq!(heap.generation, generation);
    let fresh = heap.alloc_variant(TypeId::MAYBE, 1, 1).unwrap();
    assert_eq!(Some(fresh.as_ptr().addr()), refused);
    assert_eq!(fresh.generation(), generation);
}
