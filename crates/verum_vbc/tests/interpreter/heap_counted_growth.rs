//! The preview includes the eventual release of an existing initial backing.
//! The caller still owns that release after the new allocation succeeds.
use super::*;
use verum_common::cbgr::GEN_MAX;

#[test]
fn counted_growth_cost_for_two_live_lists_matches_actual_charges() {
    for has_old in [false, true] {
        let mut heap = Heap::new();
        let mut cost = GrowthCost::start(&heap);
        for _ in 0..2 {
            cost = cost.issue(3 * size_of::<Value>()).unwrap();
            if has_old {
                cost = cost.issue(8 * size_of::<Value>()).unwrap();
            }
            let (next, cap) = cost.grow(8, 64, has_old).unwrap();
            assert_eq!(cap, 64);
            cost = next;
        }
        // Per list: 48 + (88 + 152 + 280 + 536). At the second peak
        // retain the first list (584) plus both last buffers of the second.
        assert_eq!((cost.issues, cost.frees, cost.bytes), (10, 6, 2208));
        assert_eq!((cost.live, cost.peak), (1168, 1448));
        let expected = if has_old { (4, 864) } else { (6, 1040) };
        assert_eq!((cost.skipped, cost.saved), expected);

        heap.threshold = cost.peak - 1;
        assert!(cost.admit(&heap).is_none());
        heap.threshold += 1;
        heap.generation = GEN_MAX - 9;
        assert!(cost.admit(&heap).is_none());
        heap.generation -= 1;
        assert_eq!(cost.admit(&heap), Some(GEN_MAX - 1));
        assert_eq!(
            (
                heap.object_count(),
                heap.allocated(),
                heap.stats().total_allocs
            ),
            (0, 0, 0)
        );

        let epoch = heap.epoch();
        for expected in [GEN_MAX - 6, GEN_MAX - 1] {
            heap.alloc(TypeId::LIST, 24).unwrap();
            let old = has_old.then(|| heap.alloc_array(TypeId::LIST, 8).unwrap());
            let (backing, cap) = heap
                .counted_growth(8, 64, Value::from_i64(7), old.as_ref())
                .unwrap();
            assert_eq!((backing.generation(), cap), (expected, 64));
            if let Some(old) = old {
                // SAFETY: the initial backing was never published or lent out.
                unsafe { heap.free(old) };
            }
        }
        let stats = heap.stats();
        assert_eq!((heap.generation, heap.epoch()), (GEN_MAX, epoch));
        assert_eq!(
            (heap.object_count(), heap.allocated(), stats.peak_bytes),
            (4, cost.live, cost.peak)
        );
        assert_eq!(
            (stats.total_allocs, stats.total_frees, stats.total_bytes),
            (10, 6, cost.bytes)
        );
        assert_eq!(
            (stats.elided_allocs, stats.elided_bytes),
            (cost.skipped, cost.saved)
        );
    }
}

#[test]
fn counted_growth_cost_matches_geometric_steps_at_rounding_boundaries() {
    for initial in [1, 3, 7, 8, 9, 31, 513, 1023] {
        for length in initial + 1..=Heap::MAX_COUNTED_LENGTH {
            let mut cap = initial;
            let mut bytes = 0;
            let mut steps = 0;
            while cap < length {
                bytes += OBJECT_HEADER_SIZE + cap * size_of::<Value>();
                cap *= 2;
                steps += 1;
            }
            let (cost, actual) = GrowthCost::default().grow(initial, length, false).unwrap();
            assert_eq!(actual, cap);
            assert_eq!((cost.skipped, cost.saved), (steps, bytes as u64));
        }
    }
    for (initial, length) in [(0, 1), (8, 8), (8, 7), (1, 1025), (1, usize::MAX)] {
        assert!(GrowthCost::default().grow(initial, length, false).is_none());
    }
}
