//! A skipped shell must consume the same logical resources and leave the
//! exact same vacancy as an adjacent allocation and retirement.
use super::*;

impl Heap {
    pub(in crate::interpreter) fn seed_before_epoch_rollover(&mut self) {
        self.generation = verum_common::cbgr::GEN_MAX;
    }
}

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
fn repeated_private_turns_charge_exactly_one_retirement_or_nothing() {
    let size = 8 + std::mem::size_of::<Value>();
    let bytes = OBJECT_HEADER_SIZE + size;
    let mut heap = Heap::new();
    heap.alloc(TypeId::U64, size).unwrap();
    let vacancy = heap
        .transient_variant(1, |_| true)
        .unwrap()
        .as_ptr::<ObjectHeader>();
    let generation = heap.generation;
    heap.threshold = bytes * 2;
    for count in 1..=7u64 {
        assert!(heap.repeat_private_return());
        assert_eq!(heap.generation, generation + count as u32);
        assert_eq!(heap.allocated(), bytes);
        assert_eq!(heap.object_count(), 1);
        assert_eq!(heap.stats().total_allocs, count + 2);
        assert_eq!(heap.stats().total_frees, count + 1);
        assert_eq!(heap.stats().elided_allocs, count + 1);
        assert_eq!(heap.stats().elided_bytes, bytes as u64 * (count + 1));
        assert_eq!(heap.stats().total_bytes, bytes as u64 * (count + 2));
        assert_eq!(heap.stats().peak_bytes, bytes * 2);
    }
    let generation = heap.generation;
    heap.threshold -= 1;
    assert!(!heap.repeat_private_return());
    heap.threshold += 1;
    let total = heap.stats.total_bytes;
    heap.stats.total_bytes = u64::MAX - bytes as u64 + 1;
    assert!(!heap.repeat_private_return());
    heap.stats.total_bytes = total;
    assert_eq!(heap.generation, generation);
    assert_eq!(heap.stats().total_allocs, 9);
    assert_eq!(heap.stats().total_frees, 8);
    assert_eq!(heap.stats().elided_allocs, 8);
    let next = heap.alloc_variant(TypeId::MAYBE, 1, 1).unwrap();
    assert_eq!(next.as_ptr(), vacancy);
    assert_eq!(next.generation(), generation);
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

#[cfg(feature = "heap_census")]
#[test]
fn iteration_census_caps_distinct_runs_and_preserves_global_totals() {
    use crate::FunctionId;
    let mut heap = Heap::new();
    let run = census::IterationRun {
        caller: FunctionId(0),
        header: 0,
        target: FunctionId(17),
        return_pc: 12,
        bind_paid: false,
        requested_turns: 3,
        projected_turns: 3,
        full_turns: 3,
        carried_turns: 2,
        forwarded_lanes: 2,
        saved_writes: 4,
        exit_pc: 0,
        scheduled_steps: 28,
        charged_steps: 84,
    };
    for caller in 0..4096 {
        heap.census_iteration_batch(
            3,
            census::IterationRun {
                caller: FunctionId(caller),
                ..run
            },
        );
    }
    let full = heap.census();
    assert!(full.complete);
    assert_eq!(full.iteration_runs.len(), 4096);
    heap.census_iteration_batch(
        3,
        census::IterationRun {
            caller: FunctionId(4096),
            ..run
        },
    );
    heap.census_iteration_batch(3, run);
    let lost = heap.census();
    assert!(!lost.complete);
    assert_eq!(lost.iteration_losses, 1);
    assert_eq!(lost.iteration_runs.len(), 4096);
    assert_eq!(lost.iteration_runs[0], (run, 2));
    assert_eq!(lost.iteration_batches, 4098);
    assert_eq!(lost.elided_method_frames, 3 * 4098);

    // SAFETY: Only diagnostic counters exist, no heap values or active frames.
    unsafe { heap.clear() };
    let cleared = heap.census();
    assert!(cleared.complete && cleared.iteration_runs.is_empty());
    assert_eq!(cleared.iteration_losses, 0);
    assert_eq!(cleared.iteration_batches, 0);
}

#[cfg(feature = "heap_census")]
#[test]
fn variant_census_bounds_distinct_publications_and_marks_missing_evidence() {
    let mut heap = Heap::new();
    heap.variant_begin();
    heap.variant_guard(census::VariantRefusal::Poll);
    for pc in 0..4096 {
        heap.variant_published(None, pc, TypeId::U64, 1, 1);
    }
    let full = heap.census();
    assert!(full.complete);
    assert_eq!(full.variant_declines.len(), 4096);
    heap.variant_published(None, 4096, TypeId::U64, 1, 1);
    // Existing keys can still be counted after reaching the key limit.
    heap.variant_published(None, 0, TypeId::U64, 1, 1);
    let lost = heap.census();
    assert!(!lost.complete);
    assert_eq!(lost.variant_losses, 1);
    assert_eq!(lost.variant_declines.len(), 4096);
    assert_eq!(lost.variant_declines[0].1, 2);

    // SAFETY: This test has no live heap values, observers or execution frames.
    unsafe { heap.clear() };
    let cleared = heap.census();
    assert!(cleared.complete && cleared.variant_declines.is_empty());
    heap.variant_begin();
    heap.variant_published(None, 0, TypeId::U64, 1, 1);
    let unknown = heap.census();
    assert!(!unknown.complete);
    assert_eq!(unknown.variant_losses, 1);
    assert!(unknown.variant_declines.is_empty());
}

#[test]
fn closed_owner_uses_the_actual_vacancies_and_only_one_return_is_live() {
    for fields in 3..=8 {
        for turns in [1u16, 7, 64] {
            let mut heap = Heap::new();
            let bytes = fields * size_of::<Value>();
            for size in [bytes, 16, 8] {
                heap.alloc(TypeId::U64, size).unwrap();
            }
            let start = heap.generation;
            let live = heap.allocated();
            let before = heap.stats().total_bytes;
            let peak = live + bytes + 16 + 2 * OBJECT_HEADER_SIZE;
            heap.threshold = peak;
            let (record, empty) = heap.closed_owner(fields, turns, |_| true).unwrap();
            let traffic = bytes + 8 + 2 * OBJECT_HEADER_SIZE
                + usize::from(turns) * (16 + OBJECT_HEADER_SIZE);
            assert_eq!(heap.object_count(), 3);
            assert_eq!(heap.allocated(), live);
            assert_eq!(heap.stats().peak_bytes, peak);
            assert_eq!(heap.stats().total_bytes, before + traffic as u64);
            assert_eq!(heap.stats().elided_bytes, traffic as u64);
            assert_eq!(heap.stats().total_allocs, 5 + u64::from(turns));
            assert_eq!(heap.stats().elided_allocs, 2 + u64::from(turns));
            assert_eq!(heap.stats().total_frees, 2 + u64::from(turns));
            assert_eq!(heap.generation, start + 2 + u32::from(turns));
            let fresh = heap.alloc(TypeId::U64, bytes).unwrap();
            assert_eq!(record.as_ptr::<ObjectHeader>(), fresh.as_ptr());
            let next = heap.alloc_variant(TypeId::MAYBE, 0, 0).unwrap();
            assert_eq!(empty.as_ptr::<ObjectHeader>(), next.as_ptr());
        }
    }
}

#[test]
fn closed_owner_refusals_leave_all_three_reservations_pending() {
    let mut heap = Heap::new();
    for size in [24, 16, 8] {
        assert!(
            heap.closed_owner(3, 7, |_| panic!("incomplete preview")).is_none()
        );
        heap.alloc(TypeId::U64, size).unwrap();
    }
    let next = |heap: &Heap| [24, 16, 8].map(|size| heap.objects.private_slot(size).unwrap().2);
    let expected = next(&heap);
    let generation = heap.generation;
    let live = heap.allocated();
    for (stop, reject) in expected.into_iter().enumerate() {
        let visits = core::cell::Cell::new(0);
        let result = heap.closed_owner(3, 7, |addr| {
            let i = visits.get();
            assert_eq!(addr, expected[i]);
            visits.set(i + 1);
            addr != reject
        });
        assert!(result.is_none());
        assert_eq!(visits.get(), stop + 1);
    }
    for size in [0, 1, 2, 9, usize::MAX] {
        assert!(heap.closed_owner(size, 7, |_| true).is_none());
    }
    assert!(heap.closed_owner(3, 0, |_| true).is_none());
    heap.threshold = live + 24 + 16 + 2 * OBJECT_HEADER_SIZE - 1;
    assert!(heap.closed_owner(3, 7, |_| true).is_none());
    heap.threshold += 1;
    assert_eq!(generation, heap.generation);
    heap.generation = verum_common::cbgr::GEN_MAX - 8;
    assert!(heap.closed_owner(3, 7, |_| true).is_none());
    assert_eq!(heap.generation, verum_common::cbgr::GEN_MAX - 8);
    assert_eq!(next(&heap), expected);
    assert_eq!(heap.allocated(), live);
    assert_eq!(heap.stats().peak_bytes, live);
    assert_eq!(heap.stats().total_allocs, 3);
    assert_eq!(heap.stats().elided_allocs, 0);
    assert_eq!(heap.stats().total_frees, 0);
    assert!(heap.closed_owner(3, 6, |_| true).is_some());
    assert_eq!(heap.generation, verum_common::cbgr::GEN_MAX);
}
