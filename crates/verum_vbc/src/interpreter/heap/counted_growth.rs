//! Replace a private scalar array's initial buffer with its final backing.
//! Charge every geometric replacement, including those never materialized.
use super::{Heap, OBJECT_HEADER_SIZE, Object, TypeId, Value};
use verum_common::Maybe;

/// Logical traffic for consecutive private reservations. A completed list
/// remains live while the next grows. No addresses or admission survive a VM
/// mutation. Only the caller decides when to publish or release storage.
#[derive(Default)]
struct GrowthCost {
    live: usize,
    peak: usize,
    issues: u32,
    frees: u32,
    bytes: u64,
    skipped: u64,
    saved: u64,
}

impl GrowthCost {
    fn start(heap: &Heap) -> Self {
        Self {
            live: heap.allocated,
            ..Self::default()
        }
    }

    /// Append one materialized allocation, e.g. a List descriptor or backing.
    fn issue(mut self, payload: usize) -> Maybe<Self> {
        let bytes = OBJECT_HEADER_SIZE.checked_add(payload)?;
        self.live = self.live.checked_add(bytes)?;
        self.peak = self.peak.max(self.live);
        self.issues = self.issues.checked_add(1)?;
        self.bytes = self.bytes.checked_add(bytes as u64)?;
        Some(self)
    }

    /// At ListPush the initial backing is already live and charged. Include
    /// its eventual release in the preflight, but never in the skipped count.
    fn grow(mut self, initial: usize, length: usize, has_old: bool) -> Maybe<(Self, usize)> {
        if initial == 0 || initial >= length || length > Heap::MAX_COUNTED_LENGTH {
            return None;
        }
        // The bound gives at most ten doublings and a capacity below 2048.
        // Align the leading bits, then double once more only if still short.
        let shift = initial.leading_zeros() - length.leading_zeros();
        let steps = shift + u32::from((initial << shift) < length);
        let capacity = initial << steps;
        let word = size_of::<Value>();
        let skipped = steps - u32::from(has_old);
        // Sum the geometric prefix excluding the final allocation and any
        // already issued initial backing. Keep headers in the logical bill.
        let omitted = capacity - (initial << u32::from(has_old));
        let saved = (omitted * word + skipped as usize * OBJECT_HEADER_SIZE) as u64;
        if has_old {
            self.live = self.live.checked_sub(OBJECT_HEADER_SIZE + initial * word)?;
        }
        self = self.issue(capacity * word)?;
        // The preceding buffer still exists when the last one is issued.
        self.peak = self.peak.max(
            self.live
                .checked_add(OBJECT_HEADER_SIZE + capacity / 2 * word)?,
        );
        self.issues = self.issues.checked_add(skipped)?;
        self.frees = self.frees.checked_add(steps)?;
        self.bytes = self.bytes.checked_add(saved)?;
        self.skipped = self.skipped.checked_add(u64::from(skipped))?;
        self.saved = self.saved.checked_add(saved)?;
        Some((self, capacity))
    }

    /// Last issued generation. The next issue may reach, but cannot pass,
    /// GEN_MAX. Leave threshold changes and epoch rollover to normal VBC.
    fn admit(&self, heap: &Heap) -> Maybe<u32> {
        let last = heap.generation.checked_add(self.issues.checked_sub(1)?)?;
        if self.peak > heap.threshold || last >= verum_common::cbgr::GEN_MAX {
            return None;
        }
        heap.stats
            .total_allocs
            .checked_add(u64::from(self.issues))?;
        heap.stats.total_frees.checked_add(u64::from(self.frees))?;
        heap.stats.total_bytes.checked_add(self.bytes)?;
        heap.stats.elided_allocs.checked_add(self.skipped)?;
        heap.stats.elided_bytes.checked_add(self.saved)?;
        Some(last)
    }
}

impl Heap {
    pub(in crate::interpreter) const MAX_COUNTED_LENGTH: usize = 1024;

    /// For an uninterrupted counted fill. At NewList only the descriptor
    /// exists. At ListPush the caller still owns and must release the old buffer.
    #[track_caller]
    pub(in crate::interpreter) fn counted_growth(
        &mut self,
        initial: usize,
        length: usize,
        value: Value,
        old: Maybe<&Object>,
    ) -> Maybe<(Object, usize)> {
        let (cost, cap) = GrowthCost::start(self).grow(initial, length, old.is_some())?;
        let last = cost.admit(self)?;

        // A failed reservation consumes no generation or logical charge.
        // Retry via ordinary pushes so an error exposes the exact prefix.
        let first = self.generation;
        self.generation = last;
        let backing = self.alloc_array_prefix(TypeId::UNIT, cap, length, value);
        let Ok(backing) = backing else {
            self.generation = first;
            return None;
        };
        self.stats.peak_bytes = self.stats.peak_bytes.max(cost.peak);
        self.stats.total_allocs += cost.skipped;
        self.stats.total_frees += cost.skipped;
        self.stats.total_bytes += cost.saved;
        self.stats.elided_allocs += cost.skipped;
        self.stats.elided_bytes += cost.saved;
        Some((backing, cap))
    }
}

#[cfg(test)]
#[path = "../../../tests/interpreter/heap_counted_growth.rs"]
mod tests;
