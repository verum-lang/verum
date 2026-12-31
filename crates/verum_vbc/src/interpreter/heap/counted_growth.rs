//! Replace a private scalar array's initial buffer with its final backing.
//! Charge every geometric replacement, including those never materialized.
use super::{Heap, OBJECT_HEADER_SIZE, Object, TypeId, Value};
use verum_common::Maybe;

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
        // Bound both uninterruptible work and all size arithmetic below.
        if initial == 0 || initial >= length || length > Self::MAX_COUNTED_LENGTH {
            return None;
        }
        let bytes = |n| OBJECT_HEADER_SIZE + n * size_of::<Value>();
        let mut cap = initial;
        let live = if old.is_some() { bytes(initial) } else { 0 };
        let mut skipped = u32::from(old.is_none());
        let mut saved = (bytes(initial) - live) as u64;
        loop {
            cap *= 2;
            if cap >= length {
                break;
            }
            skipped += 1;
            saved += bytes(cap) as u64;
        }

        // A normal growth holds the preceding buffer until the new one
        // has committed. The last pair is the largest. Leave all threshold
        // changes and generation rollover to the original instructions.
        let peak = self
            .allocated
            .checked_sub(live)?
            .checked_add(bytes(cap / 2) + bytes(cap))?;
        let last = self.generation.checked_add(skipped)?;
        if peak > self.threshold || last >= verum_common::cbgr::GEN_MAX {
            return None;
        }
        let count = u64::from(skipped);
        self.stats.total_allocs.checked_add(count + 1)?;
        self.stats
            .total_frees
            .checked_add(count + u64::from(old.is_some()))?;
        self.stats
            .total_bytes
            .checked_add(saved + bytes(cap) as u64)?;
        self.stats.elided_allocs.checked_add(count)?;
        self.stats.elided_bytes.checked_add(saved)?;

        // A failed reservation consumes no generation or logical charge.
        // Retry via ordinary pushes so an error exposes the exact prefix.
        let first = self.generation;
        self.generation = last;
        let backing = self.alloc_array_with_init(TypeId::UNIT, cap, |data| {
            let bits = value.to_bits().to_ne_bytes();
            for slot in data.chunks_exact_mut(size_of::<Value>()).take(length) {
                slot.copy_from_slice(&bits);
            }
        });
        let Ok(backing) = backing else {
            self.generation = first;
            return None;
        };
        self.stats.peak_bytes = self.stats.peak_bytes.max(peak);
        self.stats.total_allocs += count;
        self.stats.total_frees += count;
        self.stats.total_bytes += saved;
        self.stats.elided_allocs += count;
        self.stats.elided_bytes += saved;
        Some((backing, cap))
    }
}
