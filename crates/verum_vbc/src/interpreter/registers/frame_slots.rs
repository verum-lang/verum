//! Slot masks for a bounded projection, independent of physical frame width.
//! Each map is frozen at link time. Never mix bits from two different maps.
use crate::instruction::Reg;
use verum_common::Maybe;

const WIDTH: usize = u64::BITS as usize;
const EMPTY: u16 = u16::MAX;
const _: () = assert!(Reg::MAX < EMPTY);

#[derive(Clone, Copy)]
pub(in crate::interpreter) struct FrameSlots {
    limit: u16,
    physical: [u16; WIDTH],
}

impl FrameSlots {
    pub(in crate::interpreter) const DIRECT: Self = Self {
        limit: WIDTH as u16,
        physical: [EMPTY; WIDTH],
    };

    pub(in crate::interpreter) fn new(limit: u16) -> Maybe<Self> {
        (limit <= Reg::MAX + 1).then_some(Self {
            limit,
            ..Self::DIRECT
        })
    }

    // Small frames keep their physical bits. On wide frames the low six
    // bits select only the first probe. Match the entire register or take
    // a distinct bucket, even on a path disjoint from every previous use.
    #[inline]
    fn probe(&self, reg: Reg) -> Maybe<(usize, bool)> {
        if reg.0 >= self.limit {
            return None;
        }
        if usize::from(self.limit) <= WIDTH {
            return Some((usize::from(reg.0), true));
        }
        let start = usize::from(reg.0) % WIDTH;
        for offset in 0..WIDTH {
            let i = (start + offset) % WIDTH;
            let current = self.physical[i];
            if current == reg.0 || current == EMPTY {
                return Some((i, current == reg.0));
            }
        }
        None
    }

    pub(in crate::interpreter) fn insert(&mut self, reg: Reg) -> Maybe<u64> {
        let (i, present) = self.probe(reg)?;
        if !present {
            self.physical[i] = reg.0;
        }
        Some(1u64 << i)
    }

    #[inline]
    pub(in crate::interpreter) fn lane(&self, reg: Reg) -> Maybe<usize> {
        let (i, present) = self.probe(reg)?;
        present.then_some(i)
    }

    pub(in crate::interpreter) fn physical(&self, i: usize) -> Reg {
        if usize::from(self.limit) <= WIDTH {
            Reg(i as u16)
        } else {
            debug_assert!(self.physical[i] < self.limit);
            Reg(self.physical[i])
        }
    }

    pub(in crate::interpreter) fn set(&self, bits: u64) -> SlotSet<'_> {
        SlotSet { map: self, bits }
    }
}

#[derive(Clone, Copy)]
pub(in crate::interpreter) struct SlotSet<'a> {
    map: &'a FrameSlots,
    bits: u64,
}

impl From<u64> for SlotSet<'_> {
    fn from(bits: u64) -> Self {
        static DIRECT: FrameSlots = FrameSlots::DIRECT;
        DIRECT.set(bits)
    }
}

impl SlotSet<'_> {
    pub(in crate::interpreter) fn contains(self, r: Reg) -> bool {
        self.map
            .lane(r)
            .is_some_and(|i| self.bits & (1u64 << i) != 0)
    }

    pub(in crate::interpreter) fn only(self, allowed: [Reg; 3]) -> bool {
        let mut pending = self.bits;
        for reg in allowed {
            if let Some(i) = self.map.lane(reg) {
                pending &= !(1u64 << i);
            }
        }
        pending == 0
    }

    /// Deferred::permits_closed_owner rejects a live same-frame receipt
    /// whenever the frame is wide. Never supply a compact bit as a physical
    /// slot to that check, even if its current caller has no receipts.
    pub(in crate::interpreter) fn deferred_mask(self) -> u64 {
        if usize::from(self.map.limit) > WIDTH {
            u64::MAX
        } else {
            self.bits
        }
    }
}

#[cfg(test)]
#[path = "../../../tests/interpreter/frame_slots.rs"]
mod tests;
