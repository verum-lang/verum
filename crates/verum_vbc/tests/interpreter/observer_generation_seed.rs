//! Test-only setup before a fresh public interpreter entry. Neither the
//! generation admission nor the interpreter path is mocked.
use super::RegisterFile;

impl RegisterFile {
    pub(in crate::interpreter) fn seed_observer_generation(&mut self, slot: u16, value: u32) {
        assert_eq!(self.top(), 0);
        self.slot_generations[usize::from(slot)] = value;
    }

    // A sampling push/pop would charge two generations, and could cross
    // the boundary being tested. Inspect counters only, never dead values.
    pub(in crate::interpreter) fn inactive_generation_epochs<const N: usize>(
        &self,
        first: usize,
    ) -> [(u32, u16); N] {
        assert!(self.flat_slots() && first >= self.top());
        assert!(
            first
                .checked_add(N)
                .is_some_and(|end| end <= self.slot_generations.len())
        );
        std::array::from_fn(|i| {
            (
                self.slot_generations[first + i],
                self.slot_epochs[first + i],
            )
        })
    }
}
