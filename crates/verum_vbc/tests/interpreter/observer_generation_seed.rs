//! Test-only setup before a fresh public interpreter entry. Neither the
//! generation admission nor the interpreter path is mocked.
use super::RegisterFile;

impl RegisterFile {
    pub(in crate::interpreter) fn seed_observer_generation(&mut self, slot: u16, value: u32) {
        assert_eq!(self.top(), 0);
        self.slot_generations[usize::from(slot)] = value;
    }
}
