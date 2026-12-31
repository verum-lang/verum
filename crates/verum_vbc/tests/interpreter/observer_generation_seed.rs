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

#[test]
fn incoming_slot_checks_include_outer_frames_and_both_roots_even_after_retirement() {
    use crate::{Reg, Value};
    let mut regs = RegisterFile::new();
    regs.push_frame(2);
    let base = regs.push_frame(4);
    regs.prepare_entry();
    let roots = [Reg(1), Reg(3)];
    assert!(regs.no_slot_refs(base, roots));
    for target in roots {
        let slot = base + u32::from(target.0);
        let generation = regs.get_generation(slot);
        for mutable in [false, true] {
            regs.set_absolute(0, Value::cbgr_regref(slot, generation, mutable));
            assert!(!regs.no_slot_refs(base, roots));
            assert!(!regs.no_slot_refs(base, [target]));
            regs.bump_generation(slot);
            assert!(!regs.no_slot_refs(base, roots));
            assert!(!regs.no_slot_refs(base, [target]));
            regs.set_absolute(0, Value::unit());
            assert!(regs.no_slot_refs(base, roots));
        }
    }
    // A reference in the last live slot also matters, even without a check.
    regs.set_absolute(
        base + 3,
        Value::cbgr_regref(base + 1, super::GEN_NO_CHECK, false),
    );
    assert!(!regs.no_slot_refs(base, roots));
    regs.pop_frame(base);
    assert!(regs.no_slot_refs(0, [Reg(1)]));
    assert!(!regs.no_slot_refs(base, roots));
}

#[test]
fn slot_checks_keep_the_original_stack_bound_and_reject_mapping_changes() {
    use crate::Reg;
    let mut regs = RegisterFile::new();
    regs.push_frame(1024);
    regs.prepare_entry();
    assert!(regs.no_slot_refs(0, [Reg(1023)]));
    assert!(!regs.no_slot_refs(u32::MAX, [Reg(1)]));
    regs.push_frame(1);
    assert!(!regs.no_slot_refs(0, [Reg(0)]));
    regs.pop_frame(1024);
    let mut other = super::TaskRegisters::default();
    regs.switch_task(&mut other);
    regs.switch_task(&mut other);
    regs.prepare_entry();
    assert_eq!(regs.top(), 1024);
    assert!(!regs.no_slot_refs(0, [Reg(0)]));
}
