//! Operand references carry 22 generation bits. The owner's ticket retains
//! its full physical generation and epoch even after the encoded bits repeat.
use super::super::Allocation;
use super::{Builder, Entry, FunctionId, InterpreterState, Reg, RegRange, Value, slot_generation};
use crate::{TypeId, VbcModule, interpreter::registers::GEN_NO_CHECK};

#[test]
fn high_generation_disjoint_operands_do_not_relax_owner_identity() {
    let mut state = InterpreterState::new(VbcModule::new("generation".into()).into());
    let caller = FunctionId(0);
    let root = Reg(0);
    let binding = Reg(1);
    let regs = &mut state.registers;
    regs.prepare_entry();
    // Use the real inactive-window advancement, with no outstanding refs.
    // 64 batches of 32,768 push/pop pairs cross a full encoding window.
    for _ in 0..64 {
        assert!(regs.can_repeat_frame(0, 5, 1 << 15));
        regs.retire_repeated_frame(0, 5, 1 << 15, None);
    }
    // The last slot will encode the no-check sentinel after frame entry.
    assert!(regs.try_retire_scalar_frames(0, &[0, 0, 0, 0, (GEN_NO_CHECK - 2) as u16]));
    assert_eq!(regs.push_frame(5), 0);
    assert_eq!(regs.get_generation(2), (1 << 22) + 2);
    assert_eq!(regs.get_generation(4), (1 << 22) + GEN_NO_CHECK);
    state.call_stack.push_frame(caller, 5, 0, root).unwrap();
    state
        .call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    let owner = state.heap.alloc_array(TypeId::LIST, 3).unwrap();
    let backing = state.heap.alloc_array(TypeId::LIST, 1).unwrap();
    let value = Value::from_ptr(owner.as_ptr());
    state.set_reg(root, value);
    state.set_reg(binding, value);
    let ticket = Builder {
        site: 0,
        base: 0,
        binding,
        root_slot: slot_generation(&state, 0, root).unwrap(),
        binding_slot: slot_generation(&state, 0, binding).unwrap(),
        owner: Allocation::issued(&owner),
        buffer: Allocation::issued(&backing),
        count: 1,
        capacity: 1,
        pending: None,
    };
    let mut entry = Entry::new(ticket, caller, 0b11, 0b11);
    let generation = state.registers.get_generation(2);
    let args = RegRange::new(Reg(0), 0);
    for mutable in [false, true] {
        let current = Value::cbgr_regref(2, generation, mutable);
        assert_eq!(current.cbgr_regref_generation(), 2);
        assert!(entry.disjoint(&state, current));
        for protected in [0, 1] {
            assert!(!entry.disjoint(&state, Value::cbgr_regref(protected, generation, mutable)));
        }
        assert!(!entry.disjoint(&state, Value::cbgr_regref(4, GEN_NO_CHECK, mutable)));
        state.set_reg(Reg(3), current);
        assert!(entry.begin_method());
        entry.issue(Reg(3), args);
        assert!(entry.selected(&state, current, args, 0));
        entry.awaiting = false;
    }
    let previous = state.get_reg(Reg(3));
    state.registers.bump_generation(2);
    assert!(!entry.disjoint(&state, previous));
    assert!(entry.same_local(&state, root, value));
    entry.ticket.binding_slot.0 -= 1 << 22;
    assert!(!entry.same_local(&state, root, value));
}

#[test]
fn operand_marker_can_match_its_exact_live_generation_but_is_never_a_wildcard() {
    use super::super::super::current_operand;
    let mut state = InterpreterState::new(VbcModule::new("operand".into()).into());
    let regs = &mut state.registers;
    regs.prepare_entry();
    assert!(regs.try_retire_scalar_frames(0, &[(GEN_NO_CHECK - 2) as u16, 0]));
    assert_eq!(regs.push_frame(2), 0);
    assert_eq!(regs.get_generation(0), GEN_NO_CHECK);
    for mutable in [false, true] {
        let operand = Value::cbgr_regref(0, GEN_NO_CHECK, mutable);
        assert!(current_operand(&state, operand));
        assert!(!current_operand(
            &state,
            Value::cbgr_regref(1, GEN_NO_CHECK, mutable)
        ));
        assert!(!current_operand(
            &state,
            Value::cbgr_regref(2, GEN_NO_CHECK, mutable)
        ));
    }
    state.registers.bump_generation(0);
    assert!(!current_operand(
        &state,
        Value::cbgr_regref(0, GEN_NO_CHECK, false)
    ));
}
