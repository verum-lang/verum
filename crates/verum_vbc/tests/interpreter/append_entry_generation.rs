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
    // One residue was skipped in the low window. Land one step
    // before the second marker and cross it on actual frame entry.
    assert!(regs.try_retire_scalar_frames(0, &[0, 0, 0, 0, (GEN_NO_CHECK - 3) as u16]));
    assert_eq!(regs.push_frame(5), 0);
    assert_eq!(regs.get_generation(2), (1 << 22) + 3);
    assert_eq!(regs.get_generation(4), (1 << 22) + GEN_NO_CHECK + 1);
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
        reads_ints: false,
        owner: Allocation::issued(&owner),
        buffer: Allocation::issued(&backing),
        count: 1,
        capacity: 1,
        pending: None,
    };
    let depth = state.call_stack.depth();
    let same = RegRange::new(root, 1);
    let locals = &mut state.transient.local_lists;
    assert!(locals.permits_direct_return(depth, None));
    assert!(locals.permits_direct_return(depth, Some((same, root))));
    locals.append.entry = Some(verum_common::Heap::new(Entry::new(
        ticket, caller, 0b11, 0b11,
    )));
    // The outer entry needs an actual direct call even without an active
    // local builder. An identical return slot cannot discharge this hook.
    assert!(locals.check_direct_frame(depth));
    assert!(!locals.departing(depth));
    assert!(!locals.permits_direct_return(depth, None));
    assert!(!locals.permits_direct_return(depth, Some((same, root))));
    let mut entry = *locals.append.entry.take().unwrap();
    assert!(locals.permits_direct_return(depth, None));
    assert!(locals.permits_direct_return(depth, Some((same, root))));
    let generation = state.registers.get_generation(2);
    let args = RegRange::new(Reg(0), 0);
    for mutable in [false, true] {
        let current = Value::cbgr_regref(2, generation, mutable);
        assert_eq!(current.cbgr_regref_generation(), 3);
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
fn checked_operand_skips_the_reserved_marker_and_rejects_stale_carriers() {
    use super::super::super::current_operand;
    let mut state = InterpreterState::new(VbcModule::new("operand".into()).into());
    let regs = &mut state.registers;
    regs.prepare_entry();
    assert!(regs.try_retire_scalar_frames(0, &[(GEN_NO_CHECK - 2) as u16, 0]));
    assert_eq!(regs.push_frame(2), 0);
    assert_eq!(regs.get_generation(0), GEN_NO_CHECK + 1);
    for mutable in [false, true] {
        let operand = Value::cbgr_regref(0, GEN_NO_CHECK, mutable);
        assert!(!current_operand(&state, operand));
        assert!(current_operand(
            &state,
            Value::cbgr_regref(0, GEN_NO_CHECK + 1, mutable)
        ));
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
        Value::cbgr_regref(0, GEN_NO_CHECK + 1, false)
    ));
}

fn local_append_frame(width: u16) -> (InterpreterState, Entry) {
    let mut s = InterpreterState::new(VbcModule::new("observer".into()).into());
    let caller = FunctionId(0);
    let root = Reg(0);
    let binding = Reg(1);
    s.registers.prepare_entry();
    s.call_stack.push_frame(caller, width, 0, root).unwrap();
    s.registers.push_frame(width);
    let owner = s.heap.alloc_array(TypeId::LIST, 3).unwrap();
    let backing = s.heap.alloc_array(TypeId::LIST, 1).unwrap();
    let value = Value::from_ptr(owner.as_ptr());
    s.set_reg(root, value);
    s.set_reg(binding, value);
    let ticket = Builder {
        site: 0,
        base: 0,
        binding,
        root_slot: slot_generation(&s, 0, root).unwrap(),
        binding_slot: slot_generation(&s, 0, binding).unwrap(),
        reads_ints: false,
        owner: Allocation::issued(&owner),
        buffer: Allocation::issued(&backing),
        count: 1,
        capacity: 1,
        pending: None,
    };
    (s, Entry::new(ticket, caller, 0b11, 0b11))
}

#[test]
fn a_direct_method_must_discharge_disjoint_inputs_before_retirement() {
    use crate::interpreter::dispatch_table::handlers::cbgr::retire_register;

    for arity in 0..=2 {
        let receiver = Reg(2);
        let args = RegRange::new(Reg(3), arity);
        let actual = Value::from_i64(9);
        // A direct call can replace an input with its result. Replaying the
        // selection after retirement cannot certify the original operands.
        for (selected, early_retire, overlap) in [
            (true, false, false),
            (false, false, false),
            (true, true, false),
            (true, false, true),
        ] {
            let (mut s, entry) = local_append_frame(5);
            s.set_reg(receiver, actual);
            s.set_reg(args.start, Value::from_i64(3));
            if overlap {
                let alias = if arity == 0 { receiver } else { args.start };
                let owner = s.get_reg(Reg(0));
                s.set_reg(alias, owner);
            }
            let depth = s.call_stack.depth();
            let locals = &mut s.transient.local_lists;
            locals.append.entry = Some(verum_common::Heap::new(entry));
            locals.begin_method(depth, false);
            locals.issuing_detach(depth, receiver, args);
            if early_retire {
                retire_register(&mut s.registers, 0, receiver);
            }
            if selected {
                super::Locals::selected_detach_operands(&mut s, actual, args, arity);
            }
            if !early_retire {
                retire_register(&mut s.registers, 0, receiver);
            }
            s.transient.local_lists.end_method();
            assert_eq!(
                s.transient.local_lists.check_append_frame(depth),
                selected && !early_retire && !overlap,
                "arity={arity} selected={selected} early_retire={early_retire} overlap={overlap}"
            );
        }
    }
}

#[test]
fn a_live_last_reader_needs_each_direct_frame_until_the_buffer_is_discharged() {
    let (mut s, mut entry) = local_append_frame(2);
    let root = Reg(0);
    let binding = Reg(1);
    let reader = FunctionId(1);
    // Install the post-selection marker. This exercises the admission and
    // completion hooks only. No drop or retirement is authorized by this test.
    entry.reader = Some(verum_common::Heap::new(super::Reader {
        function: reader,
        drop_pc: 10,
        exports: s.heap.projection_export_stamp().unwrap(),
        slots: Default::default(),
        root,
    }));
    s.transient.local_lists.append.entry = Some(verum_common::Heap::new(entry));
    s.call_stack.push_frame(reader, 3, 8, binding).unwrap();
    s.registers.push_frame(3);
    let depth = s.call_stack.depth();
    let arg = Reg(1);
    let args = RegRange::new(arg, 1);
    let locals = &mut s.transient.local_lists;
    assert_eq!(depth, 2);
    for _ in 0..3 {
        // The depth-two observer owns no storage itself. Even an in-place
        // transfer may not shadow the direct call required by its parent.
        assert!(locals.observing_buffer());
        assert!(!locals.departing(depth));
        assert!(locals.check_direct_frame(depth));
        assert!(!locals.permits_direct_return(depth, None));
        assert!(!locals.permits_direct_return(depth, Some((args, arg))));
        assert!(!locals.permits_direct_return(depth, Some((args, Reg(2)))));
        locals.finish_direct_frame(depth, true);
    }
    assert!(locals.observing_buffer());
    locals.finish_direct_frame(depth, false);
    assert!(!locals.observing_buffer());
    assert!(locals.permits_direct_return(depth, None));
    assert!(locals.permits_direct_return(depth, Some((args, arg))));
    assert!(!locals.permits_direct_return(depth, Some((RegRange::new(arg, 0), arg))));
    assert!(!locals.permits_direct_return(depth, Some((RegRange::new(arg, 2), arg))));
}
