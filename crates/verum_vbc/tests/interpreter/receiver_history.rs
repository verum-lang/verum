//! Receiver loans belong to the physical frame across loop edges and tail reuse.
use super::{CallStack, FunctionId, InterpreterError, Reg};

fn push(stack: &mut CallStack, width: u16) {
    stack.push_frame(FunctionId(1), width, 0, Reg(0)).unwrap();
}

fn marked(stack: &CallStack, index: u16) -> bool {
    stack.current_receiver_may_be_borrowed(Reg(index))
}

#[test]
fn result_slot_uses_the_callers_history_while_the_producer_is_active() {
    let mut stack = CallStack::new();
    assert!(stack.parent_receiver_may_be_borrowed(Reg(26)));
    push(&mut stack, 32);
    assert!(stack.parent_receiver_may_be_borrowed(Reg(26)));
    stack.borrow_receiver(Reg(2)).unwrap();
    push(&mut stack, 32);
    stack.borrow_receiver(Reg(26)).unwrap();
    assert!(stack.parent_receiver_may_be_borrowed(Reg(2)));
    assert!(!stack.parent_receiver_may_be_borrowed(Reg(26)));
    assert!(stack.parent_receiver_may_be_borrowed(Reg(32)));
    push(&mut stack, 1);
    // Non-root frames still have only a conservative indication of a loan.
    assert!(stack.parent_receiver_may_be_borrowed(Reg(2)));
    assert!(stack.parent_receiver_may_be_borrowed(Reg(26)));
    stack.pop_frame().unwrap();
    stack.pop_frame().unwrap();
    stack.borrow_receiver(Reg(26)).unwrap();
    push(&mut stack, 1);
    assert!(stack.parent_receiver_may_be_borrowed(Reg(26)));
}

#[test]
fn root_distinguishes_collisions_and_remembers_both_borrows_in_either_order() {
    for (first, second) in [(28, 76), (76, 28), (0, 24), (1023, 999)] {
        let mut stack = CallStack::new();
        push(&mut stack, 1024);
        stack.borrow_receiver(Reg(first)).unwrap();
        // The frame-local summary deliberately admits this collision.
        assert!(
            stack
                .current()
                .unwrap()
                .receiver_may_be_borrowed(Reg(second))
        );
        assert!(!marked(&stack, second));
        stack.borrow_receiver(Reg(second)).unwrap();
        stack.borrow_receiver(Reg(first)).unwrap();
        stack.advance_pc(10);
        stack.set_pc(0);
        assert!(marked(&stack, first));
        assert!(marked(&stack, second));
    }
}

#[test]
fn every_root_bit_is_independent_in_a_full_terminal_window() {
    let mut stack = CallStack::new();
    push(&mut stack, 1024);
    // Visit odd indices and then even ones to expose stale words and bit collisions.
    for parity in [1, 0] {
        for index in (parity..1024).step_by(2) {
            assert!(!marked(&stack, index));
            stack.borrow_receiver(Reg(index)).unwrap();
            assert!(marked(&stack, index));
        }
        for index in 0..1024 {
            assert_eq!(marked(&stack, index), parity == 0 || index % 2 == 1);
        }
    }
}

#[test]
fn child_uses_its_own_conservative_history_and_pop_restores_the_root() {
    let mut stack = CallStack::with_max_depth(2);
    push(&mut stack, 80);
    stack.borrow_receiver(Reg(28)).unwrap();
    push(&mut stack, 80);
    assert!(!marked(&stack, 28));
    stack.borrow_receiver(Reg(76)).unwrap();
    assert!(marked(&stack, 28));
    assert!(marked(&stack, 76));
    assert!(stack.push_frame(FunctionId(2), 1, 0, Reg(0)).is_err());
    assert!(marked(&stack, 76));
    stack.pop_frame().unwrap();
    assert!(marked(&stack, 28));
    assert!(!marked(&stack, 76));
    push(&mut stack, 80);
    assert!(!marked(&stack, 76));
    stack.pop_frame().unwrap();
    assert!(marked(&stack, 28));
}

#[test]
fn fresh_entry_after_clear_or_pop_forgets_every_previous_root_bit() {
    let mut stack = CallStack::new();
    for nested in [false, true] {
        push(&mut stack, 1024);
        for index in [0, 23, 24, 63, 64, 127, 128, 1023] {
            stack.borrow_receiver(Reg(index)).unwrap();
        }
        if nested {
            push(&mut stack, 1);
            stack.clear();
        } else {
            stack.pop_frame().unwrap();
        }
        assert!(marked(&stack, 0));
        push(&mut stack, 1);
        assert!(!marked(&stack, 0));
        stack.pop_frame().unwrap();
        push(&mut stack, 1024);
        assert!((0..1024).all(|index| !marked(&stack, index)));
        stack.clear();
    }
}

#[test]
fn replacing_tail_contents_cannot_erase_a_previous_slot_loan() {
    let mut stack = CallStack::new();
    push(&mut stack, 128);
    stack.borrow_receiver(Reg(76)).unwrap();
    // The tail path rewrites the descriptor on the existing physical frame.
    let frame = stack.current_mut().unwrap();
    frame.function = FunctionId(2);
    frame.reg_count = 16;
    frame.pc = 0;
    stack.borrow_receiver(Reg(4)).unwrap();
    assert!(marked(&stack, 76));
    stack.current_mut().unwrap().reg_count = 128;
    assert!(marked(&stack, 76));
    assert!(marked(&stack, 4));
    assert!(!marked(&stack, 28));
}

#[test]
fn tail_calls_keep_receiver_history_across_partly_filled_windows() {
    use crate::{
        FunctionDescriptor, Instruction as I, RegRange, TypeId, TypeRef, VbcModule,
        bytecode::encode_instructions_with_fixup,
        interpreter::{
            DebugControl, DebugRunOutcome, Interpreter, dispatch_loop_debug, dispatch_loop_table,
        },
        module::ParamDescriptor,
    };

    let mut module = VbcModule::new("tail_loans".into());
    let mut append = |name: &str, width: u16, code: &[I]| {
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.id = FunctionId(module.functions.len() as u32);
        f.register_count = width;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        if f.id != FunctionId(0) {
            f.params.push(ParamDescriptor {
                name: module.intern_string("input"),
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
        }
        f.bytecode_offset = module.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(code, &mut module.bytecode) as u32;
        module.add_function(f);
    };
    append(
        "start",
        128,
        &[
            I::LoadI {
                dst: Reg(4),
                value: -1,
            },
            I::LoadI {
                dst: Reg(76),
                value: 47,
            },
            I::TailCall {
                func_id: 1,
                args: RegRange::new(Reg(76), 1),
            },
        ],
    );
    append(
        "narrow",
        5,
        &[
            I::Mov {
                dst: Reg(4),
                src: Reg(0),
            },
            I::TailCall {
                func_id: 2,
                args: RegRange::new(Reg(4), 1),
            },
        ],
    );
    append("wide", 128, &[I::Ret { value: Reg(0) }]);
    module.header.function_table_count = module.functions.len() as u32;
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    let state = &mut vm.state;
    state
        .call_stack
        .push_frame(FunctionId(0), 128, 0, Reg(0))
        .unwrap();
    state.registers.try_push_frame(128).unwrap();
    // Mark the source slot of each transfer. Only the argument value
    // moves to r0. The history belongs to the original physical slot.
    for (target, width, source) in [(FunctionId(1), 5, 76), (FunctionId(2), 128, 4)] {
        state.call_stack.borrow_receiver(Reg(source)).unwrap();
        let result = dispatch_loop_debug(state, |_, id, pc| {
            if id == target && pc == 0 {
                DebugControl::Stop
            } else {
                DebugControl::Continue
            }
        })
        .unwrap();
        assert!(
            matches!(result, DebugRunOutcome::Stopped { function, pc: 0 } if function == target)
        );
        assert_eq!(state.call_stack.depth(), 1);
        assert_eq!(state.call_stack.current().unwrap().reg_count, width);
        assert_eq!(state.registers.top(), usize::from(width));
        assert_eq!(state.get_reg(Reg(0)).try_as_i64(), Some(47));
        assert!((1..width).all(|i| state.get_reg(Reg(i)).is_unit()));
        assert!(!marked(&state.call_stack, 0));
    }
    // All three indices share the same inline bucket.
    assert!(marked(&state.call_stack, 76));
    assert!(marked(&state.call_stack, 4));
    assert!(!marked(&state.call_stack, 28));
    assert_eq!(dispatch_loop_table(state).unwrap().try_as_i64(), Some(47));
    assert!(state.call_stack.is_empty());
}

#[test]
fn no_proof_for_absent_or_out_of_range_receivers() {
    let mut stack = CallStack::new();
    assert!(marked(&stack, 0));
    assert!(matches!(
        stack.borrow_receiver(Reg(0)),
        Err(InterpreterError::StackUnderflow)
    ));
    push(&mut stack, 0);
    assert!(marked(&stack, 0));
    stack.clear();
    push(&mut stack, 65);
    assert!(!marked(&stack, 64));
    for index in [65, 1024, u16::MAX] {
        assert!(marked(&stack, index));
    }
    stack.clear();
    // A valid large frame still has to record a real borrow conservatively.
    push(&mut stack, u16::MAX);
    stack.borrow_receiver(Reg(u16::MAX - 1)).unwrap();
    assert!(marked(&stack, u16::MAX - 1));
    assert!(marked(&stack, u16::MAX));
}

// A protocol step has three distinct destinations. Protecting just the
// returned sum does not isolate its tag test or projected payload.
// This is a register-file counterexample, independent of source programs.
#[cfg(feature = "codegen")]
#[test]
fn a_fresh_step_does_not_make_an_old_receiver_private_for_the_tag_or_item() {
    use crate::{codegen::RegisterAllocator, interpreter::registers::RegisterFile, value::Value};

    for old in [Reg(0), Reg(5)] {
        let mut alloc = RegisterAllocator::new();
        let _ = alloc.reserve(old.0);
        assert_eq!(alloc.alloc_temp(), old);
        alloc.free_temp(old);
        let sum = alloc.alloc_fresh();
        let tag = alloc.alloc_fresh();
        let item = alloc.alloc_fresh();
        let width = alloc.register_count();
        let mut stack = CallStack::new();
        push(&mut stack, width);
        let mut file = RegisterFile::new();
        let base = file.try_push_frame(width).unwrap();
        let physical = file.physical_slot(base + u32::from(old.0));
        let (generation, epoch) = file.get_generation_epoch(physical);
        let reference = Value::cbgr_regref(physical, generation, false);
        file.set(base, old, Value::from_i64(17));
        stack.borrow_receiver(old).unwrap();

        let private = |slots: [Reg; 3]| slots.iter().all(|r| !marked(&stack, r.0));
        assert!(private([sum, tag, item]));
        assert!(!private([old, tag, item]));
        assert!(!private([sum, old, item]));
        assert!(!private([sum, tag, old]));

        // A separate private window preserves the prior observed value.
        file.set(base, tag, Value::from_bool(false));
        file.set(base, item, Value::from_i64(23));
        file.set(base, sum, Value::unit());
        assert_eq!(file.get_absolute(physical).try_as_i64(), Some(17));

        // Either substitution is observable through the original grant,
        // including after an apparent kill by an intervening Unit store.
        for write in [Value::from_bool(true), Value::from_i64(23)] {
            file.set(base, old, Value::unit());
            file.set(base, old, write);
            assert!(marked(&stack, old.0));
            assert!(file.validate_ref(
                reference.cbgr_regref_abs(),
                reference.cbgr_regref_generation(),
                epoch,
            ));
            assert_eq!(
                file.get_absolute(reference.cbgr_regref_abs()).to_bits(),
                write.to_bits()
            );
        }
        // Contrast with a real lifetime transition in this test only.
        file.bump_generation(physical);
        assert!(!file.validate_ref(physical, generation, epoch));
        assert!(marked(&stack, old.0));
    }
}
