//! Receiver loans belong to the physical frame across loop edges and tail reuse.
use super::{CallStack, FunctionId, InterpreterError, Reg};

fn push(stack: &mut CallStack, width: u16) {
    stack.push_frame(FunctionId(1), width, 0, Reg(0)).unwrap();
}

fn marked(stack: &CallStack, index: u16) -> bool {
    stack.current_receiver_may_be_borrowed(Reg(index))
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
