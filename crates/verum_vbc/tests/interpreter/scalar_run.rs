//! Exercise the window itself as well as ordinary and counted dispatch.
//! A fallback that always stops before a branch must fail the first two tests.
use super::{InterpreterState, Opcode, Reg, Value, run};
use crate::{
    FunctionId, Instruction, TypeId, TypeRef, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp},
    interpreter::{InterpreterError, dispatch_loop_table},
    module::FunctionDescriptor,
};
use std::sync::{Arc, atomic::AtomicBool};
use verum_common::List;

fn wire(ops: &[Instruction]) -> List<u8> {
    let mut bytes = Default::default();
    encode_instructions_with_fixup(ops, &mut bytes);
    bytes.into()
}

fn frame(code: &[u8], slots: u16) -> InterpreterState {
    let mut module = VbcModule::new("branches".into());
    let mut f = FunctionDescriptor::new(module.intern_string("leaf"));
    f.id = FunctionId(0);
    f.register_count = slots;
    f.bytecode_length = code.len() as u32;
    module.bytecode.extend_from_slice(code);
    module.add_function(f);
    module.header.function_table_count = 1;
    let mut s = InterpreterState::new(Arc::new(module));
    s.call_stack
        .push_frame(FunctionId(0), slots, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(slots);
    s
}

#[test]
fn both_arms_of_a_scalar_leaf_stop_at_the_wire_successor() {
    use Instruction::*;
    let code = wire(&[
        LoadI {
            dst: Reg(2),
            value: 256,
        },
        CmpI {
            op: CompareOp::Gt,
            dst: Reg(3),
            a: Reg(0),
            b: Reg(2),
        },
        DropTyped {
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        JmpNot {
            cond: Reg(3),
            offset: 4,
        },
        LoadI {
            dst: Reg(3),
            value: 1,
        },
        BinaryI {
            op: BinaryIntOp::Sub,
            dst: Reg(1),
            a: Reg(0),
            b: Reg(3),
        },
        Jmp { offset: 3 },
        LoadI {
            dst: Reg(2),
            value: 1,
        },
        BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(1),
            a: Reg(0),
            b: Reg(2),
        },
        Ret { value: Reg(1) },
    ]);
    assert_eq!(code.len(), 34);
    for (input, successor, steps, expected) in [(257, 16, 8, 256), (256, 25, 7, 257)] {
        let mut s = frame(&code, 4);
        s.set_reg(Reg(0), Value::from_i64(input));
        let generation = s.registers.get_generation(2);
        s.global_instruction_count = 1; // the dispatcher charged the first LoadI
        assert!(run(&mut s, &code, 0));
        assert_eq!((s.pc(), s.global_instruction_count), (successor, 4));
        assert_eq!(s.registers.get_generation(2), generation + 1);
        assert!(s.get_reg(Reg(2)).is_unit());
        assert!(s.get_reg(Reg(1)).is_unit());

        s.global_instruction_count += 1;
        assert!(run(&mut s, &code, successor as usize));
        assert_eq!((s.pc(), s.global_instruction_count), (32, steps - 1));
        assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(expected));

        for counted in [true, false] {
            let mut vm = frame(&code, 4);
            vm.config.count_instructions = counted;
            vm.set_reg(Reg(0), Value::from_i64(input));
            assert_eq!(
                dispatch_loop_table(&mut vm).unwrap().try_as_i64(),
                Some(expected)
            );
            assert_eq!(vm.global_instruction_count, steps);
        }
    }
}

fn leaf(dst: u16, src: u16, id: TypeId) -> Instruction {
    Instruction::CloneTyped {
        dst: Reg(dst),
        src: Reg(src),
        type_ref: TypeRef::Concrete(id),
    }
}

#[test]
fn copy_window_preserves_the_tape_and_retires_only_the_dropped_slot() {
    use crate::interpreter::autodiff::TensorId;
    let code = wire(&[
        leaf(1, 0, TypeId::FLOAT),
        leaf(2, 1, TypeId::FLOAT),
        Instruction::DropTyped {
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
        Instruction::Ret { value: Reg(2) },
    ]);
    let mut s = frame(&code, 3);
    s.global_instruction_count = 1;
    s.grad_recording = true;
    let node = (TensorId(27), 2.5_f64.to_bits());
    s.set_reg(Reg(0), Value::from_f64(2.5));
    s.grad_reg_nodes
        .insert(s.registers.physical_slot(s.reg_base()), node);
    let generation = s.registers.get_generation(1);
    assert!(run(&mut s, &code, 0));
    assert_eq!((s.pc(), s.global_instruction_count), (17, 3));
    assert_eq!(
        s.grad_reg_nodes
            .get(&s.registers.physical_slot(s.reg_base() + 2)),
        Some(&node)
    );
    assert_eq!(s.get_reg(Reg(2)).as_f64(), 2.5);
    assert_eq!(s.registers.get_generation(1), generation + 1);
    assert!(s.get_reg(Reg(1)).is_unit());
    assert_eq!(s.get_reg(Reg(0)).as_f64(), 2.5);
}

#[test]
fn leaf_copy_guards_precede_publication() {
    let text = wire(&[leaf(1, 0, TypeId::TEXT)]);
    let mut s = frame(&text, 2);
    s.set_reg(Reg(1), Value::from_i64(101));
    s.global_instruction_count = 1;
    assert!(!run(&mut s, &text, 0)); // A non-inline Text needs carrier validation.
    assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(101));
    s.set_reg(Reg(0), Value::from_small_string("ok").unwrap());
    s.config.typed_copy_limits.max_allocation_bytes = 0;
    assert!(run(&mut s, &text, 0));
    assert!(s.get_reg(Reg(1)).is_small_string());

    for op in [
        leaf(2, 0, TypeId::INT),
        leaf(1, 2, TypeId::INT),
        leaf(1, 0, TypeId(128)),
        leaf(1, 0, TypeId(1000)),
    ] {
        let code = wire(&[op]);
        let mut s = frame(&code, 2);
        s.global_instruction_count = 1;
        assert!(!run(&mut s, &code, 0));
        assert_eq!((s.pc(), s.global_instruction_count), (0, 1));
    }
}

#[test]
fn incomplete_or_over_budget_copy_keeps_the_table_error_and_resume_pc() {
    let code = wire(&[
        Instruction::LoadI {
            dst: Reg(0),
            value: 42,
        },
        leaf(1, 0, TypeId::INT),
        Instruction::Ret { value: Reg(1) },
    ]);
    for end in 4..=9 {
        let execute = |counted| {
            let mut s = frame(&code, 2);
            s.call_stack.current_mut().unwrap().operand_end = end;
            s.config.count_instructions = counted;
            s.config.typed_copy_limits.max_work = 0;
            let err = dispatch_loop_table(&mut s).unwrap_err();
            assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(42));
            assert!(s.get_reg(Reg(1)).is_unit());
            assert_eq!(s.global_instruction_count, 2);
            (format!("{err:?}"), s.pc())
        };
        assert_eq!(execute(false), execute(true));
    }
}

#[test]
fn branch_uses_actual_operand_widths_and_truthiness() {
    // A wide condition and a non-minimal, two-byte encoding of +3.
    // Recomputing the opcode size from its decoded operands loses a byte.
    let code = [
        Opcode::Mov as u8,
        0,
        0,
        Opcode::JmpIf as u8,
        0x80,
        0x80,
        0x86,
        0,
        Opcode::LoadI as u8,
        0,
        2,
        Opcode::RetV as u8,
    ];
    for (value, pc) in [(Value::from_i64(-9), 11), (Value::unit(), 8)] {
        let mut s = frame(&code, 129);
        s.set_reg(Reg(128), value);
        s.global_instruction_count = 1;
        assert!(run(&mut s, &code, 0));
        assert_eq!((s.pc(), s.global_instruction_count), (pc, 2));
        assert!(s.get_reg(Reg(0)).is_unit());
    }
}

#[test]
fn a_short_envelope_preserves_the_failing_operand_pc_even_on_fallthrough() {
    let code = [
        Opcode::LoadI as u8,
        0,
        2,
        Opcode::JmpIf as u8,
        0x80,
        0x80,
        0x80,
        0,
        Opcode::RetV as u8,
    ];
    for end in 4..8 {
        for counted in [true, false] {
            let mut s = frame(&code, 129);
            s.config.count_instructions = counted;
            s.call_stack.current_mut().unwrap().operand_end = end;
            let expected = if end < 6 { 4 } else { 6 };
            assert!(matches!(dispatch_loop_table(&mut s),
                Err(InterpreterError::InvalidBytecode { pc, .. }) if pc == expected));
            assert_eq!((s.pc(), s.global_instruction_count), (expected as u32, 2));
            assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(1));
        }
    }
}

#[test]
fn backward_branch_in_last_slot_preserves_cancel_before_fuel_and_resume_pc() {
    let mut ops = List::new();
    for value in 1..=7 {
        ops.push(Instruction::LoadI { dst: Reg(0), value });
    }
    ops.push(Instruction::JmpIf {
        cond: Reg(0),
        offset: -7,
    });
    let code = wire(&ops);
    for counted in [true, false] {
        for (cancel, limit, pc, value) in [
            (true, 255, 0, 7),
            (false, 255, 0, 7),
            (false, 256, 3, 1),
            (false, 257, 6, 2),
        ] {
            let mut s = frame(&code, 1);
            s.global_instruction_count = 247;
            s.config.count_instructions = counted;
            s.config.max_instructions = limit;
            s.config.cancel_flag = Some(Arc::new(AtomicBool::new(cancel)));
            let error = dispatch_loop_table(&mut s).unwrap_err();
            let expected_limit = if cancel { 0 } else { limit };
            assert!(matches!(error, InterpreterError::InstructionLimitExceeded {
                count, limit: actual
            } if count == limit + 1 && actual == expected_limit));
            assert_eq!((s.pc(), s.global_instruction_count), (pc, limit + 1));
            assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(value));
        }
    }
}
