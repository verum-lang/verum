//! Exercise the window itself as well as ordinary and counted dispatch.
//! A fallback that always stops before a branch must fail the first two tests.
use super::{InterpreterState, Opcode, Reg, Value, run};
use crate::{
    FunctionId, Instruction, TypeId, TypeRef, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryFloatOp, BinaryIntOp, CompareOp},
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

fn float(op: BinaryFloatOp, dst: u16, a: u16, b: u16) -> Instruction {
    Instruction::BinaryF {
        op,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    }
}

fn float_frame(code: &[u8], args: &[f64]) -> InterpreterState {
    let mut state = frame(code, 8);
    for (slot, &n) in args.iter().enumerate() {
        state.set_reg(Reg(slot as u16), Value::from_f64(n));
    }
    state
}

// Exercise the actual table handlers without admitting a scalar window.
fn ordinary_steps(state: &mut InterpreterState, code: &[u8]) {
    use crate::interpreter::dispatch_table::{DISPATCH_TABLE, DispatchResult};
    while let Some(&op) = code.get(state.pc() as usize) {
        state.global_instruction_count += 1;
        state.set_pc(state.pc() + 1);
        assert!(matches!(
            DISPATCH_TABLE[usize::from(op)](state),
            Ok(DispatchResult::Continue)
        ));
    }
}

#[test]
fn float_window_rounds_before_subtraction_and_commits_aliases_and_drops() {
    use BinaryFloatOp::*;
    let code = wire(&[
        float(Mul, 0, 0, 1),
        float(Sub, 2, 0, 2),
        Instruction::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        float(Add, 3, 3, 2),
        float(Mul, 4, 4, 0),
        float(Div, 5, 0, 4),
        Instruction::DropTyped {
            src: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
        float(Add, 0, 1, 2),
    ]);
    // The product rounds to 1. Contracting the subtraction would give -2^-54.
    let dx = 1.0 / 134_217_728.0;
    let args = [1.0 + dx, 1.0 - dx, 1.0, 12.0, -0.0];
    let mut expected = float_frame(&code, &args);
    ordinary_steps(&mut expected, &code);
    let mut s = float_frame(&code, &args);
    let generation = s.registers.get_generation(0);
    s.global_instruction_count = 1;
    assert!(run(&mut s, &code, 0));
    assert_eq!(
        (s.pc() as usize, s.global_instruction_count),
        (code.len(), 8)
    );
    for i in 0..8 {
        assert_eq!(
            s.get_reg(Reg(i)).to_bits(),
            expected.get_reg(Reg(i)).to_bits()
        );
        assert_eq!(
            s.registers.get_generation_epoch(u32::from(i)),
            expected.registers.get_generation_epoch(u32::from(i))
        );
    }
    assert_eq!(s.registers.get_generation(0), generation + 1);
    assert_eq!(s.get_reg(Reg(2)).to_bits(), 0.0_f64.to_bits());
    assert_eq!(s.get_reg(Reg(4)).to_bits(), (-0.0_f64).to_bits());
    assert_eq!(s.get_reg(Reg(5)).to_bits(), f64::NEG_INFINITY.to_bits());
}

#[test]
fn float_window_preserves_nan_carriers_subnormals_and_overflow() {
    use BinaryFloatOp::*;
    let code = wire(&[
        float(Add, 2, 0, 1),
        float(Sub, 3, 0, 1),
        float(Mul, 4, 0, 1),
        float(Div, 5, 0, 1),
    ]);
    for args in [
        [f64::from_bits(1), 2.0],
        [f64::MAX, 2.0],
        [f64::INFINITY, f64::NEG_INFINITY],
        [0.0, -0.0],
        [f64::from_bits(0x7ff0_0000_0000_002a), 1.0],
    ] {
        let mut expected = float_frame(&code, &args);
        ordinary_steps(&mut expected, &code);
        let mut s = float_frame(&code, &args);
        s.global_instruction_count = 1;
        assert!(run(&mut s, &code, 0));
        assert_eq!(
            (s.pc() as usize, s.global_instruction_count),
            (code.len(), 4)
        );
        for i in 2..6 {
            assert_eq!(
                s.get_reg(Reg(i)).to_bits(),
                expected.get_reg(Reg(i)).to_bits()
            );
        }
    }
}

#[test]
fn float_window_defers_conversions_and_borrows_at_the_first_unconsumed_pc() {
    let code = wire(&[
        float(BinaryFloatOp::Add, 0, 0, 1),
        float(BinaryFloatOp::Mul, 3, 0, 2),
    ]);
    let nan = Value::from_f64(f64::from_bits(0x7ff8_0000_0000_002a));
    assert!(nan.is_nan_float());
    for value in [Some(nan), Some(Value::from_i64(4)), None] {
        let make = || {
            let mut s = float_frame(&code, &[2.0, 3.0, 0.0, -1.0]);
            let value = value
                .unwrap_or_else(|| Value::cbgr_regref(0, s.registers.get_generation(0), false));
            s.set_reg(Reg(2), value);
            s
        };
        let mut expected = make();
        ordinary_steps(&mut expected, &code);
        let mut s = make();
        s.global_instruction_count = 1;
        assert!(run(&mut s, &code, 0));
        assert_eq!((s.pc(), s.global_instruction_count), (4, 1));
        assert_eq!(s.get_reg(Reg(0)).as_f64(), 5.0);
        assert_eq!(s.get_reg(Reg(3)).as_f64(), -1.0);
        ordinary_steps(&mut s, &code);
        assert_eq!(
            s.get_reg(Reg(3)).to_bits(),
            expected.get_reg(Reg(3)).to_bits()
        );
    }
}

#[test]
fn float_window_defers_to_reverse_recording_and_preserves_pullback() {
    use crate::interpreter::{
        autodiff::GradMode,
        autodiff_record::{begin_recording, finish_recording},
    };
    use BinaryFloatOp::*;
    let code = wire(&[
        float(Mul, 2, 0, 1),
        float(Add, 3, 2, 0),
        float(Sub, 4, 3, 1),
        float(Div, 5, 4, 1),
    ]);
    let mut s = float_frame(&code, &[2.0, 4.0]);
    begin_recording(&mut s, 17, GradMode::Reverse, &[Reg(0), Reg(1)]).unwrap();
    s.global_instruction_count = 1;
    assert!(!run(&mut s, &code, 0));
    assert_eq!((s.pc(), s.global_instruction_count), (0, 1));
    assert!(s.get_reg(Reg(2)).is_unit());
    s.global_instruction_count = 0;
    ordinary_steps(&mut s, &code);
    let handle = finish_recording(&mut s, 17, Reg(5), 2).unwrap();
    assert_eq!(s.get_reg(Reg(5)).as_f64(), 1.5);
    assert_eq!(
        s.grad_tape.run_pullback(handle, 1.0).unwrap(),
        [1.25, -0.125]
    );
}

#[test]
fn float_window_preserves_projection_fault_and_partial_operand_pc() {
    let code = wire(&[
        float(BinaryFloatOp::Mul, 0, 0, 1),
        float(BinaryFloatOp::Add, 3, 0, 2),
    ]);
    for end in 5..=8 {
        let execute = |counted| {
            let mut s = float_frame(&code, &[2.0, 3.0, 0.0, 77.0]);
            s.set_reg(Reg(2), Value::projected_slot(1).unwrap());
            s.call_stack.current_mut().unwrap().operand_end = end;
            s.config.count_instructions = counted;
            let error = dispatch_loop_table(&mut s).unwrap_err();
            if end == 8 {
                assert!(
                    matches!(error, InterpreterError::CbgrViolation { .. }),
                    "{error:?}"
                );
            } else {
                assert!(
                    matches!(error, InterpreterError::InvalidBytecode { .. }),
                    "{error:?}"
                );
            }
            assert_eq!(s.get_reg(Reg(0)).as_f64(), 6.0);
            assert_eq!(s.get_reg(Reg(3)).as_f64(), 77.0);
            assert_eq!(s.global_instruction_count, 2);
            (format!("{error:?}"), s.pc())
        };
        assert_eq!(execute(false), execute(true));
    }
}

#[test]
fn float_window_stops_at_the_poll_and_each_exact_fuel_boundary() {
    let code = wire(&vec![float(BinaryFloatOp::Add, 0, 0, 1); 12]);
    for counted in [true, false] {
        for (cancel, limit) in [(true, 255), (false, 255), (false, 256), (false, 257)] {
            let mut s = float_frame(&code, &[0.0, 1.0]);
            s.global_instruction_count = 247;
            s.config.count_instructions = counted;
            s.config.max_instructions = limit;
            s.config.cancel_flag = Some(Arc::new(AtomicBool::new(cancel)));
            let error = dispatch_loop_table(&mut s).unwrap_err();
            let expected_limit = if cancel { 0 } else { limit };
            assert!(
                matches!(error, InterpreterError::InstructionLimitExceeded { count, limit: actual }
                if count == limit + 1 && actual == expected_limit)
            );
            assert_eq!(s.pc() as u64, (limit - 247) * 4);
            assert_eq!(s.get_reg(Reg(0)).as_f64(), (limit - 247) as f64);
        }
    }
}

#[test]
fn a_scalar_window_crosses_only_an_unobservable_poll_and_never_wraps() {
    let code = wire(&std::array::from_fn::<_, 8, _>(|_| float(BinaryFloatOp::Add, 0, 0, 1)));
    for charged in 249..=255 {
        for blocked in 0..=5 {
            let mut s = float_frame(&code, &[0.0, 1.0]);
            s.config.timeout_ms = 0;
            s.config.cancel_flag = None;
            s.config.max_instructions = 0;
            s.global_instruction_count = charged;
            match blocked {
                0 => {}
                1 => s.config.cancel_flag = Some(Arc::new(AtomicBool::new(false))),
                2 => s.dispatch_deadline = Some(std::time::Instant::now()),
                3 => s.config.timeout_ms = 1,
                4 => s.config.max_instructions = charged + 6,
                _ => s.global_instruction_count = u64::MAX - (255 - charged),
            }
            let before = s.global_instruction_count;
            if blocked == 0 {
                assert!(run(&mut s, &code, 0));
                assert_eq!(s.global_instruction_count, before + 7);
                assert_eq!(s.pc() as usize, code.len());
                assert_eq!(s.get_reg(Reg(0)).as_f64(), 8.0);
            } else {
                assert!(!run(&mut s, &code, 0));
                assert_eq!(s.global_instruction_count, before);
                assert_eq!(s.pc(), 0);
                assert_eq!(s.get_reg(Reg(0)).as_f64(), 0.0);
            }
        }
    }
}
