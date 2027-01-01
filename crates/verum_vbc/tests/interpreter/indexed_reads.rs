//! Compare all live and scratch slots, including the exact first untouched PC,
//! against the ordinary handlers. No execution counters in production code.
use super::{FunctionId, InterpreterState, Reg, TypeId, TypeRef, Value, ValueDef, prepare};
use crate::{
    FunctionDescriptor, Instruction as I, VbcModule,
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::BinaryIntOp,
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterError, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, validate_frame_parameter_convention},
    },
    serialize::serialize_module,
};
use verum_common::List;

const SLOTS: u16 = 20;
const ID: FunctionId = FunctionId(0);

fn code() -> List<I> {
    let mut sequence = List::new();
    // A pair of owners, two different index expressions, and reuse of scratch
    // slots before each result is consumed. No register keeps a computed index.
    for (lane, base, owner) in [(0, 2, 0), (1, 2, 1), (2, 3, 0), (3, 3, 1)] {
        sequence.extend([
            I::LoadI {
                dst: Reg(5),
                value: 2,
            },
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(6),
                a: Reg(base),
                b: Reg(5),
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(5),
                a: Reg(6),
                b: Reg(4),
            },
            I::GetE {
                dst: Reg(6),
                arr: Reg(owner),
                idx: Reg(5),
            },
            I::CloneTyped {
                dst: Reg(5),
                src: Reg(6),
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            },
            I::Mov {
                dst: Reg(10 + lane),
                src: Reg(5),
            },
        ]);
    }
    sequence.push(I::Ret { value: Reg(13) });
    sequence
}

fn words(state: &mut InterpreterState, kind: TypeId, fields: &[Value]) -> Value {
    let object = state
        .heap
        .alloc_with_init(kind, size_of_val(fields), |bytes| {
            for (slot, field) in bytes.chunks_exact_mut(size_of::<Value>()).zip(fields) {
                slot.copy_from_slice(&field.bits().to_ne_bytes());
            }
        })
        .unwrap();
    Value::from_ptr(object.as_ptr())
}

fn list(state: &mut InterpreterState, first: f64) -> Value {
    let data = words(
        state,
        TypeId::UNIT,
        &[
            Value::from_f64(first),
            Value::from_f64(first + 1.),
            Value::from_f64(first + 2.),
        ],
    );
    words(
        state,
        TypeId::LIST,
        &[Value::from_i64(3), Value::from_i64(3), data],
    )
}

fn frame(sequence: &[I]) -> Interpreter {
    let mut module = VbcModule::new("indexed".into());
    let mut f = FunctionDescriptor::new(module.intern_string("read"));
    f.id = ID;
    f.register_count = SLOTS;
    f.return_type = TypeRef::Concrete(TypeId::FLOAT);
    encode_instructions_with_fixup(sequence, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32;
    module.add_function(f);
    module.header.function_table_count = 1;
    let mut vm = InterpreterImage::decode(&serialize_module(&module).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let state = &mut vm.state;
    assert!(!state.transient.enter(0, &state.module));
    state.call_stack.push_frame(ID, SLOTS, 0, Reg(0)).unwrap();
    state.registers.push_frame(SLOTS);
    validate_frame_parameter_convention(state).unwrap();
    state.config.count_instructions = false;
    state.global_instruction_count = 1;
    let a = list(state, 10.);
    let b = list(state, 20.);
    state.set_reg(Reg(0), a);
    state.set_reg(Reg(1), b);
    for (reg, n) in [(2, 1), (3, 0), (4, 0)] {
        state.set_reg(Reg(reg), Value::from_i64(n));
    }
    vm
}

fn slots(state: &InterpreterState) -> List<Value> {
    (0..SLOTS).map(|r| state.get_reg(Reg(r))).collect()
}

fn assert_slots(state: &InterpreterState, expected: &[Value]) {
    for (i, value) in expected.iter().enumerate() {
        assert_eq!(
            state.get_reg(Reg(i as u16)).bits(),
            value.bits(),
            "slot {i}"
        );
    }
}

fn ordinary(state: &mut InterpreterState) -> Result<(), InterpreterError> {
    let pc = state.pc();
    let opcode = state.module.bytecode[pc as usize];
    state.set_pc(pc + 1);
    DISPATCH_TABLE[opcode as usize](state).map(|_| ())
}

fn compare(state: &mut InterpreterState, steps: usize) {
    let initial = slots(state);
    let pc = state.pc();
    for _ in 0..steps {
        ordinary(state).unwrap();
    }
    let expected = slots(state);
    let successor = state.pc();
    for (i, &value) in initial.iter().enumerate() {
        state.set_reg(Reg(i as u16), value);
    }
    state.set_pc(pc);
    state.global_instruction_count = 1;
    let image = state.module.clone();
    assert!(super::super::run(state, &image.bytecode, pc as usize));
    assert_eq!(state.global_instruction_count, steps as u64);
    assert_eq!(state.pc(), successor);
    assert_slots(state, &expected);
}

fn refused(state: &mut InterpreterState) {
    let image = state.module.clone();
    let initial = slots(state);
    let (pc, count) = (state.pc(), state.global_instruction_count);
    assert!(!super::run(state, &image.bytecode, pc as usize, 0));
    assert_eq!((state.pc(), state.global_instruction_count), (pc, count));
    assert_slots(state, &initial);
}

fn joined_reads() -> List<I> {
    use crate::instruction::BinaryFloatOp::*;
    let mut ops = code();
    ops.pop();
    let expr = |op, dst, a, b| I::BinaryF {
        op,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    };
    let retire = |src| I::DropTyped {
        src: Reg(src),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    ops.extend([
        expr(Mul, 10, 10, 11),
        expr(Sub, 14, 10, 12),
        expr(Add, 15, 13, 17),
        expr(Div, 15, 15, 14),
        I::Mov {
            dst: Reg(18),
            src: Reg(15),
        },
        retire(11),
        retire(11),
        retire(13),
        I::Jmp { offset: 2 },
        I::LoadI {
            dst: Reg(19),
            value: 77,
        },
        I::Ret { value: Reg(18) },
    ]);
    ops
}

fn compare_joined(
    actual: &mut InterpreterState,
    ordinary_state: &mut InterpreterState,
    count: u64,
    limit: u64,
    input: Value,
    steps: u64,
) {
    for state in [&mut *actual, &mut *ordinary_state] {
        state.set_pc(0);
        state.global_instruction_count = count;
        state.config.max_instructions = limit;
        state.set_reg(Reg(17), input);
    }
    for _ in 0..steps {
        ordinary(ordinary_state).unwrap();
    }
    let image = actual.module.clone();
    assert!(super::super::run(actual, &image.bytecode, 0));
    assert_eq!(actual.pc(), ordinary_state.pc());
    assert_eq!(actual.global_instruction_count, count + (steps - 1));
    for r in 0..SLOTS {
        // The list owners in the two interpreter heaps have different addresses.
        if r >= 2 {
            assert_eq!(
                actual.get_reg(Reg(r)).bits(),
                ordinary_state.get_reg(Reg(r)).bits(),
                "r{r}"
            );
        }
        assert_eq!(
            actual.registers.get_generation_epoch(u32::from(r)),
            ordinary_state.registers.get_generation_epoch(u32::from(r)),
            "retirement of r{r}"
        );
    }
}

#[test]
fn read_results_feed_only_affordable_float_steps_preserving_every_retirement() {
    let sequence = joined_reads();
    let mut vm = frame(&sequence);
    let mut reference = frame(&sequence);
    let input = Value::from_f64(0.5);
    let mut compare = |count, limit, steps| {
        compare_joined(
            &mut vm.state,
            &mut reference.state,
            count,
            limit,
            input,
            steps,
        )
    };
    for limit in 24..33 {
        compare(1, limit, 24);
    }
    compare(224, 0, 24);
    compare(u64::MAX - 23, 0, 24);
    compare(223, 255, 33);
    compare(1, 33, 33);
    assert_eq!(vm.state.get_reg(Reg(18)).as_f64(), 20.5 / 254.);
}

#[test]
fn failed_float_operand_exits_at_first_float_without_writing_or_retiring_any_suffix() {
    let sequence = joined_reads();
    for input in [
        Value::from_i64(9),
        Value::from_f64(f64::NAN),
        Value::cbgr_regref(10, 0, false),
    ] {
        let mut vm = frame(&sequence);
        let mut reference = frame(&sequence);
        let s = &mut vm.state;
        let r = &mut reference.state;
        compare_joined(s, r, 1, 0, Value::from_f64(0.5), 33);
        compare_joined(s, r, 1, 0, input, 24);
        assert_eq!(s.get_reg(Reg(10)).as_f64(), 12.);
        assert_eq!(s.get_reg(Reg(11)).as_f64(), 22.);
        // A failed value guard only removes the continuation hint. The
        // read plan stays warm, even after the input changes back.
        compare_joined(s, r, 1, 0, Value::from_f64(0.5), 24);
    }
}

#[test]
fn a_live_float_reference_observes_the_write_after_the_indexed_exit() {
    use crate::interpreter::dispatch_table::dispatch_loop_table;

    let sequence = joined_reads();
    let mut vm = frame(&sequence);
    let mut reference = frame(&sequence);
    let (s, r) = (&mut vm.state, &mut reference.state);
    compare_joined(s, r, 1, 0, Value::from_f64(0.5), 33);
    let generation = s.registers.get_generation(10);
    assert_eq!(generation, r.registers.get_generation(10));
    let alias = Value::cbgr_regref(10, generation, false);
    compare_joined(s, r, 1, 0, alias, 24);
    assert_eq!(s.get_reg(Reg(10)).as_f64(), 12.);
    assert_eq!(s.registers.get_generation(10), generation);

    // The reference remains live. MulF writes 12 * 22 into r10 before AddF
    // dereferences r17. A snapshot at either entry would read a different value.
    // Hand the manually stepped prefix back to the ordinary dispatch loop.
    s.transient.leave(false);
    r.transient.leave(false);
    r.global_instruction_count = 24;
    r.config.count_instructions = true;
    let expected = dispatch_loop_table(r).unwrap();
    let actual = dispatch_loop_table(s).unwrap();
    assert_eq!(expected.as_f64(), (20. + 12. * 22.) / 254.);
    assert_eq!(actual.bits(), expected.bits());
    assert_eq!(s.global_instruction_count, 34);
    assert_eq!(s.global_instruction_count, r.global_instruction_count);
}

#[test]
fn stale_reference_at_the_indexed_exit_preserves_the_wire_budget_and_first_fault() {
    use crate::interpreter::{CbgrTarget, CbgrViolationKind, dispatch_table::dispatch_loop_table};

    let mut sequence = List::from(vec![
        I::LoadF {
            dst: Reg(10),
            value: 1.,
        },
        I::Ref {
            dst: Reg(17),
            src: Reg(10),
        },
        I::DropTyped {
            src: Reg(10),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
    ]);
    sequence.extend(joined_reads());
    // Three setup instructions, 24 indexed reads/transfers, then Mul and
    // Sub. Add is the first instruction that actually reads the old borrow.
    for limit in [29, 30, 0] {
        for (warm, counted) in [(false, true), (false, false), (true, false)] {
            let mut vm = frame(&sequence);
            let s = &mut vm.state;
            let module = s.module.clone();
            let mut pc = 0;
            for _ in 0..3 {
                decode_instruction(&module.bytecode, &mut pc).unwrap();
            }
            let entry = pc;
            if warm {
                s.set_reg(Reg(17), Value::from_f64(0.5));
                s.set_pc(entry as u32);
                assert!(super::run(s, &module.bytecode, entry, 0));
                assert_eq!(s.global_instruction_count, 33);
            }
            for _ in 0..26 {
                decode_instruction(&module.bytecode, &mut pc).unwrap();
            }
            let add_pc = pc;
            assert!(matches!(
                decode_instruction(&module.bytecode, &mut pc).unwrap(),
                I::BinaryF {
                    op: crate::instruction::BinaryFloatOp::Add,
                    ..
                }
            ));

            s.transient.leave(false);
            s.set_pc(0);
            s.global_instruction_count = 0;
            s.config.cbgr_enabled = true;
            s.config.count_instructions = counted;
            s.config.max_instructions = limit;
            s.set_reg(Reg(15), Value::from_f64(99.));
            let generation = s.registers.get_generation(10);
            let error = dispatch_loop_table(s).unwrap_err();
            if limit == 29 {
                assert!(matches!(
                    error,
                    InterpreterError::InstructionLimitExceeded {
                        count: 30,
                        limit: 29
                    }
                ));
                assert_eq!(s.pc() as usize, add_pc);
            } else {
                let InterpreterError::CbgrPanic { failure, .. } = error else {
                    panic!("unexpected fault: {error:?}")
                };
                assert_eq!(failure.kind, CbgrViolationKind::GenerationMismatch);
                assert_eq!(failure.target, CbgrTarget::Register(10));
                assert_eq!(failure.expected, Some(u64::from(generation)));
                assert_eq!(failure.actual, Some(u64::from(generation + 1)));
                assert_eq!(s.pc() as usize, pc);
            }
            assert_eq!(s.global_instruction_count, 30);
            assert_eq!(s.get_reg(Reg(10)).as_f64(), 264.);
            assert_eq!(s.get_reg(Reg(14)).as_f64(), 254.);
            assert_eq!(s.get_reg(Reg(15)).as_f64(), 99.);
            assert_eq!(s.get_reg(Reg(11)).as_f64(), 22.);
        }
    }
}

#[test]
fn a_direct_callback_ends_the_read_region_before_its_original_opcode() {
    let mut sequence = joined_reads();
    sequence.insert(
        24,
        I::Call {
            dst: Reg(17),
            func_id: ID.0,
            args: crate::instruction::RegRange::new(Reg(0), 0),
        },
    );
    let mut vm = frame(&sequence);
    let s = &mut vm.state;
    s.turn_yielded = true;
    refused(s);
    s.turn_yielded = false;
    s.task_may_suspend = true;
    refused(s);
    s.task_may_suspend = false;
    s.set_reg(Reg(17), Value::from_f64(0.5));
    compare(s, 24);
    assert_eq!(s.call_stack.depth(), 1);
    let mut pc = s.pc() as usize;
    assert!(matches!(
        decode_instruction(&s.module.bytecode, &mut pc),
        Ok(I::Call { .. })
    ));
}

#[test]
fn a_join_needs_a_value_edge_and_cannot_skip_an_intervening_store() {
    let linked = |seq: &[I]| {
        let mut bytes = Default::default();
        encode_instructions_with_fixup(seq, &mut bytes);
        prepare(&bytes, 0, SLOTS).unwrap().continuation.is_some()
    };
    let mut sequence = joined_reads();
    assert!(linked(&sequence));
    sequence.insert(
        24,
        I::SetE {
            arr: Reg(0),
            idx: Reg(2),
            value: Reg(10),
        },
    );
    assert!(!linked(&sequence));
    sequence.remove(24);
    for step in &mut sequence.as_mut_slice()[24..28] {
        let I::BinaryF { a, b, .. } = step else {
            unreachable!()
        };
        *a = Reg(16);
        *b = Reg(17);
    }
    assert!(!linked(&sequence));
    let mut vm = frame(&joined_reads());
    let s = &mut vm.state;
    s.grad_recording = true;
    refused(s);
    s.grad_recording = false;
    s.config.count_instructions = true;
    refused(s);
    s.config.count_instructions = false;
    s.config.typed_copy_limits.max_work = 0;
    refused(s);
}

#[test]
fn region_shares_addresses_and_live_lists_and_preserves_scratch_slots() {
    let mut vm = frame(&code());
    let s = &mut vm.state;
    let plan = prepare(&s.module.bytecode, 0, SLOTS).unwrap();
    assert_eq!(plan.steps, 24);
    assert_eq!(plan.owners.len(), 2);
    assert_eq!(
        plan.values
            .iter()
            .filter(|v| matches!(v, ValueDef::Arithmetic(..)))
            .count(),
        4
    );
    assert_eq!(
        plan.values
            .iter()
            .filter(|v| matches!(v, ValueDef::Read(..)))
            .count(),
        4
    );
    compare(s, 24);
    assert_eq!(s.get_reg(Reg(13)).as_f64(), 20.);
    // A second visit must use current owners. Equal List values are legal.
    let new = list(s, 70.);
    s.set_reg(Reg(0), new);
    s.set_reg(Reg(1), new);
    s.set_pc(0);
    compare(s, 24);
    assert_eq!(s.get_reg(Reg(10)).as_f64(), 72.);
}

#[test]
fn a_warm_plan_reborrows_the_backing_of_the_same_list_after_a_store() {
    let mut sequence = code();
    sequence.insert(
        24,
        I::SetF {
            obj: Reg(0),
            field_idx: 2,
            value: Reg(18),
        },
    );
    let mut vm = frame(&sequence);
    let s = &mut vm.state;
    let owner = s.get_reg(Reg(0));
    compare(s, 24);
    assert_eq!(s.get_reg(Reg(10)).as_f64(), 12.);
    let replacement = words(s, TypeId::UNIT, &[Value::from_f64(71.); 3]);
    s.set_reg(Reg(18), replacement);
    ordinary(s).unwrap();
    s.set_pc(0);
    compare(s, 24);
    assert_eq!(s.get_reg(Reg(0)).bits(), owner.bits());
    assert_eq!(s.get_reg(Reg(10)).as_f64(), 71.);

    // Leave the header and logical length unchanged but replace the payload
    // with one too small for the capacity. Fail before publishing any slot.
    let short = words(s, TypeId::UNIT, &[Value::from_f64(19.)]);
    s.set_reg(Reg(18), short);
    ordinary(s).unwrap();
    s.set_pc(0);
    refused(s);
    for _ in 0..3 {
        ordinary(s).unwrap();
    }
    assert!(matches!(
        ordinary(s),
        Err(InterpreterError::Panic { message }) if message.contains("capacity exceeds")
    ));
}

#[test]
fn an_index_read_through_a_copy_is_checked_before_reusing_its_register() {
    let mut sequence = code();
    sequence.truncate(4);
    sequence.extend([
        I::CloneTyped {
            dst: Reg(7),
            src: Reg(6),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::Mov {
            dst: Reg(8),
            src: Reg(7),
        },
        I::GetE {
            dst: Reg(6),
            arr: Reg(0),
            idx: Reg(8),
        },
        I::Ret { value: Reg(6) },
    ]);
    let mut vm = frame(&sequence);
    let s = &mut vm.state;
    let owner = |s: &mut InterpreterState, index| {
        let data = words(
            s,
            TypeId::UNIT,
            &[Value::from_f64(71.), Value::unit(), index],
        );
        words(
            s,
            TypeId::LIST,
            &[Value::from_i64(3), Value::from_i64(3), data],
        )
    };
    let valid = owner(s, Value::from_i64(0));
    s.set_reg(Reg(0), valid);
    compare(s, 7);
    assert_eq!(s.get_reg(Reg(6)).as_f64(), 71.);
    assert_eq!(s.get_reg(Reg(8)).try_as_i64(), Some(0));
    s.set_pc(0);
    // Both would decode to the valid index zero if their tags were ignored.
    for invalid in [Value::from_f64(0.), Value::from_bool(false)] {
        let bad = owner(s, invalid);
        s.set_reg(Reg(0), bad);
        refused(s);
    }
    s.set_reg(Reg(0), valid);
    s.set_reg(Reg(4), Value::from_f64(0.));
    refused(s);
}

#[test]
fn redefinitions_get_distinct_value_numbers_and_keep_the_prefix_charge() {
    let mut sequence = code();
    sequence.insert(
        0,
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
    );
    sequence.insert(
        7,
        I::LoadI {
            dst: Reg(2),
            value: 0,
        },
    );
    let mut vm = frame(&sequence);
    compare(&mut vm.state, 26);
    assert_eq!(vm.state.get_reg(Reg(10)).as_f64(), 12.);
    assert_eq!(vm.state.get_reg(Reg(11)).as_f64(), 20.);
}

#[test]
fn a_jump_into_the_region_never_uses_values_from_a_different_entry() {
    let mut sequence = code();
    sequence.insert(
        0,
        I::JmpIf {
            cond: Reg(18),
            offset: 7,
        },
    );
    let mut vm = frame(&sequence);
    let state = &mut vm.state;
    state.set_reg(Reg(18), Value::from_bool(false));
    ordinary(state).unwrap();
    compare(state, 24);
    state.set_reg(Reg(18), Value::from_bool(true));
    state.set_reg(Reg(10), Value::from_f64(123.));
    state.set_pc(0);
    ordinary(state).unwrap();
    compare(state, 18);
    assert_eq!(state.get_reg(Reg(10)).as_f64(), 123.);
}

#[test]
fn fallback_preserves_the_first_failed_read_including_prior_successes() {
    let mut vm = frame(&code());
    let s = &mut vm.state;
    compare(s, 24);
    let backing = words(s, TypeId::UNIT, &[Value::from_f64(9.); 3]);
    let short = words(
        s,
        TypeId::LIST,
        &[Value::from_i64(2), Value::from_i64(3), backing],
    );
    s.set_reg(Reg(1), short);
    s.set_reg(Reg(10), Value::unit());
    s.set_pc(0);
    refused(s);
    for _ in 0..9 {
        ordinary(s).unwrap();
    }
    let mut pc = s.pc() as usize;
    assert!(matches!(
        decode_instruction(&s.module.bytecode, &mut pc),
        Ok(I::GetE { arr: Reg(1), .. })
    ));
    assert!(matches!(
        ordinary(s),
        Err(InterpreterError::IndexOutOfBounds {
            index: 2,
            length: 2
        })
    ));
    assert_eq!(s.pc() as usize, pc);
    assert_eq!(s.get_reg(Reg(10)).as_f64(), 12.);
}

#[test]
fn refusals_cover_limits_observers_and_operand_envelopes_on_a_warm_plan() {
    let mut vm = frame(&code());
    let s = &mut vm.state;
    compare(s, 24);
    s.set_pc(0);
    s.global_instruction_count = 1;
    for limit in 1..24 {
        s.config.max_instructions = limit;
        refused(s);
    }
    s.config.max_instructions = 24;
    compare(s, 24);
    s.set_pc(0);
    s.config.max_instructions = 0;
    s.global_instruction_count = 233;
    refused(s);
    s.global_instruction_count = 1;
    s.config.typed_copy_limits.max_work = 0;
    refused(s);
    s.config.typed_copy_limits.max_work = 1;
    s.grad_recording = true;
    refused(s);
    s.grad_recording = false;
    s.config.count_instructions = true;
    refused(s);
    s.config.count_instructions = false;
    s.call_stack.current_mut().unwrap().operand_end = 10;
    refused(s);
    s.call_stack.current_mut().unwrap().operand_end = u32::MAX;
    let saved = s.transient.enter(1, &s.module);
    refused(s);
    s.transient.leave(saved);
    s.task_may_suspend = true;
    refused(s);
}

#[test]
fn cached_reads_decline_references_stale_images_and_boxed_arithmetic() {
    let mut vm = frame(&code());
    let s = &mut vm.state;
    compare(s, 24);
    s.set_pc(0);
    let owner = s.get_reg(Reg(0));
    s.set_reg(
        Reg(0),
        Value::cbgr_regref(1, s.registers.get_generation(1).wrapping_add(1), false),
    );
    refused(s);
    s.set_reg(Reg(0), owner);
    let ptr = owner.as_ptr::<u8>() as usize;
    s.cbgr_mutable_ptrs.insert(ptr);
    refused(s);
    s.cbgr_mutable_ptrs.remove(&ptr);
    for input in [i64::MAX, crate::value::MAX_SMALL_INT, -1] {
        s.set_reg(Reg(2), Value::from_i64(input));
        refused(s);
    }
    s.set_reg(Reg(2), Value::from_i64(1));
    s.module = frame(&code()).state.module.clone();
    refused(s);
}

#[test]
fn invalid_owner_alias_and_mutation_cannot_extend_a_read_region() {
    let mut alias = code();
    alias[5] = I::Mov {
        dst: Reg(0),
        src: Reg(5),
    };
    let mut vm = frame(&alias);
    refused(&mut vm.state);
    let mut mutation = code();
    mutation.insert(
        6,
        I::SetE {
            arr: Reg(1),
            idx: Reg(3),
            value: Reg(10),
        },
    );
    let mut vm = frame(&mutation);
    refused(&mut vm.state);
    let mut dependent = code();
    dependent[4] = I::CloneTyped {
        dst: Reg(5),
        src: Reg(6),
        type_ref: TypeRef::Concrete(TypeId::TEXT),
    };
    let mut vm = frame(&dependent);
    refused(&mut vm.state);
}

fn field_reads(affine: bool) -> List<I> {
    let mut sequence = List::new();
    for (carrier, temp, result) in [(4, 5, 10), (6, 7, 11)] {
        sequence.push(I::GetF {
            dst: Reg(carrier),
            obj: Reg(0),
            field_idx: 1,
        });
        let idx = if affine {
            sequence.extend([
                I::LoadI {
                    dst: Reg(temp),
                    value: 2,
                },
                I::BinaryI {
                    op: BinaryIntOp::Mul,
                    dst: Reg(result),
                    a: Reg(3),
                    b: Reg(temp),
                },
                I::BinaryI {
                    op: BinaryIntOp::Add,
                    dst: Reg(temp),
                    a: Reg(result),
                    b: Reg(2),
                },
            ]);
            Reg(temp)
        } else {
            Reg(2)
        };
        sequence.push(I::GetE {
            dst: Reg(result),
            arr: Reg(carrier),
            idx,
        });
    }
    sequence.extend([
        I::BinaryF {
            op: crate::instruction::BinaryFloatOp::Mul,
            dst: Reg(4),
            a: Reg(10),
            b: Reg(11),
        },
        I::Ret { value: Reg(4) },
    ]);
    sequence
}

fn project(state: &mut InterpreterState, values: Value) -> Value {
    let record = words(state, TypeId(4242), &[Value::unit(), values]);
    state.set_reg(Reg(0), record);
    record
}

#[test]
fn projected_regions_read_once_and_publish_both_operands_and_every_scratch_slot() {
    for (affine, steps) in [(false, 4), (true, 10)] {
        let mut vm = frame(&field_reads(affine));
        let s = &mut vm.state;
        let plan = prepare(&s.module.bytecode, 0, SLOTS).unwrap();
        assert_eq!(plan.owners.len(), 1);
        assert_eq!(
            plan.values
                .iter()
                .filter(|v| matches!(v, ValueDef::Field(_)))
                .count(),
            1
        );
        assert_eq!(
            plan.values
                .iter()
                .filter(|v| matches!(v, ValueDef::Read(..)))
                .count(),
            1
        );
        for bits in [
            (-0.0_f64).to_bits(),
            0x7ff0_0000_0000_0001,
            4.25_f64.to_bits(),
        ] {
            let data = words(s, TypeId::UNIT, &[Value::unit(), Value::from_bits(bits)]);
            let items = words(
                s,
                TypeId::LIST,
                &[Value::from_i64(2), Value::from_i64(2), data],
            );
            project(s, items);
            s.set_pc(0);
            compare(s, steps);
            assert_eq!(s.get_reg(Reg(4)).bits(), items.bits());
            assert_eq!(s.get_reg(Reg(6)).bits(), items.bits());
            for r in [10, 11] {
                assert_eq!(s.get_reg(Reg(r)).bits(), bits);
            }
            let mut at = s.pc() as usize;
            assert!(matches!(
                decode_instruction(&s.module.bytecode, &mut at),
                Ok(I::BinaryF {
                    a: Reg(10),
                    b: Reg(11),
                    ..
                })
            ));
        }
    }
}

#[test]
fn a_projected_visit_cannot_reuse_a_reference_to_its_own_output_or_a_stale_caller() {
    let mut vm = frame(&field_reads(false));
    let s = &mut vm.state;
    let items = s.get_reg(Reg(0));
    let record = project(s, items);
    s.call_stack.push_frame(ID, SLOTS, 0, Reg(0)).unwrap();
    s.registers.push_frame(SLOTS);
    validate_frame_parameter_convention(s).unwrap();
    let borrowed = Value::cbgr_regref(0, s.registers.get_generation(0), false);
    s.set_reg(Reg(0), borrowed);
    s.set_reg(Reg(2), Value::from_i64(1));
    compare(s, 4);
    s.set_pc(0);
    s.registers.bump_generation(0);
    s.registers.set_absolute(0, record);
    refused(s);
    // The first GetE would change the receiver of the second GetF.
    let alias = s.reg_base() + 10;
    s.set_reg(Reg(10), record);
    s.set_reg(
        Reg(0),
        Value::cbgr_regref(alias, s.registers.get_generation(alias), true),
    );
    refused(s);
    ordinary(s).unwrap();
    ordinary(s).unwrap();
    assert_eq!(s.get_reg(Reg(10)).try_as_f64(), Some(11.0));
    assert!(matches!(ordinary(s), Err(InterpreterError::NullPointer)));
}

#[test]
fn projected_misses_preserve_first_fault_and_all_observation_boundaries() {
    let mut vm = frame(&field_reads(true));
    let s = &mut vm.state;
    let items = s.get_reg(Reg(0));
    let record = project(s, items);
    compare(s, 10);
    s.set_pc(0);
    s.global_instruction_count = 1;
    for limit in 1..10 {
        s.config.max_instructions = limit;
        refused(s);
    }
    s.config.max_instructions = 10;
    compare(s, 10);
    s.set_pc(0);
    s.config.max_instructions = 0;
    for count in 247..=255 {
        s.global_instruction_count = count;
        refused(s);
    }
    s.global_instruction_count = 1;
    s.config.count_instructions = true;
    refused(s);
    s.config.count_instructions = false;
    s.grad_recording = true;
    refused(s);
    s.grad_recording = false;
    s.call_stack.current_mut().unwrap().operand_end = 8;
    refused(s);
    s.call_stack.current_mut().unwrap().operand_end = u32::MAX;
    let mutable = record.as_ptr::<u8>() as usize;
    s.cbgr_mutable_ptrs.insert(mutable);
    refused(s);
    s.cbgr_mutable_ptrs.remove(&mutable);
    let shared = words(s, TypeId::SHARED, &[Value::unit(), items]);
    project(s, shared);
    refused(s);
    let raw = words(
        s,
        TypeId::LIST,
        &[Value::from_i64(1), Value::from_i64(1), Value::from_i64(8)],
    );
    project(s, raw);
    refused(s);
    s.set_reg(Reg(0), record);
    s.set_reg(Reg(2), Value::from_i64(3));
    refused(s);
    for _ in 0..4 {
        ordinary(s).unwrap();
    }
    assert_eq!(s.get_reg(Reg(4)).bits(), items.bits());
    assert!(matches!(
        ordinary(s),
        Err(InterpreterError::IndexOutOfBounds {
            index: 3,
            length: 3
        })
    ));
    s.set_pc(0);
    s.set_reg(Reg(2), Value::from_i64(1));
    compare(s, 10);
    s.set_pc(0);
    s.module = frame(&field_reads(true)).state.module.clone();
    refused(s);
}

#[test]
fn distinct_index_versions_are_checked_independently_even_at_the_same_field() {
    for (at, replacement) in [
        (
            6,
            I::LoadI {
                dst: Reg(7),
                value: 3,
            },
        ),
        (
            7,
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(11),
                a: Reg(2),
                b: Reg(7),
            },
        ),
        (
            4,
            I::GetE {
                dst: Reg(2),
                arr: Reg(4),
                idx: Reg(5),
            },
        ),
    ] {
        let mut sequence = field_reads(true);
        sequence[at] = replacement;
        let mut vm = frame(&sequence);
        let s = &mut vm.state;
        let items = s.get_reg(Reg(0));
        project(s, items);
        let plan = prepare(&s.module.bytecode, 0, SLOTS).unwrap();
        assert_eq!(
            plan.values
                .iter()
                .filter(|d| matches!(d, ValueDef::Read(..)))
                .count(),
            2
        );
        match at {
            4 => refused(s), // second index now depends on a Float
            7 => refused(s), // second index is 1 * 2 + 1, out of bounds
            _ => {
                // Same runtime index for distinct computations on the first
                // visit. Vary the multiplicand before reusing the warm site.
                compare(s, 10);
                s.set_pc(0);
                s.set_reg(Reg(2), Value::from_i64(0));
                s.set_reg(Reg(3), Value::from_i64(1));
                refused(s);
            }
        }
    }
}

#[test]
fn invalid_carriers_and_intervening_effects_are_not_repeated_reads() {
    let original = field_reads(true);
    for (at, replacement) in [
        (
            5,
            I::GetF {
                dst: Reg(6),
                obj: Reg(0),
                field_idx: 0,
            },
        ),
        (
            5,
            I::GetF {
                dst: Reg(6),
                obj: Reg(1),
                field_idx: 1,
            },
        ),
        (
            7,
            I::LoadI {
                dst: Reg(6),
                value: 1,
            },
        ),
        (
            4,
            I::GetE {
                dst: Reg(0),
                arr: Reg(4),
                idx: Reg(5),
            },
        ),
        (
            9,
            I::GetE {
                dst: Reg(11),
                arr: Reg(4),
                idx: Reg(7),
            },
        ),
        (
            6,
            I::SetE {
                arr: Reg(6),
                idx: Reg(2),
                value: Reg(10),
            },
        ),
    ] {
        let mut sequence = original.clone();
        sequence[at] = replacement;
        let mut bytes = Default::default();
        encode_instructions_with_fixup(&sequence, &mut bytes);
        assert!(prepare(&bytes, 0, SLOTS).is_none(), "accepted {sequence:?}");
    }
}

#[test]
fn projected_reads_charge_a_completed_prefix_but_never_assume_one_on_a_side_entry() {
    let mut sequence = field_reads(false);
    sequence.insert(
        0,
        I::Mov {
            dst: Reg(2),
            src: Reg(3),
        },
    );
    sequence.insert(
        0,
        I::JmpIf {
            cond: Reg(19),
            offset: 4,
        },
    );
    let mut vm = frame(&sequence);
    let s = &mut vm.state;
    let items = s.get_reg(Reg(0));
    project(s, items);
    s.set_reg(Reg(19), Value::from_bool(false));
    ordinary(s).unwrap();
    compare(s, 5);
    assert_eq!(s.get_reg(Reg(10)).try_as_f64(), Some(10.));
    s.set_reg(Reg(19), Value::from_bool(true));
    s.set_pc(0);
    s.set_reg(Reg(2), Value::from_i64(2));
    s.set_reg(Reg(10), Value::from_f64(-7.));
    ordinary(s).unwrap();
    refused(s);
    ordinary(s).unwrap();
    ordinary(s).unwrap();
    assert_eq!(s.get_reg(Reg(10)).try_as_f64(), Some(-7.));
    assert_eq!(s.get_reg(Reg(11)).try_as_f64(), Some(12.));
}

#[test]
fn hessian_recording_retains_both_dependencies_on_the_same_element() {
    use crate::interpreter::dispatch_table::handlers::list_storage;
    let mut vm = frame(&field_reads(false));
    let s = &mut vm.state;
    let items = s.get_reg(Reg(0));
    project(s, items);
    compare(s, 4);
    s.set_pc(0);
    list_storage::begin_hessian(s, items).unwrap();
    refused(s);
    let coordinate = s.grad_tape.current_scope().unwrap().wrt[1];
    for _ in 0..4 {
        ordinary(s).unwrap();
    }
    for dst in [10, 11] {
        assert_eq!(
            s.grad_reg_nodes.get(&dst),
            Some(&(coordinate, 11_f64.to_bits()))
        );
    }
}

#[cfg(feature = "codegen")]
#[test]
fn a_source_field_pair_keeps_both_reads_in_the_image_and_instrumented_dispatch() {
    use crate::codegen::{CodegenConfig, VbcCodegen};
    let source = r#"
        type Samples is { items: [Float; 3] };
        fn square(row: &Samples, i: Int) -> Float { row.items[i] * row.items[i] }
        fn probe() -> Float {
            let row = Samples { items: [1.25, 2.5, 4.0] };
            square(&row, 1)
        }
    "#;
    let ast = verum_fast_parser::Parser::new(source)
        .parse_module()
        .unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("read_pair"))
        .compile_module(&ast)
        .unwrap();
    let named = |suffix: &str| {
        module
            .functions
            .iter()
            .find(|f| {
                module
                    .get_string(f.name)
                    .is_some_and(|name| name.ends_with(suffix))
            })
            .unwrap()
    };
    let f = named(".square");
    let start = f.bytecode_offset as usize;
    let code = &module.bytecode[start..start + f.bytecode_length as usize];
    let mut pc = 0;
    let mut pairs = 0;
    while pc < code.len() {
        let start = pc;
        if matches!(decode_instruction(code, &mut pc).unwrap(), I::GetF { .. })
            && super::field_candidate(code, start)
            && let Some(plan) = prepare(code, start, f.register_count)
        {
            // The two projections stay on the wire even when the transient
            // plan also retires their product and the return transfer.
            let mut end = start;
            for _ in 0..2 {
                let I::GetF { dst, .. } = decode_instruction(code, &mut end).unwrap() else {
                    panic!("missing field projection")
                };
                assert!(matches!(
                    decode_instruction(code, &mut end).unwrap(),
                    I::GetE { arr, .. } if arr == dst
                ));
            }
            assert!(matches!(
                decode_instruction(code, &mut end).unwrap(),
                I::BinaryF {
                    op: crate::instruction::BinaryFloatOp::Mul,
                    ..
                }
            ));
            match decode_instruction(code, &mut end).unwrap() {
                I::Mov { .. } => {}
                I::Jmp { offset } => end = end.checked_add_signed(offset as isize).unwrap(),
                other => panic!("unexpected return transfer: {other:?}"),
            }
            assert_eq!(plan.steps, 6);
            assert_eq!(plan.resume as usize, end);
            pairs += 1;
        }
    }
    assert_eq!(pairs, 1);
    let bytes = serialize_module(&module).unwrap();
    let run = |count_instructions| {
        let mut vm = InterpreterImage::decode(&bytes)
            .unwrap()
            .instantiate(InterpreterConfig {
                count_instructions,
                ..InterpreterConfig::default()
            })
            .unwrap();
        let result = vm.execute_function(named(".probe").id).unwrap();
        assert_eq!(result.try_as_f64(), Some(6.25));
        vm.state.global_instruction_count
    };
    assert_eq!(run(false), run(true));
}

fn mixed_reads() -> List<I> {
    use crate::instruction::BinaryFloatOp::*;
    let field = |dst, field_idx| I::GetF {
        dst: Reg(dst),
        obj: Reg(0),
        field_idx,
    };
    let read = |dst, arr, idx| I::GetE {
        dst: Reg(dst),
        arr: Reg(arr),
        idx: Reg(idx),
    };
    let expr = |op, dst, a, b| I::BinaryF {
        op,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    };
    [
        field(5, 0),
        read(6, 5, 2),
        field(5, 0),
        read(7, 5, 3),
        expr(Sub, 5, 6, 7),
        field(7, 1),
        read(6, 7, 3),
        expr(Mul, 7, 5, 6),
        field(5, 1),
        read(6, 5, 3),
        expr(Add, 6, 7, 6),
        I::Mov {
            dst: Reg(9),
            src: Reg(6),
        },
        I::Jmp { offset: 2 },
        I::LoadI {
            dst: Reg(9),
            value: -1,
        },
        I::Ret { value: Reg(9) },
    ]
    .into_iter()
    .collect()
}

#[test]
fn interleaved_fields_and_arithmetic_publish_each_last_version_at_the_branch() {
    let mut vm = frame(&mixed_reads());
    let s = &mut vm.state;
    let plan = prepare(&s.module.bytecode, 0, SLOTS).unwrap();
    assert_eq!(plan.steps, 13);
    assert_eq!(plan.owners.len(), 2);
    assert_eq!(
        plan.values
            .iter()
            .filter(|d| matches!(d, ValueDef::Read(..)))
            .count(),
        3
    );
    let left = s.get_reg(Reg(0));
    let right = s.get_reg(Reg(1));
    let generation = s.registers.get_generation_epoch(6);
    s.set_reg(Reg(12), Value::cbgr_regref(6, generation.0, false));
    for (second, expected) in [(right, 40.), (left, 20.), (right, 40.)] {
        let record = words(s, TypeId(4242), &[left, second]);
        s.set_reg(Reg(0), record);
        s.set_pc(0);
        compare(s, 13);
        assert_eq!(s.get_reg(Reg(9)).as_f64(), expected);
        assert_eq!(s.get_reg(Reg(5)).bits(), second.bits());
        assert_eq!(s.registers.get_generation_epoch(6), generation);
    }
}

#[test]
fn a_late_mixed_failure_leaves_the_whole_transaction_for_dispatch() {
    let mut vm = frame(&mixed_reads());
    let s = &mut vm.state;
    let left = s.get_reg(Reg(0));
    let right = s.get_reg(Reg(1));
    let record = words(s, TypeId(4242), &[left, right]);
    s.set_reg(Reg(0), record);
    compare(s, 13);
    s.set_pc(0);
    s.global_instruction_count = 1;
    for limit in 1..13 {
        s.config.max_instructions = limit;
        refused(s);
    }
    s.config.max_instructions = 13;
    compare(s, 13);
    s.set_pc(0);
    s.config.max_instructions = 0;
    s.global_instruction_count = super::POLL_MASK - 11;
    refused(s);
    s.global_instruction_count = 1;
    s.set_reg(Reg(6), Value::unit());
    let addr = right.as_ptr::<u8>() as usize;
    s.cbgr_mutable_ptrs.insert(addr);
    refused(s);
    s.cbgr_mutable_ptrs.remove(&addr);
    // Separate List headers over the same allocation may have different
    // initialized lengths. The second owner must not inherit the first's.
    let backing = words(s, TypeId::UNIT, &[Value::from_f64(3.), Value::from_f64(9.)]);
    let make = |s: &mut InterpreterState, len| {
        words(
            s,
            TypeId::LIST,
            &[Value::from_i64(len), Value::from_i64(2), backing],
        )
    };
    let long = make(s, 2);
    let empty = make(s, 0);
    let broken = words(s, TypeId(4242), &[long, empty]);
    s.set_reg(Reg(0), broken);
    refused(s);
    for _ in 0..6 {
        ordinary(s).unwrap();
    }
    assert_eq!(s.get_reg(Reg(5)).as_f64(), 6.);
    assert_eq!(s.get_reg(Reg(7)).bits(), empty.bits());
    assert!(matches!(
        ordinary(s),
        Err(InterpreterError::IndexOutOfBounds {
            index: 0,
            length: 0
        })
    ));
}

#[test]
fn read_and_float_publication_observe_only_their_own_crossing() {
    use std::sync::{Arc, atomic::AtomicBool};
    use std::time::{Duration, Instant};
    let sequence = joined_reads();
    let mut vm = frame(&sequence);
    let mut reference = frame(&sequence);
    let input = Value::from_f64(0.5);
    let s = &mut vm.state;
    let live = Instant::now() + Duration::from_secs(60);
    for stop in [None, Some(false), Some(true)] {
        s.dispatch_deadline = Some(if stop.is_none() { Instant::now() } else { live });
        s.config.cancel_flag = stop.map(|v| Arc::new(AtomicBool::new(v)));
        // The read itself reaches instruction 256. Even a clear external
        // cancellation token requires a dispatch at the exact poll site.
        s.set_pc(0);
        s.global_instruction_count = 233;
        refused(s);
        // Only the dependent suffix reaches the poll. The prefix remains
        // committed, including scratch slots used on the ordinary path.
        compare_joined(s, &mut reference.state, 224, 0, input, 24);
    }
    s.dispatch_deadline = Some(live);
    s.config.cancel_flag = None;
    for count in 224..=248 {
        compare_joined(s, &mut reference.state, count, count + 32, input, 33);
    }
    // One unit of fuel short must still exit at the prefix. Neither this
    // case nor a stop above may invalidate the linked read continuation.
    compare_joined(s, &mut reference.state, 233, 264, input, 24);
    compare_joined(s, &mut reference.state, 233, 265, input, 33);
}

#[test]
fn a_wide_read_exit_preserves_every_version_across_commit_fuel_and_unlink() {
    use crate::instruction::BinaryFloatOp::*;
    let mut sequence = code();
    sequence.pop();
    // Fourteen distinct prefix outputs. The suffix replaces one destination,
    // retires another twice and publishes five values. Together the two stages
    // must preserve seventeen live results on the successful exit.
    for dst in [7, 8, 9, 14, 15, 16, 18, 19] {
        sequence.push(I::Mov {
            dst: Reg(dst),
            src: Reg(5),
        });
    }
    let expr = |op, dst, a, b| I::BinaryF {
        op,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    };
    let retire = || I::DropTyped {
        src: Reg(13),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    sequence.extend([
        expr(Mul, 10, 10, 11),
        expr(Sub, 2, 10, 12),
        expr(Add, 3, 13, 17),
        expr(Div, 4, 3, 2),
        I::Mov {
            dst: Reg(17),
            src: Reg(4),
        },
        retire(),
        retire(),
        I::Ret { value: Reg(17) },
    ]);
    let mut vm = frame(&sequence);
    let mut reference = frame(&sequence);
    let good = Value::from_f64(0.5);
    for (limit, input, steps) in [
        (39, good, 39),
        (38, good, 32),
        (39, good, 39),
        (0, Value::from_bool(false), 32),
        (0, good, 32),
    ] {
        for state in [&mut vm.state, &mut reference.state] {
            for (reg, n) in [(2, 1), (3, 0), (4, 0)] {
                state.set_reg(Reg(reg), Value::from_i64(n));
            }
        }
        compare_joined(&mut vm.state, &mut reference.state, 1, limit, input, steps);
        if steps == 39 {
            assert_eq!(vm.state.get_reg(Reg(17)).as_f64(), 20.5 / 254.);
        } else {
            assert_eq!(vm.state.get_reg(Reg(10)).as_f64(), 12.);
            assert_eq!(vm.state.get_reg(Reg(13)).as_f64(), 20.);
        }
    }
}

#[test]
fn an_empty_success_map_still_retires_each_slot_and_keeps_the_prefix_on_a_miss() {
    use crate::instruction::BinaryFloatOp::Add;
    let mut sequence = List::new();
    sequence.extend([
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        I::BinaryI {
            op: BinaryIntOp::Mul,
            dst: Reg(5),
            a: Reg(2),
            b: Reg(5),
        },
        I::GetE {
            dst: Reg(6),
            arr: Reg(0),
            idx: Reg(5),
        },
        I::GetE {
            dst: Reg(7),
            arr: Reg(0),
            idx: Reg(5),
        },
    ]);
    for (dst, a, b) in [(5, 6, 7), (6, 5, 17), (7, 5, 6), (5, 7, 6)] {
        sequence.push(I::BinaryF {
            op: Add,
            dst: Reg(dst),
            a: Reg(a),
            b: Reg(b),
        });
    }
    for src in [5, 6, 7, 5] {
        sequence.push(I::DropTyped {
            src: Reg(src),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        });
    }
    sequence.push(I::Ret { value: Reg(17) });
    let mut vm = frame(&sequence);
    let mut reference = frame(&sequence);
    for (input, steps) in [(Value::from_f64(0.25), 12), (Value::from_i64(2), 4)] {
        compare_joined(&mut vm.state, &mut reference.state, 1, 0, input, steps);
    }
    assert_eq!(vm.state.get_reg(Reg(6)).as_f64(), 10.);
    assert_eq!(vm.state.get_reg(Reg(7)).as_f64(), 10.);
}

#[test]
fn turn_graph_tracks_projection_and_overwritten_versions_across_the_whole_edge() {
    let vm = frame(&joined_reads());
    let plan = prepare(&vm.state.module.bytecode, 0, SLOTS).unwrap();
    let stable = plan.invariant_lanes([Reg(7), Reg(8), Reg(9), Reg(4)]);
    // Constant 2, two outer indices, two products. Neither the moving
    // offset nor any dependent sum or freshly loaded value is carried.
    assert_eq!(stable.count_ones(), 5);
    for (id, node) in plan.values.iter().enumerate() {
        let marked = stable & (1 << id) != 0;
        match node {
            ValueDef::Literal(_)
            | ValueDef::IntegerInput(Reg(2 | 3))
            | ValueDef::Arithmetic(super::Opcode::MulI, ..) => assert!(marked),
            _ => assert!(!marked),
        }
    }
    // A new definition from any part of the producer/consumer invalidates
    // all descendants even if the physical register happens to be unchanged.
    for i in 0..4 {
        let mut incoming = [Reg(4); 4];
        incoming[i] = Reg(2);
        assert_eq!(plan.invariant_lanes(incoming).count_ones(), 3);
    }
}

#[test]
fn later_float_writes_and_retirements_kill_earlier_integer_versions() {
    for instruction in [
        I::Mov {
            dst: Reg(2),
            src: Reg(15),
        },
        I::DropTyped {
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
    ] {
        let mut ops = joined_reads();
        let at = ops
            .iter()
            .position(|op| matches!(op, I::DropTyped { .. }))
            .unwrap();
        ops.insert(at, instruction);
        let mut bytes = Default::default();
        encode_instructions_with_fixup(&ops, &mut bytes);
        let plan = prepare(&bytes, 0, SLOTS).unwrap();
        assert!(plan.continuation.is_some());
        assert_eq!(plan.invariant_lanes([Reg(4); 4]).count_ones(), 3);
    }
}

#[test]
fn delayed_outputs_cannot_hide_a_rebound_list_or_integer_index() {
    for dst in [0, 1, 2, 3, 4, 17] {
        let mut sequence = joined_reads();
        let I::Mov { dst: output, .. } = &mut sequence[28] else {
            unreachable!()
        };
        *output = Reg(dst);
        let mut bytes = Default::default();
        encode_instructions_with_fixup(&sequence, &mut bytes);
        let plan = prepare(&bytes, 0, SLOTS).unwrap();
        assert!(plan.continuation.is_some());
        // Only r17 is a Float input with a version the next turn can use.
        let edge = super::Backedge::link(&plan, [Reg(7); 4]);
        assert_eq!(edge.is_some(), dst == 17, "r{dst}");
    }
}

#[test]
fn failed_float_restores_only_delayed_slots_before_overlaying_new_reads() {
    use super::{Backedge, Turn, VALUES, execute_slot};
    let mut vm = frame(&joined_reads());
    let s = &mut vm.state;
    let mut plan = prepare(&s.module.bytecode, 0, SLOTS).unwrap();
    let edge = Backedge::link(&plan, [Reg(7), Reg(8), Reg(9), Reg(14)]).unwrap();
    plan.backedge = Some(verum_common::Heap::new(edge));
    let slot = s.transient.indexed_reads.sites.len();
    s.transient
        .indexed_reads
        .sites
        .push(Some((ID, 0, Some(plan))));
    s.set_reg(Reg(17), Value::from_f64(0.5));
    s.set_reg(Reg(18), Value::from_f64(-1.));
    let mut last = [Value::unit(); VALUES];
    let turn = Turn {
        hold: true,
        ..Turn::default()
    };
    assert_eq!(
        execute_slot(s, 0, slot, 0, None, &mut last, turn),
        Some(true)
    );
    assert_eq!(s.get_reg(Reg(14)).as_f64(), 254.);
    assert_eq!(s.get_reg(Reg(18)).as_f64(), -1.);
    let retired = [11, 13].map(|r| s.registers.get_generation_epoch(r));

    // A new projection has overwritten r14, the second prefix reads index
    // zero instead of two, and the Float guard fails on its external input.
    s.set_reg(Reg(14), Value::from_i64(9));
    s.set_reg(Reg(2), Value::from_i64(0));
    s.set_reg(Reg(17), Value::unit());
    s.set_pc(0);
    s.global_instruction_count += 1;
    let mut next = [Value::unit(); VALUES];
    let turn = Turn {
        ready: 0,
        hold: true,
        previous: Some(&last),
    };
    assert_eq!(
        execute_slot(s, 0, slot, 0, None, &mut next, turn),
        Some(false)
    );
    assert_eq!(s.global_instruction_count, 33 + 24);
    assert_eq!(s.get_reg(Reg(14)).try_as_i64(), Some(9));
    assert_eq!(s.get_reg(Reg(10)).as_f64(), 10.);
    assert_eq!(s.get_reg(Reg(11)).as_f64(), 20.);
    for r in [15, 18] {
        assert_eq!(s.get_reg(Reg(r)).as_f64(), 20.5 / 254.);
    }
    assert_eq!(
        retired,
        [11, 13].map(|r| s.registers.get_generation_epoch(r))
    );
    assert!(
        s.transient.indexed_reads.sites[slot]
            .as_ref()
            .unwrap()
            .2
            .as_ref()
            .unwrap()
            .continuation
            .is_none()
    );
}

// Give the evaluator a pre-numbered graph. The planner has separate tests
// covering which definitions may stay private. No boxing is permitted even
// on a late bailout, since the interpreter still owns the original PC.
#[test]
fn integer_versions_stay_private_until_an_observable_exit() {
    use super::{Integer, Opcode, Plan, VALUES};
    use crate::value::ValueTableUsage;

    let mut vm = frame(&code());
    let state = &mut vm.state;
    let hidden = (1 << 3) | (1 << 4);
    let mut plan = Plan {
        private_integers: hidden,
        ..Plan::default()
    };
    plan.values.extend([
        ValueDef::IntegerInput(Reg(2)),
        ValueDef::IntegerInput(Reg(3)),
        ValueDef::Literal((1i64 << 31).to_le_bytes()),
        ValueDef::Arithmetic(Opcode::MulI, Integer(0), Integer(1)),
        ValueDef::Arithmetic(Opcode::AddI, Integer(3), Integer(0)),
        ValueDef::Arithmetic(Opcode::ModI, Integer(4), Integer(2)),
        ValueDef::IntToFloat(Integer(3)),
    ]);
    plan.outputs.extend([(Reg(2), 5), (Reg(3), 6)]);
    let mut lanes = [Value::unit(); VALUES];
    let before = ValueTableUsage::current_thread();
    for (a, b) in [
        (1i64 << 31, 1i64 << 30),
        (-(1 << 32), 1 << 28),
        ((1 << 46) - 1, (1 << 45) + 17),
        (13, -5),
    ] {
        state.set_reg(Reg(2), Value::from_i64(a));
        state.set_reg(Reg(3), Value::from_i64(b));
        let original = slots(state);
        let product = a.wrapping_mul(b);
        let expected = product.wrapping_add(a).wrapping_rem(1 << 31);
        for _ in 0..3 {
            plan.evaluate(state, &mut lanes, None, 0, None).unwrap();
            assert_eq!(lanes[5].try_as_i64(), Some(expected));
            assert_eq!(lanes[6].bits(), Value::from_f64(product as f64).bits());
            assert!(lanes[3].is_unit() && lanes[4].is_unit());
        }
        assert_slots(state, &original);
    }
    state.set_reg(Reg(2), Value::from_i64(1 << 31));
    state.set_reg(Reg(3), Value::from_i64(1 << 30));
    let original = slots(state);
    // A tagged incoming bank cannot supply a private version.
    assert!(
        plan.evaluate(state, &mut lanes, None, 1 << 3, None)
            .is_none()
    );
    // A surviving alias makes the full-width product visible.
    plan.private_integers &= !(1 << 3);
    plan.outputs.push((Reg(4), 3));
    assert!(plan.evaluate(state, &mut lanes, None, 0, None).is_none());
    plan.private_integers = hidden;
    plan.outputs.pop();
    // The first invalid arithmetic operation belongs to normal dispatch.
    plan.values[2] = ValueDef::Literal(0i64.to_le_bytes());
    assert!(plan.evaluate(state, &mut lanes, None, 0, None).is_none());
    assert_slots(state, &original);
    assert_eq!(ValueTableUsage::current_thread(), before);
    assert_eq!(super::arithmetic(Opcode::ModI, i64::MIN, -1), Some(0));
    assert_eq!(
        super::arithmetic(Opcode::DivI, i64::MIN, -1),
        Some(i64::MIN)
    );
    assert_eq!(super::arithmetic(Opcode::DivI, 1, 0), None);
}

#[test]
fn reader_edge_cannot_smuggle_another_invocation_or_an_ambient_alias() {
    use crate::instruction::RegRange;
    let link = |src, cold, tail| {
        let mut module = VbcModule::new("reader_boundary".into());
        let mut f = FunctionDescriptor::new(module.intern_string("test"));
        f.id = ID;
        f.register_count = SLOTS;
        let ops = [
            I::Mov {
                dst: Reg(10),
                src: Reg(src),
            },
            I::LoadUnit { dst: Reg(2) },
            I::JmpIf {
                cond: Reg(10),
                offset: 2,
            },
            cold,
            tail,
            I::Ref {
                dst: Reg(11),
                src: Reg(0),
            },
            I::Ret { value: Reg(2) },
        ];
        f.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
        module.add_function(f);
        let mut pc = 0;
        for _ in 0..5 {
            decode_instruction(&module.bytecode, &mut pc).unwrap();
        }
        let writes = [(Reg(2), 1), (Reg(4), 1), (Reg(8), 0)];
        super::ReaderEdge::link(&module, ID, 0, Reg(0), &writes, 1, (pc as u32, 1)).is_some()
    };
    let cold = || I::Ret { value: Reg(4) };
    let unit = || I::LoadUnit { dst: Reg(9) };
    // The branch reads the original result even when its first slot was
    // overwritten. The other result alias is independently admissible.
    assert!(link(2, cold(), unit()));
    assert!(link(4, cold(), unit()));
    assert!(!link(8, cold(), unit()));
    assert!(!link(9, cold(), unit()));
    assert!(!link(
        2,
        cold(),
        I::Mov {
            dst: Reg(0),
            src: Reg(1)
        }
    ));
    assert!(!link(
        2,
        cold(),
        I::CallM {
            dst: Reg(3),
            receiver: Reg(0),
            method_id: 0,
            args: RegRange::new(Reg(1), 0),
        }
    ));
    assert!(!link(
        2,
        I::BindMethodReceiver {
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        unit()
    ));
}

#[test]
fn reader_edge_respects_arm_accounting_versions_and_late_guards() {
    use super::ReaderEdge;
    use crate::instruction::CompareOp;
    use crate::interpreter::dispatch_table::handlers::borrowed_receiver;
    let sequence = [
        I::LoadI {
            dst: Reg(12),
            value: 1,
        },
        I::CmpI {
            op: CompareOp::Eq,
            dst: Reg(9),
            a: Reg(2),
            b: Reg(12),
        },
        I::DropTyped {
            src: Reg(12),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::JmpIf {
            cond: Reg(9),
            offset: 2,
        },
        I::Ret { value: Reg(2) },
        I::LoadUnit { dst: Reg(13) },
        I::LoadI {
            dst: Reg(14),
            value: 7,
        },
        I::Mov {
            dst: Reg(15),
            src: Reg(14),
        },
        I::Ref {
            dst: Reg(17),
            src: Reg(0),
        },
        I::Ret { value: Reg(15) },
    ];
    let mut vm = frame(&sequence);
    let s = &mut vm.state;
    s.config.max_instructions = 0;
    let mut next = 0;
    for _ in 0..8 {
        decode_instruction(&s.module.bytecode, &mut next).unwrap();
    }
    let target = (next as u32, 1);
    let link = |owner, writes: &[(Reg, u8)]| {
        ReaderEdge::link(&s.module, ID, 0, Reg(owner), writes, 1, target)
    };
    let writes = [(Reg(2), 1), (Reg(8), 0)];
    assert!(link(12, &writes).is_none()); // overwritten then retired
    assert!(link(13, &writes).is_none()); // assigned only in the arm
    assert!(link(0, &[(Reg(2), 0), (Reg(8), 1)]).is_none());
    assert!(link(0, &[(Reg(2), 1), (Reg(14), 0)]).is_none());
    assert!(link(0, &[(Reg(8), 1)]).is_none());
    // The second physical result is admissible only after both calls commit.
    let pair = [(Reg(2), 2), (Reg(8), 0)];
    assert!(link(0, &pair).is_none());
    assert!(ReaderEdge::link(&s.module, ID, 0, Reg(0), &pair, 2, target).is_some());
    let edge = link(0, &writes).unwrap();
    let reference = borrowed_receiver(s, Reg(0)).unwrap().reference;
    s.set_reg(Reg(8), reference);
    s.set_reg(Reg(13), Value::from_i64(55));
    let generation = s.registers.get_generation_epoch(12);
    let reject = |s: &mut InterpreterState| {
        let before = slots(s);
        let count = s.global_instruction_count;
        assert!(edge.commit(s, ID, Reg(0), reference).is_none());
        assert_eq!((s.pc(), s.global_instruction_count), (0, count));
        assert_eq!(s.registers.get_generation_epoch(12), generation);
        assert_slots(s, &before);
    };
    s.set_reg(Reg(2), Value::from_i64(0));
    reject(s); // other branch
    s.set_reg(Reg(2), Value::from_bool(true));
    reject(s); // same truth value, wrong arithmetic input
    s.set_reg(Reg(2), Value::from_i64(1));
    s.global_instruction_count = u64::MAX - 6;
    reject(s); // full prefix fits, last assignment does not
    s.global_instruction_count = 11;
    s.config.max_instructions = 100;
    reject(s);
    s.config.max_instructions = 0;
    let initial = slots(s);
    for _ in 0..7 {
        ordinary(s).unwrap();
    }
    let expected = slots(s);
    let expected_pc = s.pc();
    let retired = s.registers.get_generation_epoch(12);
    assert_ne!(retired, generation);
    assert_eq!(expected_pc, target.0);
    // A second execution consumes the same scalar inputs and another
    // retirement. No references to either retired version are imported.
    for (reg, &value) in initial.iter().enumerate() {
        s.set_reg(Reg(reg as u16), value);
    }
    s.set_pc(0);
    let count = s.global_instruction_count;
    edge.commit(s, ID, Reg(0), reference).unwrap();
    assert_eq!(
        (s.pc(), s.global_instruction_count),
        (expected_pc, count + 7)
    );
    assert_eq!(s.registers.get_generation(12), retired.0 + 1);
    assert_slots(s, &expected);
}

#[cfg(target_arch = "aarch64")]
#[test]
fn reader_edge_rejects_a_dead_nan_and_a_late_budget_stop_before_retirement() {
    use crate::instruction::{CompareOp, UnaryFloatOp};
    use crate::interpreter::dispatch_table::handlers::borrowed_receiver;
    let sequence = [
        I::UnaryF {
            op: UnaryFloatOp::Abs,
            dst: Reg(12),
            src: Reg(2),
        },
        I::UnaryF {
            op: UnaryFloatOp::Neg,
            dst: Reg(12),
            src: Reg(2),
        },
        I::DropTyped {
            src: Reg(12),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
        I::CmpF {
            op: CompareOp::Eq,
            dst: Reg(9),
            a: Reg(2),
            b: Reg(2),
        },
        I::JmpIf {
            cond: Reg(9),
            offset: 2,
        },
        I::Ret { value: Reg(2) },
        I::LoadUnit { dst: Reg(9) },
        I::Ref {
            dst: Reg(17),
            src: Reg(0),
        },
        I::Ret { value: Reg(2) },
    ];
    let mut vm = frame(&sequence);
    let s = &mut vm.state;
    s.config.max_instructions = 0;
    s.set_reg(Reg(2), Value::from_f64(3.0));
    s.set_reg(Reg(12), Value::from_f64(77.0));
    let mut next = 0;
    for _ in 0..7 {
        decode_instruction(&s.module.bytecode, &mut next).unwrap();
    }
    let edge = super::ReaderEdge::link(&s.module, ID, 0, Reg(0), &[(Reg(2), 1)], 1, (next as u32, 1))
        .unwrap();
    assert!(edge.pair_gate(&s.module).is_some());
    let reference = borrowed_receiver(s, Reg(0)).unwrap().reference;
    let bits = |f: f64| f.to_bits() as i64;
    // Input, overwritten Abs, retired Neg, Unit and the condition.
    let words = [bits(3.), bits(3.), bits(-3.), 0, 1];
    let generation = s.registers.get_generation_epoch(12);
    let before = slots(s);
    let mut invalid = words;
    invalid[1] = bits(f64::NAN);
    for (count, raw) in [(1, invalid), (u64::MAX - 5, words)] {
        s.global_instruction_count = count;
        assert!(
            edge.commit_values(s, ID, Reg(0), reference, Some(&raw))
                .is_none()
        );
        assert_eq!((s.pc(), s.global_instruction_count), (0, count));
        assert_eq!(s.registers.get_generation_epoch(12), generation);
        assert_slots(s, &before);
    }
    s.global_instruction_count = 1;
    edge.commit_values(s, ID, Reg(0), reference, Some(&words))
        .unwrap();
    assert_eq!((s.pc(), s.global_instruction_count), (next as u32, 7));
    assert_eq!(s.registers.get_generation(12), generation.0 + 1);
    assert_eq!(s.get_reg(Reg(9)), Value::unit());
    assert_eq!(s.get_reg(Reg(12)), Value::unit());
}

#[test]
fn reader_edge_checks_all_destinations_once_and_preserves_publication_order() {
    use crate::interpreter::dispatch_table::handlers::borrowed_receiver;
    let retired = I::DropTyped {
        src: Reg(12),
        type_ref: TypeRef::Concrete(TypeId::INT),
    };
    let head = [
        I::LoadI {
            dst: Reg(12),
            value: 1,
        },
        retired,
        I::LoadI {
            dst: Reg(9),
            value: 2,
        },
    ];
    // One overlapping destination, a second written twice and a retired
    // slot. The edge must still charge all three arm instructions.
    let arm = [
        I::LoadI {
            dst: Reg(13),
            value: 3,
        },
        I::LoadI {
            dst: Reg(12),
            value: 4,
        },
        I::LoadI {
            dst: Reg(13),
            value: 5,
        },
    ];
    for (prefix, tail) in [(false, false), (false, true), (true, false), (true, true)] {
        let mut code = List::new();
        if prefix {
            code.extend(head.iter().cloned());
        }
        code.push(I::JmpIf {
            cond: Reg(2),
            offset: 2,
        });
        code.push(I::Ret { value: Reg(2) });
        if tail {
            code.extend(arm.iter().cloned());
        }
        let target = code.len();
        code.push(I::Ref {
            dst: Reg(17),
            src: Reg(0),
        });
        code.push(I::Ret { value: Reg(2) });
        let mut vm = frame(code.as_slice());
        let s = &mut vm.state;
        s.config.max_instructions = 0;
        s.set_reg(Reg(2), Value::from_bool(true));
        let mut pc = 0;
        for _ in 0..target {
            decode_instruction(&s.module.bytecode, &mut pc).unwrap();
        }
        let reference = borrowed_receiver(s, Reg(0)).unwrap().reference;
        s.set_reg(Reg(8), reference);
        let edge = super::ReaderEdge::link(
            &s.module,
            ID,
            0,
            Reg(0),
            &[(Reg(2), 1), (Reg(8), 0)],
            1,
            (pc as u32, 1),
        )
        .unwrap();

        let mut seen = 0;
        let writes = edge
            .checked_arm(|slots| {
                seen += 1;
                let expected = 1 | (1 << 12) | (u64::from(prefix) << 9) | (u64::from(tail) << 13);
                assert_eq!(slots.words_for(Reg(0), 14).unwrap(), &[expected]);
                true
            })
            .unwrap();
        assert_eq!(seen, usize::from(prefix || tail));
        assert_eq!(writes.len(), if tail { 2 } else { 0 });
        if tail {
            assert_eq!((writes[0].0, writes[1].0), (Reg(13), Reg(12)));
        }
        // A conflict in either arm, including just the shared destination,
        // vetoes the whole decision. No admission survives into the next call.
        for (blocked, conflict) in [(9, prefix), (12, prefix || tail), (13, tail), (14, false)] {
            assert_eq!(
                edge.checked_arm(|slots| {
                    slots.words_for(Reg(0), 15).unwrap()[0] & (1u64 << blocked) == 0
                })
                .is_none(),
                conflict
            );
        }
        let count = s.global_instruction_count;
        let initial_generation = s.registers.get_generation(12);
        let before = slots(s);
        for _ in 0..target - 1 {
            ordinary(s).unwrap();
        }
        let expected = slots(s);
        assert_eq!(s.pc(), pc as u32);
        assert_eq!(
            s.registers.get_generation(12),
            initial_generation + u32::from(prefix)
        );
        for (r, &v) in before.iter().enumerate() {
            s.set_reg(Reg(r as u16), v);
        }
        s.set_pc(0);
        s.global_instruction_count = count;
        edge.commit(s, ID, Reg(0), reference).unwrap();
        assert_slots(s, &expected);
        assert_eq!(
            s.registers.get_generation(12),
            initial_generation + 2 * u32::from(prefix)
        );
        assert_eq!(
            (s.pc(), s.global_instruction_count),
            (pc as u32, count + (target - 1) as u64)
        );
    }
}
