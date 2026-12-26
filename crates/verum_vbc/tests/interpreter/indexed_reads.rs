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
