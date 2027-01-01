//! Differential checks at real byte offsets. Include dead temporaries, their
//! generations, the current wire PC and exact cancellation/budget charges.
use super::*;
use crate::{
    FunctionDescriptor, Instruction as I,
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::{BinaryFloatOp, BinaryIntOp, CompareOp, UnaryIntOp},
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, DispatchResult, validate_frame_parameter_convention},
    },
    serialize::serialize_module,
};

const SLOTS: u16 = 8;
const ID: FunctionId = FunctionId(0);
const STEPS: u64 = 11;

fn body(op: BinaryIntOp) -> List<I> {
    vec![
        I::LoadK {
            dst: Reg(6),
            const_id: 0,
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(5),
            a: Reg(0),
            b: Reg(6),
        },
        I::DropTyped {
            src: Reg(6),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::JmpNot {
            cond: Reg(5),
            offset: 8,
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(2),
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(3),
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(4),
        },
        I::BinaryF {
            op: BinaryFloatOp::Sub,
            dst: Reg(1),
            a: Reg(1),
            b: Reg(3),
        },
        I::LoadI {
            dst: Reg(6),
            value: 1,
        },
        I::BinaryI {
            op,
            dst: Reg(0),
            a: Reg(0),
            b: Reg(6),
        },
        I::Jmp { offset: -10 },
        I::Ret { value: Reg(1) },
    ]
    .into()
}

fn frame(sequence: &[I], limit: i64) -> (Interpreter, usize, usize) {
    frame_with_constant(sequence, Constant::Int(limit))
}

fn frame_with_constant(sequence: &[I], constant: Constant) -> (Interpreter, usize, usize) {
    let mut m = VbcModule::new("loop_region".into());
    let mut f = FunctionDescriptor::new(m.intern_string("step"));
    f.id = ID;
    f.register_count = SLOTS;
    f.return_type = TypeRef::Concrete(TypeId::FLOAT);
    m.add_constant(constant);
    encode_instructions_with_fixup(sequence, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    let mut end = 0;
    for _ in 0..sequence.len() - 2 {
        decode_instruction(&m.bytecode, &mut end).unwrap();
    }
    let branch = end;
    decode_instruction(&m.bytecode, &mut end).unwrap();
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(ID, SLOTS, 0, Reg(0)).unwrap();
    s.registers.push_frame(SLOTS);
    validate_frame_parameter_convention(s).unwrap();
    s.config.count_instructions = false;
    s.set_pc(0);
    s.global_instruction_count = 1;
    s.set_reg(Reg(0), Value::from_i64(0));
    for (r, n) in [(1, -0.0), (2, 1.25), (3, -2.5)] {
        s.set_reg(Reg(r), Value::from_f64(n));
    }
    (vm, branch, end)
}

fn snapshot(s: &InterpreterState) -> (u32, u64, List<(u64, (u32, u16))>) {
    (
        s.pc(),
        s.global_instruction_count,
        (0..SLOTS)
            .map(|r| {
                (
                    s.get_reg(Reg(r)).to_bits(),
                    s.registers.get_generation_epoch(u32::from(r)),
                )
            })
            .collect(),
    )
}

fn ordinary(s: &mut InterpreterState, steps: u64) {
    for _ in 0..steps {
        let op = s.module.bytecode[s.pc() as usize];
        s.global_instruction_count += 1;
        s.set_pc(s.pc() + 1);
        assert!(matches!(
            DISPATCH_TABLE[usize::from(op)](s),
            Ok(DispatchResult::Continue)
        ));
    }
}

#[test]
fn complete_rounds_match_handlers_even_with_aliases_and_drop_redefinitions() {
    for bound in [0, 1, 2, 3, 1000] {
        let (mut vm, branch, _) = frame(&body(BinaryIntOp::Add), bound);
        let (mut oracle, _, _) = frame(&body(BinaryIntOp::Add), bound);
        let s = &mut vm.state;
        let image = s.module.clone();
        s.set_pc(branch as u32);
        assert!(super::super::run(s, &image.bytecode, branch));
        ordinary(
            &mut oracle.state,
            (bound as u64).min((POLL_MASK - 1) / STEPS) * STEPS,
        );
        assert_eq!(snapshot(s), snapshot(&oracle.state));
    }
}

#[test]
fn budget_and_poll_leave_partial_round_at_header() {
    let (mut vm, _, end) = frame(&body(BinaryIntOp::Add), 1000);
    let s = &mut vm.state;
    let image = s.module.clone();
    for (count, max, rounds) in [
        (1, 11, 0),
        (1, 12, 1),
        (1, 22, 1),
        (222, 0, 3),
        (245, 0, 0),
        (255, 0, 0),
    ] {
        s.global_instruction_count = count;
        s.config.max_instructions = max;
        let before = s.get_reg(Reg(0)).as_i64();
        repeat(s, &image.bytecode, 0, end);
        assert_eq!(s.global_instruction_count, count + rounds * STEPS);
        assert_eq!(s.get_reg(Reg(0)).as_i64(), before + rounds as i64);
        assert_eq!(s.pc(), 0);
    }
}

#[test]
fn failure_after_success_does_not_publish_half_of_the_next_round() {
    let mut seq = body(BinaryIntOp::Mul);
    seq[8] = I::LoadI {
        dst: Reg(6),
        value: 2,
    };
    let (mut vm, _, end) = frame(&seq, MAX_SMALL_INT);
    let (mut oracle, _, _) = frame(&seq, MAX_SMALL_INT);
    for s in [&mut vm.state, &mut oracle.state] {
        s.set_reg(Reg(0), Value::from_i64(1 << 45));
    }
    let image = vm.state.module.clone();
    repeat(&mut vm.state, &image.bytecode, 0, end).unwrap();
    ordinary(&mut oracle.state, STEPS);
    assert_eq!(snapshot(&vm.state), snapshot(&oracle.state));
}

#[test]
fn dynamic_guards_and_foreign_code_cannot_consume_state() {
    let (mut vm, _, end) = frame(&body(BinaryIntOp::Add), 9);
    let s = &mut vm.state;
    let m = s.module.clone();
    let before = snapshot(s);
    assert!(repeat(s, &m.bytecode.to_vec(), 0, end).is_none());
    s.config.count_instructions = true;
    assert!(repeat(s, &m.bytecode, 0, end).is_none());
    s.config.count_instructions = false;
    s.config.typed_copy_limits.max_work = 0;
    assert!(repeat(s, &m.bytecode, 0, end).is_none());
    assert_eq!(before, snapshot(s));
    for offset in 0..end {
        assert!(prepare(&m, &m.bytecode, 0, offset, SLOTS).is_none());
    }
    assert!(prepare(&m, &m.bytecode, 0, end, 2).is_none());
}

#[test]
fn modulo_by_zero_after_a_swap_preserves_the_last_complete_round() {
    // The Euclidean step sends one version into the next header's divisor.
    // Probe a second round with divisor zero. Ordinary dispatch owns the
    // exception, and every swap and retirement up to the fault remains due.
    let mut seq = body(BinaryIntOp::Mod);
    seq[8] = I::Mov {
        dst: Reg(6),
        src: Reg(0),
    };
    let (mut vm, _, end) = frame(&seq, 19);
    let (mut oracle, _, _) = frame(&seq, 19);
    for s in [&mut vm.state, &mut oracle.state] {
        s.set_reg(Reg(0), Value::from_i64(-3));
    }
    let image = vm.state.module.clone();
    repeat(&mut vm.state, &image.bytecode, 0, end).unwrap();
    ordinary(&mut oracle.state, STEPS);
    assert_eq!(snapshot(&vm.state), snapshot(&oracle.state));
    assert_eq!(vm.state.get_reg(Reg(0)).as_i64(), 0);
    let before = snapshot(&vm.state);
    repeat(&mut vm.state, &image.bytecode, 0, end).unwrap();
    assert_eq!(snapshot(&vm.state), before);
}

#[test]
fn a_prepared_plan_cannot_bypass_live_literals_or_observers() {
    let (mut vm, _, end) = frame(&body(BinaryIntOp::Add), 100);
    let s = &mut vm.state;
    let image = s.module.clone();
    s.config.max_instructions = STEPS + 1;
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(s.get_reg(Reg(0)).as_i64(), 1);
    s.config.max_instructions = 0;
    let before = snapshot(s);
    s.literal_cache.resize(1, None);
    s.literal_cache[0] = Some(Value::from_i64(1));
    assert!(repeat(s, &image.bytecode, 0, end).is_none());
    s.literal_cache[0] = None;
    s.grad_recording = true;
    assert!(repeat(s, &image.bytecode, 0, end).is_none());
    s.grad_recording = false;
    s.task_may_suspend = true;
    assert!(repeat(s, &image.bytecode, 0, end).is_none());
    assert_eq!(before, snapshot(s));
}

#[test]
fn scalar_prefix_then_backedge_preserves_repeated_retirements_and_inverted_exit() {
    let mut seq = body(BinaryIntOp::Add);
    seq[1] = I::CmpI {
        op: CompareOp::Ge,
        dst: Reg(5),
        a: Reg(0),
        b: Reg(6),
    };
    seq[3] = I::JmpIf {
        cond: Reg(5),
        offset: 10,
    };
    seq.insert(8, seq[8].clone());
    seq.insert(9, seq[2].clone());
    seq[12] = I::Jmp { offset: -12 };
    let (mut vm, _, _) = frame(&seq, 4);
    let (mut oracle, _, _) = frame(&seq, 4);
    let s = &mut vm.state;
    let image = s.module.clone();
    let mut pc = 0;
    for _ in 0..10 {
        decode_instruction(&image.bytecode, &mut pc).unwrap();
    }
    s.set_pc(pc as u32);
    oracle.state.set_pc(pc as u32);
    oracle.state.global_instruction_count = 0;
    ordinary(&mut oracle.state, 3 + 3 * 13);
    assert!(super::super::run(s, &image.bytecode, pc));
    assert_eq!(snapshot(s), snapshot(&oracle.state));
}

#[test]
fn standalone_forward_jump_is_charged_once_and_never_opens_a_cycle() {
    let mut seq = body(BinaryIntOp::Add);
    seq[0] = I::Jmp { offset: 11 };
    let (mut vm, _, end) = frame(&seq, 11);
    let s = &mut vm.state;
    let image = s.module.clone();
    assert!(super::super::run(s, &image.bytecode, 0));
    assert_eq!(s.pc() as usize, end);
    assert_eq!(s.global_instruction_count, 1);
    assert!(s.transient.numeric_loops.sites.is_empty());
}

const LIST: Reg = Reg(7);

fn append_body(capacity_hint: u16, bound: i64) -> List<I> {
    vec![
        I::LoadI {
            dst: Reg(6),
            value: bound,
        },
        I::NewList {
            dst: LIST,
            capacity_hint,
        },
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(5),
            a: Reg(0),
            b: Reg(6),
        },
        I::JmpNot {
            cond: Reg(5),
            offset: 5,
        },
        I::CloneTyped {
            dst: Reg(5),
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
        I::ListPush {
            list: LIST,
            val: Reg(5),
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(0),
            src: Reg(0),
        },
        I::Jmp { offset: -5 },
        I::Ret { value: Reg(1) },
    ]
    .into()
}

fn elements(state: &InterpreterState) -> List<u64> {
    use crate::interpreter::dispatch_table::handlers::list_storage::DirectList;
    let list = DirectList::borrow(state, state.get_reg(LIST)).unwrap();
    (0..)
        .map_while(|i| list.get(i).map(|v| v.to_bits()))
        .collect()
}

fn compare_lists(s: &InterpreterState, oracle: &InterpreterState) {
    let mut actual = snapshot(s);
    let mut expected = snapshot(oracle);
    // Distinct heaps own the two headers. Compare their initialized contents
    // and retain the checks on the list register's physical generation.
    actual.2[LIST.0 as usize].0 = 0;
    expected.2[LIST.0 as usize].0 = 0;
    assert_eq!(actual, expected);
    assert_eq!(elements(s), elements(oracle));
    assert_eq!(s.heap.object_count(), oracle.heap.object_count());
    assert_eq!(s.heap.allocated(), oracle.heap.allocated());
}

#[test]
fn a_complete_fill_matches_the_registers_and_owner_at_the_last_push() {
    let seq = append_body(2, 8);
    let (mut vm, _, _) = frame(&seq, 0);
    let (mut reference, _, _) = frame(&seq, 0);
    let s = &mut vm.state;
    let oracle = &mut reference.state;
    // Keep the reference interpreter on individual pushes even when
    // executing the first ListPush would normally commit the whole fill.
    oracle.config.count_instructions = true;
    ordinary(s, 7);
    ordinary(oracle, 7 + 7 * 6);
    compare_lists(s, oracle);
    assert_eq!(s.heap.stats().elided_allocs, 1);
    assert_eq!(oracle.heap.stats().elided_allocs, 0);
    assert_eq!(s.heap.stats().total_bytes, oracle.heap.stats().total_bytes);
    assert_eq!(s.heap.stats().peak_bytes, oracle.heap.stats().peak_bytes);
    assert_eq!(elements(s).as_slice(), &[(-0.0f64).to_bits(); 8]);
}

#[test]
fn in_place_append_stops_before_each_growth_and_keeps_its_retirement_ticket() {
    let seq = append_body(2, 8);
    let (mut vm, branch, _) = frame(&seq, 0);
    let (mut reference, _, _) = frame(&seq, 0);
    let s = &mut vm.state;
    let oracle = &mut reference.state;
    let image = s.module.clone();
    ordinary(s, 3);
    ordinary(oracle, 3);
    assert!(s.transient.growth.is_some());
    for rounds in [2, 2, 4] {
        // The first budget forbids a whole-loop fill. Leave one extra
        // opcode for the scalar dispatch window. It cannot authorize a
        // further six-instruction iteration across the capacity boundary.
        let budget = s.global_instruction_count + rounds * 6 + 1;
        s.config.max_instructions = budget;
        oracle.config.max_instructions = budget;
        // The first push in each new buffer executes through the table. The
        // second and third visits replace buffers of capacity two and four.
        ordinary(s, 5);
        assert_eq!(s.pc() as usize, branch);
        s.global_instruction_count += 1;
        assert!(super::super::run(s, &image.bytecode, branch));
        ordinary(oracle, rounds * 6);
        compare_lists(s, oracle);
        assert_eq!(s.heap.object_count(), 2);
    }
    s.config.max_instructions = 0;
    oracle.config.max_instructions = 0;
    assert!(s.transient.growth.is_none());
    assert_eq!(s.heap.stats().elided_allocs, 0);
    assert_eq!(elements(s).as_slice(), &[(-0.0f64).to_bits(); 8]);
    ordinary(s, 2);
    ordinary(oracle, 2);
    compare_lists(s, oracle);
}

#[test]
fn a_late_exit_replays_the_original_push_once_and_preserves_the_pushed_version() {
    let mut seq = append_body(12, 9);
    seq[4] = I::JmpNot {
        cond: Reg(5),
        offset: 8,
    };
    seq[5] = I::CloneTyped {
        dst: Reg(5),
        src: Reg(0),
        type_ref: TypeRef::Concrete(TypeId::INT),
    };
    seq.insert(
        7,
        I::DropTyped {
            src: Reg(5),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
    );
    seq.insert(
        9,
        I::UnaryI {
            op: UnaryIntOp::Dec,
            dst: Reg(4),
            src: Reg(4),
        },
    );
    seq.insert(
        10,
        I::JmpNot {
            cond: Reg(4),
            offset: 2,
        },
    );
    seq[11] = I::Jmp { offset: -8 };
    let (mut vm, _, end) = frame(&seq, 0);
    let (mut reference, _, _) = frame(&seq, 0);
    let s = &mut vm.state;
    let oracle = &mut reference.state;
    let image = s.module.clone();
    for state in [&mut *s, &mut *oracle] {
        state.set_reg(Reg(4), Value::from_i64(3));
        ordinary(state, 3);
    }
    let head = s.pc() as usize;
    repeat(s, &image.bytecode, head, end).unwrap();
    ordinary(oracle, 18);
    compare_lists(s, oracle);
    assert_eq!(
        elements(s).as_slice(),
        &[Value::from_i64(0).bits(), Value::from_i64(1).bits()]
    );
    ordinary(s, 8);
    ordinary(oracle, 8);
    compare_lists(s, oracle);
    assert_eq!(s.pc() as usize, end);
    assert_eq!(elements(s).len(), 3);
}

#[test]
fn append_eligibility_is_rechecked_after_a_cached_hit() {
    use crate::interpreter::dispatch_table::handlers::{cbgr_helpers, list_storage};
    let (mut vm, _, end) = frame(&append_body(10, 9), 0);
    let s = &mut vm.state;
    let image = s.module.clone();
    ordinary(s, 3);
    let pc = s.pc() as usize;
    // An unused alias observes the very same initialized prefix on exit.
    let owner = s.get_reg(LIST);
    s.set_reg(Reg(3), owner);
    s.config.max_instructions = s.global_instruction_count + 11;
    repeat(s, &image.bytecode, pc, end).unwrap();
    assert_eq!(elements(s).len(), 1);
    s.config.max_instructions = 0;
    s.global_instruction_count = POLL_MASK - 11;
    repeat(s, &image.bytecode, pc, end).unwrap();
    assert_eq!(elements(s).len(), 2);
    let alias = list_storage::DirectList::borrow(s, s.get_reg(Reg(3))).unwrap();
    assert_eq!(alias.get(1).unwrap().to_bits(), (-0.0f64).to_bits());
    assert!(alias.get(2).is_none());
    assert_eq!(s.global_instruction_count, POLL_MASK - 5);
    s.global_instruction_count = POLL_MASK + 1;
    let before = snapshot(s);
    let work = s.config.typed_copy_limits.max_work;
    s.config.typed_copy_limits.max_work = 0;
    assert!(repeat(s, &image.bytecode, pc, end).is_none());
    s.config.typed_copy_limits.max_work = work;
    s.set_reg(LIST, Value::unit());
    repeat(s, &image.bytecode, pc, end).unwrap();
    s.set_reg(LIST, owner);
    s.set_reg(Reg(1), owner);
    repeat(s, &image.bytecode, pc, end).unwrap();
    s.set_reg(Reg(1), Value::from_f64(-0.0));
    let place = cbgr_helpers::resolve_receiver_place(s, owner).unwrap();
    let view = list_storage::project_view(s, &place, 0, None)
        .unwrap()
        .unwrap();
    repeat(s, &image.bytecode, pc, end).unwrap();
    assert_eq!(s.heap.projection_len(view).unwrap(), Some(2));
    assert_eq!(snapshot(s), before);
    assert_eq!(elements(s).len(), 2);
}

#[test]
fn append_dispatch_and_counted_dispatch_stop_at_the_same_poll_and_fuel_boundaries() {
    use crate::interpreter::{InterpreterError, dispatch_loop_table};
    use std::sync::{Arc, atomic::AtomicBool};
    let seq = append_body(20, 20);
    // The fourth complete round ends at 254. The next poll precedes
    // its successor's branch. The following push is instruction 258.
    for (limit, cancel) in [(253, false), (255, true), (255, false), (258, false)] {
        let (mut vm, _, _) = frame(&seq, 0);
        let (mut reference, _, _) = frame(&seq, 0);
        for (s, counted) in [(&mut vm.state, false), (&mut reference.state, true)] {
            s.transient.leave(false);
            s.global_instruction_count = 227;
            s.config.count_instructions = counted;
            s.config.max_instructions = limit;
            s.config.cancel_flag = Some(Arc::new(AtomicBool::new(cancel)));
            let error = dispatch_loop_table(s).unwrap_err();
            let expected = if cancel { 0 } else { limit };
            assert!(matches!(error, InterpreterError::InstructionLimitExceeded {
                count, limit: actual
            } if count == limit + 1 && actual == expected));
            assert_eq!(s.transient.numeric_loops.sites.is_empty(), counted);
        }
        compare_lists(&vm.state, &reference.state);
        assert_eq!(elements(&vm.state).len(), if limit == 258 { 5 } else { 4 });
    }
}

#[test]
fn append_rejects_ambiguous_owners_nontrivial_copies_and_duplicate_stores() {
    for replacement in [
        I::Mov {
            dst: LIST,
            src: Reg(1),
        },
        I::Mov {
            dst: Reg(5),
            src: LIST,
        },
        I::DropTyped {
            src: LIST,
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::CloneTyped {
            dst: Reg(5),
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        I::ListPush {
            list: LIST,
            val: Reg(1),
        },
    ] {
        let mut seq = append_body(4, 3);
        seq[5] = replacement;
        let mut bytes = vec![];
        encode_instructions_with_fixup(&seq.as_slice()[3..], &mut bytes);
        let mut end = 0;
        for _ in 0..6 {
            decode_instruction(&bytes, &mut end).unwrap();
        }
        assert!(prepare(&VbcModule::new("invalid".into()), &bytes, 0, end, SLOTS).is_none());
    }
}

// Two invariant inputs, a loop exit and a forward edge over an early
// return. The plan can execute the taken edge only while the inputs agree.
fn matching_prefix() -> List<I> {
    vec![
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(6),
            a: Reg(0),
            b: Reg(1),
        },
        I::JmpNot {
            cond: Reg(6),
            offset: 10,
        },
        I::GetE {
            dst: Reg(4),
            arr: Reg(2),
            idx: Reg(0),
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(3),
            idx: Reg(0),
        },
        I::CmpI {
            op: CompareOp::Eq,
            dst: Reg(6),
            a: Reg(4),
            b: Reg(5),
        },
        I::JmpIf {
            cond: Reg(6),
            offset: 2,
        },
        I::Ret { value: Reg(4) },
        I::LoadUnit { dst: Reg(7) },
        I::LoadI {
            dst: Reg(5),
            value: 1,
        },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(0),
            a: Reg(0),
            b: Reg(5),
        },
        I::Jmp { offset: -10 },
        I::Ret { value: Reg(0) },
    ]
    .into()
}

fn install_bytes(s: &mut InterpreterState, reg: Reg, bytes: &[u8]) {
    let object = s.heap.alloc_byte_literal(bytes).unwrap();
    s.set_reg(reg, Value::from_ptr(object.as_ptr().cast::<u8>()));
}

#[test]
fn read_cycle_matches_each_handler_up_to_the_first_unfinished_round() {
    for (other, limit, expected) in [
        (&b"abcde"[..], 0, 5),
        (b"ab!de", 0, 2),
        (b"a", 0, 1),
        (b"", 0, 0),
        (b"xy", 0, 0),
        (b"abcde", 20, 1),
        (b"abcde", 21, 2),
    ] {
        let (mut vm, _, end) = frame(&matching_prefix(), 0);
        let s = &mut vm.state;
        install_bytes(s, Reg(2), b"abcde");
        install_bytes(s, Reg(3), other);
        s.set_reg(Reg(1), Value::from_i64(5));
        s.config.max_instructions = limit;
        let image = s.module.clone();
        let initial = snapshot(s);
        repeat(s, &image.bytecode, 0, end).unwrap();
        let fast = snapshot(s);
        assert_eq!(s.get_reg(Reg(0)).as_i64(), expected);
        assert_eq!(s.global_instruction_count, 1 + 10 * expected as u64);

        // Restore only values, count and PC. Neither path changes any
        // generation. Reuse the allocations so pointer bits match too.
        for (reg, &(bits, generation)) in initial.2.iter().enumerate() {
            assert_eq!(fast.2[reg].1, generation);
            s.set_reg(Reg(reg as u16), Value::from_bits(bits));
        }
        s.set_pc(initial.0);
        s.global_instruction_count = initial.1;
        ordinary(s, 10 * expected as u64);
        assert_eq!(fast, snapshot(s));
    }
}

#[test]
fn cached_read_cycle_rebinds_both_inputs_and_respects_poll_and_error_boundaries() {
    let (mut vm, _, end) = frame(&matching_prefix(), 0);
    let s = &mut vm.state;
    let image = s.module.clone();
    s.set_reg(Reg(1), Value::from_i64(100));
    install_bytes(s, Reg(2), b"first");
    s.set_reg(Reg(3), s.get_reg(Reg(2)));
    s.global_instruction_count = 236;
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(s.global_instruction_count, 246);
    assert_eq!(s.get_reg(Reg(0)).as_i64(), 1);
    install_bytes(s, Reg(2), b"new");
    install_bytes(s, Reg(3), b"newer");
    s.global_instruction_count = 256;
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(s.get_reg(Reg(0)).as_i64(), 3);
    assert_eq!(s.global_instruction_count, 276);
    let stop = snapshot(s);
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(stop, snapshot(s));
    ordinary(s, 2);
    assert_eq!(image.bytecode[s.pc() as usize], Opcode::GetE as u8);
    s.set_pc(s.pc() + 1);
    assert!(matches!(
        DISPATCH_TABLE[Opcode::GetE as usize](s),
        Err(crate::interpreter::InterpreterError::Panic { .. })
    ));
}

#[test]
fn cycles_reject_rebinding_an_owner_or_combining_a_read_and_write_loan() {
    for replacement in [
        I::Mov {
            dst: Reg(2),
            src: Reg(4),
        },
        I::ListPush {
            list: Reg(3),
            val: Reg(4),
        },
        I::DropTyped {
            src: Reg(3),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
    ] {
        let mut sequence = matching_prefix();
        sequence[7] = replacement;
        let (mut vm, _, end) = frame(&sequence, 0);
        let s = &mut vm.state;
        let image = s.module.clone();
        let before = snapshot(s);
        assert!(repeat(s, &image.bytecode, 0, end).is_none());
        assert_eq!(before, snapshot(s));
    }
}

#[test]
fn read_loans_mix_managed_lists_and_bytes_without_coercing_the_index() {
    let (mut vm, _, end) = frame(&matching_prefix(), 0);
    let numbers = vm
        .alloc_list(&[
            Value::from_i64(97),
            Value::from_i64(98),
            Value::from_i64(99),
        ])
        .unwrap();
    let s = &mut vm.state;
    let image = s.module.clone();
    s.set_reg(Reg(1), Value::from_i64(3));
    install_bytes(s, Reg(2), b"abc");
    s.set_reg(Reg(3), numbers);
    s.set_reg(Reg(0), Value::from_i64(-1));
    let before = snapshot(s);
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(before, snapshot(s));
    s.set_reg(Reg(0), Value::from_i64(0));
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(s.get_reg(Reg(0)).as_i64(), 3);
    assert_eq!(s.global_instruction_count, 31);
}

#[test]
fn read_cycle_never_assumes_a_raw_external_byte_view_is_a_managed_loan() {
    let (mut vm, _, end) = frame(&matching_prefix(), 0);
    let s = &mut vm.state;
    let image = s.module.clone();
    let bytes = b"hello";
    let external = s
        .heap
        .alloc_byte_slice(bytes.as_ptr().cast_mut(), bytes.len() as u64)
        .unwrap();
    let value = Value::from_ptr(external.as_ptr().cast::<u8>());
    s.set_reg(Reg(2), value);
    s.set_reg(Reg(3), value);
    s.set_reg(Reg(1), Value::from_i64(5));
    let before = snapshot(s);
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(before, snapshot(s));
    ordinary(s, 10);
    assert_eq!(s.get_reg(Reg(0)).as_i64(), 1);
}

#[test]
fn packed_storage_must_cover_the_entire_declared_view_on_each_visit() {
    let (mut vm, _, end) = frame(&matching_prefix(), 0);
    let s = &mut vm.state;
    let image = s.module.clone();
    s.set_reg(Reg(1), Value::from_i64(3));
    install_bytes(s, Reg(2), b"abc");
    let buffer = s
        .heap
        .alloc_with_init(TypeId::U8, 3, |data| data.copy_from_slice(b"abc"))
        .unwrap();
    for len in [4, 3] {
        let view = s.heap.alloc_byte_slice(buffer.data_ptr(), len).unwrap();
        s.set_reg(Reg(3), Value::from_ptr(view.as_ptr()));
        let before = snapshot(s);
        repeat(s, &image.bytecode, 0, end).unwrap();
        if len == 4 {
            assert_eq!(before, snapshot(s));
        } else {
            assert_eq!(s.get_reg(Reg(0)).as_i64(), 3);
            assert_eq!(s.global_instruction_count, 31);
        }
    }
}

#[test]
fn an_exposed_destination_disables_the_cached_cycle() {
    let (mut vm, _, end) = frame(&matching_prefix(), 0);
    let s = &mut vm.state;
    let image = s.module.clone();
    for reg in [Reg(2), Reg(3)] {
        install_bytes(s, reg, b"xy");
    }
    s.set_reg(Reg(1), Value::from_i64(1));
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(s.get_reg(Reg(0)).as_i64(), 1);
    s.set_reg(Reg(1), Value::from_i64(2));
    s.registers
        .expose_scalar(4, crate::module::CType::I8, 1)
        .unwrap();
    let before = snapshot(s);
    assert!(repeat(s, &image.bytecode, 0, end).is_none());
    assert_eq!(before, snapshot(s));
    ordinary(s, 10);
    assert_eq!(s.get_reg(Reg(0)).as_i64(), 2);
    assert_eq!(s.get_reg(Reg(4)).as_i64(), i64::from(b'y'));
}

#[test]
fn retired_raw_bytes_stop_the_cached_cycle_and_fail_at_the_original_gete() {
    use super::super::super::ffi_extended::{
        cbgr_user_allocate, cbgr_user_deallocate, cbgr_user_invalidate,
    };
    let (mut vm, _, end) = frame(&matching_prefix(), 0);
    let s = &mut vm.state;
    let image = s.module.clone();
    let base = cbgr_user_allocate(s, 16, 8);
    assert_ne!(base, 0);
    let view = s.heap.alloc_byte_slice((base + 8) as *mut u8, 2).unwrap();
    s.set_reg(Reg(1), Value::from_i64(1));
    s.set_reg(Reg(2), Value::from_ptr(view.as_ptr()));
    install_bytes(s, Reg(3), &[0, 0]);
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(s.get_reg(Reg(0)).as_i64(), 1);
    cbgr_user_invalidate(s, base).unwrap();
    s.set_reg(Reg(1), Value::from_i64(2));
    let before = snapshot(s);
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(before, snapshot(s));

    ordinary(s, 2);
    let op = image.bytecode[s.pc() as usize];
    assert_eq!(op, Opcode::GetE as u8);
    let previous = s.get_reg(Reg(4)).to_bits();
    s.global_instruction_count += 1;
    s.set_pc(s.pc() + 1);
    assert!(matches!(
        DISPATCH_TABLE[usize::from(op)](s),
        Err(crate::interpreter::InterpreterError::InvalidOperand { message })
            if message.contains("retired bridge allocation")
    ));
    assert_eq!(s.get_reg(Reg(4)).to_bits(), previous);
    cbgr_user_deallocate(s, base);
}

#[test]
fn untagged_rounds_restore_all_tags_and_stop_before_overflow_or_zero_division() {
    // The last trial has already changed r0, r5 and r6 when r2 fails.
    // Do not publish any of those writes, even to dead temporaries.
    for (op, start, delta, expected) in [
        (BinaryIntOp::Add, MAX_SMALL_INT - 2, 1, MAX_SMALL_INT),
        (BinaryIntOp::Sub, MIN_SMALL_INT + 2, 1, MIN_SMALL_INT),
        (BinaryIntOp::Mul, 1 << 44, 2, 1 << 46),
        (BinaryIntOp::Mod, -17, 0, -17),
    ] {
        let seq = [
            I::CmpI {
                op: CompareOp::Lt,
                dst: Reg(6),
                a: Reg(0),
                b: Reg(1),
            },
            I::JmpNot {
                cond: Reg(6),
                offset: 6,
            },
            I::LoadI {
                dst: Reg(5),
                value: 1,
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(0),
                a: Reg(0),
                b: Reg(5),
            },
            I::DropTyped {
                src: Reg(5),
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
            I::BinaryI {
                op,
                dst: Reg(2),
                a: Reg(2),
                b: Reg(3),
            },
            I::Jmp { offset: -6 },
            I::Ret { value: Reg(2) },
        ];
        let init = || {
            let (mut vm, _, end) = frame(&seq, 0);
            for (reg, n) in [(1, 7), (2, start), (3, delta)] {
                vm.state.set_reg(Reg(reg), Value::from_i64(n));
            }
            (vm, end)
        };
        let (mut fast, end) = init();
        let (mut reference, _) = init();
        let image = fast.state.module.clone();
        let plan = prepare(&image, &image.bytecode, 0, end, SLOTS).unwrap();
        assert!(plan.words.is_some());
        let steps = if delta == 0 { 0 } else { 14 };
        assert_eq!(plan.run::<i64>(&mut fast.state, 0, 7), Some(steps));
        fast.state.global_instruction_count += steps;
        ordinary(&mut reference.state, steps);
        assert_eq!(snapshot(&fast.state), snapshot(&reference.state));
        assert_eq!(fast.state.get_reg(Reg(2)).as_i64(), expected);
        if steps > 0 {
            assert!(fast.state.get_reg(Reg(5)).is_unit());
            assert!(fast.state.get_reg(Reg(6)).is_bool());
        }
    }
}

#[test]
fn cyclic_type_proof_excludes_a_boolean_or_dropped_carry_and_rechecks_every_entry() {
    let mut seq = matching_prefix();
    for src in [Reg(6), Reg(7)] {
        seq[9] = I::Mov { dst: Reg(0), src };
        let (vm, _, end) = frame(&seq, 0);
        let m = &vm.state.module;
        let plan = prepare(m, &m.bytecode, 0, end, SLOTS).unwrap();
        assert!(plan.words.is_none());
    }

    let (mut vm, _, end) = frame(&matching_prefix(), 0);
    let image = vm.state.module.clone();
    let plan = prepare(&image, &image.bytecode, 0, end, SLOTS).unwrap();
    assert!(plan.words.is_some());
    let s = &mut vm.state;
    install_bytes(s, Reg(2), b"abc");
    install_bytes(s, Reg(3), b"abc");
    s.set_reg(Reg(1), Value::from_i64(3));
    assert_eq!(plan.run::<i64>(s, 0, 1), Some(10));
    for value in [
        Value::unit(),
        Value::from_bool(true),
        Value::from_f64(1.0),
        Value::from_i64(MAX_SMALL_INT + 1),
    ] {
        s.set_reg(Reg(0), value);
        let before = snapshot(s);
        assert_eq!(plan.run::<i64>(s, 0, 1), None);
        assert_eq!(snapshot(s), before);
    }
}

#[test]
fn mixed_element_truthiness_keeps_the_tagged_plan_for_the_whole_cycle() {
    // The source of the branch can change type between iterations. No
    // arithmetic instruction constrains that lane, even on the backedge.
    let seq = [
        I::GetE {
            dst: Reg(4),
            arr: Reg(2),
            idx: Reg(0),
        },
        I::JmpNot {
            cond: Reg(4),
            offset: 4,
        },
        I::LoadI {
            dst: Reg(5),
            value: 1,
        },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(0),
            a: Reg(0),
            b: Reg(5),
        },
        I::Jmp { offset: -4 },
        I::Ret { value: Reg(4) },
    ];
    let (mut vm, _, end) = frame(&seq, 0);
    let values = vm
        .alloc_list(&[
            Value::from_i64(9),
            Value::from_bool(true),
            Value::from_f64(1.5),
            Value::from_bool(false),
        ])
        .unwrap();
    let s = &mut vm.state;
    s.set_reg(Reg(2), values);
    let image = s.module.clone();
    let plan = prepare(&image, &image.bytecode, 0, end, SLOTS).unwrap();
    assert!(plan.words.is_none());
    s.config.max_instructions = 6;
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(s.get_reg(Reg(4)).to_bits(), Value::from_i64(9).to_bits());
    s.config.max_instructions = 0;
    repeat(s, &image.bytecode, 0, end).unwrap();
    assert_eq!(s.global_instruction_count, 16);
    assert_eq!(s.get_reg(Reg(0)).as_i64(), 3);
    assert_eq!(s.get_reg(Reg(4)).to_bits(), Value::from_f64(1.5).to_bits());
}

#[test]
fn mixed_words_prove_both_sides_of_a_swap_and_recheck_float_inputs() {
    for op in [
        BinaryFloatOp::Add,
        BinaryFloatOp::Sub,
        BinaryFloatOp::Mul,
        BinaryFloatOp::Div,
    ] {
        let mut seq = body(BinaryIntOp::Add);
        seq[7] = I::BinaryF {
            op,
            dst: Reg(1),
            a: Reg(1),
            b: Reg(3),
        };
        let (mut vm, _, end) = frame(&seq, 5);
        let (mut oracle, _, _) = frame(&seq, 5);
        let s = &mut vm.state;
        let image = s.module.clone();
        let plan = prepare(&image, &image.bytecode, 0, end, SLOTS).unwrap();
        assert!(plan.words.is_some());
        // Only the old r2 feeds arithmetic in this turn. r3 must already
        // be Float on entry because it becomes r2 on the next turn.
        s.set_reg(Reg(3), Value::from_i64(0));
        let before = snapshot(s);
        assert_eq!(plan.run::<i64>(s, 0, 5), None);
        assert_eq!(snapshot(s), before);
        s.set_reg(Reg(3), Value::from_f64(-2.5));
        let count = plan.run::<i64>(s, 0, 6).unwrap();
        assert_eq!(count, 5 * STEPS);
        s.global_instruction_count += count;
        ordinary(&mut oracle.state, count);
        assert_eq!(snapshot(s), snapshot(&oracle.state));

        // A locally valid floating operation cannot feed the integer
        // induction variable without an explicit conversion.
        seq[9] = I::Mov {
            dst: Reg(0),
            src: Reg(1),
        };
        let (other, _, end) = frame(&seq, 5);
        let m = &other.state.module;
        assert!(
            prepare(m, &m.bytecode, 0, end, SLOTS)
                .unwrap()
                .words
                .is_none()
        );
    }
}

#[test]
fn mixed_words_cast_preserves_integer_versions_and_exact_poll_and_fuel() {
    let mut seq = body(BinaryIntOp::Add);
    seq[4] = I::CvtIF {
        dst: Reg(4),
        src: Reg(0),
    };
    for (initial, budget, rounds) in [
        (1, 1 + STEPS - 1, 0),
        (1, 1 + STEPS, 1),
        (1, 1 + 3 * STEPS, 3),
        (POLL_MASK - STEPS, 0, 1),
        (POLL_MASK - STEPS + 1, 0, 0),
    ] {
        let (mut vm, _, end) = frame(&seq, 9);
        let (mut oracle, _, _) = frame(&seq, 9);
        for s in [&mut vm.state, &mut oracle.state] {
            s.set_reg(Reg(0), Value::from_i64(-2));
            s.global_instruction_count = initial;
            s.config.max_instructions = budget;
        }
        let image = vm.state.module.clone();
        assert!(
            prepare(&image, &image.bytecode, 0, end, SLOTS)
                .unwrap()
                .words
                .is_some()
        );
        // The executor declines entry if the first full turn would cross
        // the fuel or poll boundary. The entire header stays unpaid.
        assert_eq!(
            repeat(&mut vm.state, &image.bytecode, 0, end),
            (rounds != 0).then_some(()),
            "initial={initial} budget={budget}"
        );
        ordinary(&mut oracle.state, rounds * STEPS);
        assert_eq!(snapshot(&vm.state), snapshot(&oracle.state));
    }
}

#[test]
fn mixed_words_preserve_the_sign_and_truthiness_of_both_float_zeroes() {
    let mut seq = body(BinaryIntOp::Add);
    seq[1] = I::Mov {
        dst: Reg(5),
        src: Reg(6),
    };
    seq[2] = I::DropTyped {
        src: Reg(6),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    for zero in [0.0_f64, -0.0] {
        let (mut vm, _, end) = frame_with_constant(&seq, Constant::Float(zero));
        let (mut oracle, _, _) = frame_with_constant(&seq, Constant::Float(zero));
        let image = vm.state.module.clone();
        let plan = prepare(&image, &image.bytecode, 0, end, SLOTS).unwrap();
        assert!(plan.words.is_some());
        let count = plan.run::<i64>(&mut vm.state, 0, 2).unwrap();
        assert_eq!(count, 2 * STEPS);
        vm.state.global_instruction_count += count;
        ordinary(&mut oracle.state, count);
        assert_eq!(vm.state.get_reg(Reg(5)).to_bits(), zero.to_bits());
        assert_eq!(snapshot(&vm.state), snapshot(&oracle.state));
    }
}

#[test]
fn mixed_words_exit_before_nan_after_a_committed_infinite_result() {
    let mut seq = body(BinaryIntOp::Add);
    seq[7] = I::BinaryF {
        op: BinaryFloatOp::Div,
        dst: Reg(1),
        a: Reg(1),
        b: Reg(3),
    };
    let (mut vm, _, end) = frame(&seq, 3);
    let (mut oracle, _, _) = frame(&seq, 3);
    for s in [&mut vm.state, &mut oracle.state] {
        s.set_reg(Reg(1), Value::from_f64(1.0));
        s.set_reg(Reg(2), Value::from_f64(-0.0));
        s.set_reg(Reg(3), Value::from_f64(f64::INFINITY));
    }
    let image = vm.state.module.clone();
    repeat(&mut vm.state, &image.bytecode, 0, end).unwrap();
    ordinary(&mut oracle.state, STEPS);
    assert_eq!(
        vm.state.get_reg(Reg(1)).to_bits(),
        f64::NEG_INFINITY.to_bits()
    );
    assert_eq!(snapshot(&vm.state), snapshot(&oracle.state));
    // Replay once at the original PC, including the retirement before DivF.
    ordinary(&mut vm.state, STEPS);
    ordinary(&mut oracle.state, STEPS);
    assert!(vm.state.get_reg(Reg(1)).try_as_f64().unwrap().is_nan());
    assert_eq!(snapshot(&vm.state), snapshot(&oracle.state));
}

#[test]
fn mixed_words_recheck_each_float_element_before_committing_a_round() {
    let mut seq = body(BinaryIntOp::Add);
    seq[2] = I::LoadUnit { dst: Reg(6) };
    seq[4] = I::GetE {
        dst: Reg(4),
        arr: Reg(7),
        idx: Reg(0),
    };
    let (mut vm, _, end) = frame(&seq, 4);
    let list = vm
        .alloc_list(&[
            Value::from_f64(-0.0),
            Value::from_f64(1.25),
            Value::from_i64(0),
        ])
        .unwrap();
    let s = &mut vm.state;
    let image = s.module.clone();
    s.set_reg(Reg(7), list);
    let plan = prepare(&image, &image.bytecode, 0, end, SLOTS).unwrap();
    assert!(plan.words.is_some());
    let initial = snapshot(s);
    let count = plan.run::<i64>(s, 0, 4).unwrap();
    assert_eq!(count, 2 * STEPS);
    s.global_instruction_count += count;
    let fast = snapshot(s);
    for (reg, &(bits, generation)) in initial.2.iter().enumerate() {
        assert_eq!(fast.2[reg].1, generation);
        s.set_reg(Reg(reg as u16), Value::from_bits(bits));
    }
    s.global_instruction_count = initial.1;
    ordinary(s, count);
    assert_eq!(fast, snapshot(s));
    install_bytes(s, Reg(7), b"abc");
    let before = snapshot(s);
    assert_eq!(plan.run::<i64>(s, 0, 1), Some(0));
    assert_eq!(snapshot(s), before);
}

fn guarded_read() -> List<I> {
    vec![
        I::Len {
            dst: Reg(1),
            arr: LIST,
            type_hint: 1,
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        I::DropTyped {
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::JmpNot {
            cond: Reg(2),
            offset: 13,
        },
        I::GetE {
            dst: Reg(2),
            arr: LIST,
            idx: Reg(0),
        },
        I::CloneTyped {
            dst: Reg(1),
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(1),
        },
        I::TryBegin { handler_offset: 9 },
        I::TextExtended {
            sub_op: crate::instruction::TextSubOpcode::ByteLen as u8,
            operands: vec![4, 3],
        },
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Gt,
            dst: Reg(6),
            a: Reg(4),
            b: Reg(5),
        },
        I::DropTyped {
            src: Reg(5),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::JmpNot {
            cond: Reg(6),
            offset: 3,
        },
        I::CloneTyped {
            dst: Reg(2),
            src: Reg(3),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        I::Mov {
            dst: Reg(5),
            src: Reg(2),
        },
        I::TryEnd,
        I::Ret { value: Reg(4) },
    ]
    .into()
}

fn indexed_frame(seq: &[I], item: &str) -> Interpreter {
    let (mut vm, _, _) = frame(seq, 0);
    let item = Value::from_small_string(item).unwrap_or_else(|| {
        let object = vm.state.heap.alloc_text(item.as_bytes()).unwrap();
        Value::from_ptr(object.as_ptr().cast::<u8>())
    });
    let list = vm.alloc_list(&[item]).unwrap();
    vm.state.set_reg(LIST, list);
    vm
}

#[test]
fn indexed_header_matches_counted_dispatch_at_each_poll_and_fuel_boundary() {
    use crate::interpreter::{InterpreterError, dispatch_loop_table};
    use std::sync::{Arc, atomic::AtomicBool};
    let seq = guarded_read();
    for cancel in [false, true] {
        for steps in 1..=15 {
            let mut vm = indexed_frame(&seq, "λ");
            let mut oracle = indexed_frame(&seq, "λ");
            for (s, counted) in [(&mut vm.state, false), (&mut oracle.state, true)] {
                s.transient.leave(false);
                s.global_instruction_count = POLL_MASK - steps;
                s.config.count_instructions = counted;
                s.config.max_instructions = POLL_MASK;
                s.config.cancel_flag = Some(Arc::new(AtomicBool::new(cancel)));
                let error = dispatch_loop_table(s).unwrap_err();
                assert!(
                    matches!(error, InterpreterError::InstructionLimitExceeded { count, limit }
                    if count == POLL_MASK + 1 && limit == if cancel { 0 } else { POLL_MASK })
                );
                assert_eq!(s.transient.numeric_loops.indexed.sites.is_empty(), counted);
            }
            compare_lists(&vm.state, &oracle.state);
            let handler = |s: &InterpreterState| s.exception_handlers.peek().map(|h| h.handler_pc);
            assert_eq!(handler(&vm.state), handler(&oracle.state));
            assert_eq!(vm.state.exception_handlers.len(), usize::from(steps >= 8));
        }
    }
}

#[test]
fn indexed_header_exits_before_a_barrier_and_rechecks_the_actual_owner_and_index() {
    let mut seq = guarded_read();
    seq[1] = I::CmpI {
        op: CompareOp::Gt,
        dst: Reg(2),
        a: Reg(1),
        b: Reg(0),
    };
    seq[5] = I::Nop;
    let mut vm = indexed_frame(&seq, "one");
    let image = vm.state.module.clone();
    let second = vm.alloc_list(&[Value::from_i64(42)]).unwrap();
    let s = &mut vm.state;
    let run = |s: &mut InterpreterState| indexed::run(s, &image.bytecode, 0);
    assert!(matches!(
        run(s),
        Some((0, Opcode::Len, Ok(DispatchResult::Continue)))
    ));
    assert_eq!(image.bytecode[s.pc() as usize], Opcode::Nop as u8);
    assert_eq!(s.get_reg(Reg(2)), Value::from_small_string("one").unwrap());
    assert_eq!(s.global_instruction_count, 5);
    s.set_pc(0);
    s.set_reg(LIST, second);
    s.set_reg(Reg(0), Value::from_i64(-1));
    let before = snapshot(s);
    assert!(run(s).is_none());
    assert_eq!(snapshot(s), before);
    s.set_reg(Reg(0), Value::from_i64(0));
    s.set_reg(LIST, Value::unit());
    let before = snapshot(s);
    assert!(run(s).is_none());
    assert_eq!(snapshot(s), before);
    s.set_reg(LIST, second);
    assert!(run(s).is_some());
    assert_eq!(s.get_reg(Reg(2)), Value::from_i64(42));
    s.set_pc(0);
    s.set_reg(Reg(0), Value::from_i64(1));
    assert!(run(s).is_some());
    assert_eq!(image.bytecode[s.pc() as usize], Opcode::Ret as u8);
    assert_eq!(s.get_reg(Reg(2)), Value::from_bool(false));
    s.set_pc(0);
    // Expose the live integer index. A direct read would otherwise succeed.
    s.set_reg(Reg(0), Value::from_i64(0));
    s.registers
        .expose_scalar(0, crate::module::CType::I8, 1)
        .unwrap();
    let before = snapshot(s);
    assert!(run(s).is_none());
    assert_eq!(snapshot(s), before);
}

#[test]
fn indexed_header_commits_the_taken_text_edge_and_copies_each_heap_owner_independently() {
    let seq = guarded_read();
    for input in ["", "读", "an independent buffer"] {
        let mut vm = indexed_frame(&seq, input);
        let s = &mut vm.state;
        let image = s.module.clone();
        let initial = s.heap.stats().total_allocs;
        let original = Value::from_bits(elements(s)[0]);
        assert!(matches!(
            indexed::run(s, &image.bytecode, 0),
            Some((0, Opcode::Len, Ok(DispatchResult::Continue)))
        ));
        assert_eq!(
            s.global_instruction_count,
            if input.is_empty() { 13 } else { 15 }
        );
        assert_eq!(image.bytecode[s.pc() as usize], Opcode::TryEnd as u8);
        assert_eq!(s.exception_handlers.len(), 1);
        assert_eq!(s.get_reg(Reg(4)).as_i64(), input.len() as i64);
        assert_eq!(s.get_reg(Reg(1)), s.get_reg(Reg(3)));
        if original.is_small_string() {
            assert_eq!(s.get_reg(Reg(1)), original);
            assert_eq!(s.heap.stats().total_allocs, initial);
        } else {
            let first = s.get_reg(Reg(1));
            let second = s.get_reg(Reg(2));
            assert_ne!(first, original);
            assert_ne!(second, first);
            assert_ne!(second, original);
            assert_eq!(second, s.get_reg(Reg(5)));
            assert_eq!(s.heap.stats().total_allocs, initial + 2);
            let buffers = [original, first, second].map(|value| {
                let (ptr, len) = crate::interpreter::heap::value_as_text_record(&value).unwrap();
                assert_eq!(len, input.len());
                // SAFETY: the input and both copies are live independent Text
                // records. No mutation occurs while the bytes are borrowed.
                assert_eq!(
                    unsafe { std::slice::from_raw_parts(ptr, len) },
                    input.as_bytes()
                );
                ptr
            });
            assert_ne!(buffers[0], buffers[1]);
            assert_ne!(buffers[1], buffers[2]);
            assert_ne!(buffers[0], buffers[2]);
        }
        ordinary(s, 1);
        assert_eq!(s.exception_handlers.len(), 0);
    }
}

#[test]
fn indexed_header_copy_failure_is_charged_once_at_the_original_extended_opcode() {
    let seq = guarded_read();
    let mut vm = indexed_frame(&seq, "longer than six");
    let s = &mut vm.state;
    let image = s.module.clone();
    let mut copy_pc = 0;
    for _ in 0..5 {
        decode_instruction(&image.bytecode, &mut copy_pc).unwrap();
    }
    let mut resume = copy_pc;
    decode_instruction(&image.bytecode, &mut resume).unwrap();
    let before = s.heap.stats().total_allocs;
    s.config.typed_copy_limits.max_allocation_bytes = 0;
    let (site, op, result) = indexed::run(s, &image.bytecode, 0).unwrap();
    assert_eq!((site, op), (copy_pc, Opcode::Extended));
    let Err(error) = result else {
        panic!("unbudgeted copy succeeded")
    };
    assert!(
        error
            .to_string()
            .contains(copy_plan::CopyFailure::AllocationLimit.message())
    );
    assert_eq!(s.pc(), resume as u32);
    assert_eq!(s.global_instruction_count, 6);
    assert_eq!(s.heap.stats().total_allocs, before);
    assert_eq!(s.exception_handlers.len(), 0);
    assert!(s.get_reg(Reg(1)).is_unit());
    assert_eq!(s.get_reg(Reg(2)).to_bits(), elements(s)[0]);
}

#[test]
fn indexed_header_text_query_uses_the_post_retirement_generation_inside_try() {
    use crate::interpreter::InterpreterError;
    let mut seq = guarded_read();
    seq[8] = I::TextExtended {
        sub_op: crate::instruction::TextSubOpcode::ByteLen as u8,
        operands: vec![4, 6],
    };
    let mut vm = indexed_frame(&seq, "abc");
    let mut oracle = indexed_frame(&seq, "abc");
    for s in [&mut vm.state, &mut oracle.state] {
        s.config.cbgr_enabled = true;
        // The header retires slot 1, then the first copy reuses the slot.
        let stale = Value::cbgr_regref(1, s.registers.get_generation(1), false);
        s.set_reg(Reg(6), stale);
    }
    let state = &mut vm.state;
    let image = state.module.clone();
    let (site, op, result) = indexed::run(state, &image.bytecode, 0).unwrap();
    let Err(error @ InterpreterError::CbgrPanic { .. }) = result else {
        panic!("retired source must fail at ByteLen");
    };
    let reference = &mut oracle.state;
    reference.global_instruction_count = 0;
    ordinary(reference, 8);
    assert_eq!((site, op), (reference.pc() as usize, Opcode::TextExtended));
    reference.global_instruction_count += 1;
    reference.set_pc(reference.pc() + 1);
    let Err(expected) = DISPATCH_TABLE[op as usize](reference) else {
        panic!("individual ByteLen accepted a stale register");
    };
    assert_eq!(error.to_string(), expected.to_string());
    compare_lists(state, reference);
    assert_eq!(state.exception_handlers.len(), 1);
    assert_eq!(
        state.exception_handlers.peek().unwrap().handler_pc,
        reference.exception_handlers.peek().unwrap().handler_pc
    );
    assert_eq!(state.call_stack.current().unwrap().operand_end, u32::MAX);
}

#[test]
fn exact_seed_at_new_list_reaches_the_same_paid_boundary_as_individual_steps() {
    for (overwritten_flag, spare) in
        [false, true].into_iter().flat_map(|flag| (0..=4).map(move |n| (flag, n)))
    {
        let mut seq = append_body(2, 8);
        let copy = if overwritten_flag { Reg(5) } else { Reg(4) };
        seq[5] = I::CloneTyped {
            dst: copy,
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        };
        seq[6] = I::ListPush {
            list: LIST,
            val: copy,
        };
        seq.insert(
            2,
            I::LoadF {
                dst: Reg(1),
                value: -0.0,
            },
        );
        let (mut vm, _, _) = frame(&seq, 0);
        let (mut reference, _, _) = frame(&seq, 0);
        let s = &mut vm.state;
        let oracle = &mut reference.state;
        s.config.timeout_ms = 0;
        oracle.config.count_instructions = true;
        // The final push is at 51. Only a fully funded exit can advance
        // past that point within NewList, even when the copy targets flag.
        s.config.max_instructions = 51 + spare;
        ordinary(s, 2);
        ordinary(oracle, 8 + 7 * 6 + if spare == 4 { 4 } else { 0 });
        compare_lists(s, oracle);
        assert!(s.transient.growth.is_none());
        let actual = s.heap.stats();
        let expected = oracle.heap.stats();
        assert_eq!(actual.total_allocs, expected.total_allocs);
        assert_eq!(actual.total_frees, expected.total_frees);
        assert_eq!(actual.total_bytes, expected.total_bytes);
        assert_eq!(actual.peak_bytes, expected.peak_bytes);
        assert_eq!(actual.elided_allocs, 2);
        assert_eq!(expected.elided_allocs, 0);
        assert_eq!(elements(s).as_slice(), &[(-0.0f64).to_bits(); 8]);
    }
}

#[test]
fn a_reused_native_scalar_slot_rechecks_growth_after_new_list_commits() {
    use crate::module::CType;

    let mut seq = append_body(2, 8);
    seq.insert(
        2,
        I::LoadF {
            dst: Reg(1),
            value: -0.0,
        },
    );
    for other_live in [false, true] {
        let (mut vm, _, _) = frame(&seq, 0);
        let s = &mut vm.state;
        s.config.timeout_ms = 0;
        ordinary(s, 1); // Load the loop bound.
        let slot = u32::from(LIST.0);
        s.set_reg(LIST, Value::from_i64(9));
        let previous = s.registers.expose_scalar(slot, CType::I64, 8).unwrap();
        if other_live {
            s.registers.expose_scalar(2, CType::F64, 8).unwrap();
        }
        let generation = s.registers.get_generation_epoch(slot);
        assert!(!s.registers.direct_access());

        // NewList ends the numeric cell. Its destination is the only write
        // allowed here. A surviving second cell must still bar a growth grant.
        ordinary(s, 1);
        assert!(s.registers.is_retired_scalar_address(previous as usize));
        assert!(s.registers.exposed_scalar(slot).is_none());
        assert_eq!(s.registers.get_generation_epoch(slot), generation);
        assert_eq!(s.registers.direct_access(), !other_live);
        assert_eq!(s.transient.growth.is_some(), !other_live);
        assert_eq!(s.heap.stats().total_allocs, 2);
        assert_eq!(s.heap.stats().elided_allocs, 0);
        if other_live {
            assert!(s.registers.exposed_scalar(2).is_some());
            continue;
        }
        ordinary(s, 6); // The first push may now commit the existing fill.
        assert_eq!(elements(s).as_slice(), &[(-0.0f64).to_bits(); 8]);
        assert_eq!(s.heap.stats().total_allocs, 4);
        assert_eq!(s.heap.stats().total_frees, 2);
        assert_eq!(s.heap.stats().elided_allocs, 1);
        assert_eq!(s.global_instruction_count, 51);
    }
}

#[test]
fn an_observable_or_incomplete_prefix_keeps_the_original_new_list() {
    for case in 0..7 {
        let mut seq = append_body(2, 8);
        if case != 0 {
            seq.insert(
                2,
                I::LoadF {
                    dst: Reg(1),
                    value: -0.0,
                },
            );
        }
        let (mut vm, _, _) = frame(&seq, 0);
        let (mut reference, _, _) = frame(&seq, 0);
        let s = &mut vm.state;
        s.config.timeout_ms = 0;
        match case {
            0 => {} // Live incoming scalar without an exact definition here.
            1 => s.config.timeout_ms = 1,
            2 => s.config.cancel_flag = Some(std::sync::atomic::AtomicBool::new(false).into()),
            3 => s.config.count_instructions = true,
            4 => s.config.typed_copy_limits.max_work = 0,
            5 => s.config.max_instructions = 50, // Last push is step 51.
            6 => s.dispatch_deadline = Some(std::time::Instant::now()),
            _ => unreachable!(),
        }
        reference.state.config.count_instructions = true;
        ordinary(s, 2);
        ordinary(&mut reference.state, 2);
        compare_lists(s, &reference.state);
        assert_eq!(s.heap.stats().total_allocs, 2);
        assert_eq!(s.heap.stats().elided_allocs, 0);
        assert!(elements(s).is_empty());
    }
}

fn indexed_trim_body(mode: i8) -> List<I> {
    use crate::instruction::TextSubOpcode;
    let mut seq = guarded_read();
    seq.truncate(5);
    seq[3] = I::JmpNot {
        cond: Reg(2),
        offset: 11,
    };
    seq.extend([
        I::LoadSmallI {
            dst: Reg(1),
            value: mode,
        },
        I::TextExtended {
            sub_op: TextSubOpcode::Trim as u8,
            operands: vec![3, 2, 1],
        },
        I::Mov {
            dst: Reg(5),
            src: Reg(3),
        },
        I::TextExtended {
            sub_op: TextSubOpcode::HasPrefix as u8,
            operands: vec![4, 5, 6],
        },
        I::JmpNot {
            cond: Reg(4),
            offset: 3,
        },
        I::CloneTyped {
            dst: Reg(6),
            src: Reg(5),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        I::DropTyped {
            src: Reg(6),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        I::DropTyped {
            src: Reg(5),
            type_ref: TypeRef::Concrete(TypeId::TEXT),
        },
        I::LoadUnit { dst: Reg(3) },
        I::Ret { value: Reg(4) },
    ]);
    seq
}

#[test]
fn indexed_trim_stops_at_the_owner_boundary_and_does_not_replay_the_tail() {
    let mut vm = indexed_frame(&indexed_trim_body(0), "  original  ");
    let state = &mut vm.state;
    let m = state.module.clone();
    state.set_reg(Reg(6), Value::from_small_string("ori").unwrap());
    let first = elements(state)[0];
    let mut pc = 0;
    for _ in 0..6 {
        decode_instruction(&m.bytecode, &mut pc).unwrap();
    }
    let site = pc;
    for _ in 6..10 {
        decode_instruction(&m.bytecode, &mut pc).unwrap();
    }
    let initial = state.heap.stats().total_allocs;
    let (failed_at, op, result) = indexed::run(state, &m.bytecode, 0).unwrap();
    assert_eq!((failed_at, op), (site, Opcode::TextExtended));
    assert!(matches!(result, Ok(DispatchResult::Continue)));
    assert_eq!(
        (state.pc(), state.global_instruction_count),
        (pc as u32, 10)
    );
    let owner = state.get_reg(Reg(3));
    assert_ne!(owner.to_bits(), first);
    assert_eq!(owner.to_bits(), state.get_reg(Reg(5)).to_bits());
    assert_eq!(state.read_text(owner).as_deref(), Some("original"));
    assert_eq!(state.heap.stats().total_allocs, initial + 1);
    assert!(state.get_reg(Reg(4)).as_bool());
    // Exactly one ordinary Clone may publish the escaping copy.
    ordinary(state, 1);
    let copy = state.get_reg(Reg(6));
    assert_ne!(copy.to_bits(), owner.to_bits());
    assert_eq!(state.read_text(copy).as_deref(), Some("original"));
    assert_eq!(elements(state)[0], first);
}

#[test]
fn indexed_trim_rejects_bad_mode_at_the_charged_envelope_once() {
    let seq = indexed_trim_body(3);
    let mut vm = indexed_frame(&seq, " x ");
    let mut oracle = indexed_frame(&seq, " x ");
    let s = &mut vm.state;
    let m = s.module.clone();
    let (site, op, result) = indexed::run(s, &m.bytecode, 0).unwrap();
    assert_eq!(op, Opcode::TextExtended);
    let reference = &mut oracle.state;
    reference.global_instruction_count = 0;
    ordinary(reference, 6);
    assert_eq!(site, reference.pc() as usize);
    reference.global_instruction_count += 1;
    reference.set_pc(reference.pc() + 1);
    let Err(expected) = DISPATCH_TABLE[op as usize](reference) else {
        panic!("invalid mode")
    };
    let Err(actual) = result else {
        panic!("indexed trim accepted an invalid mode")
    };
    assert_eq!(actual.to_string(), expected.to_string());
    assert_eq!(s.call_stack.current().unwrap().operand_end, u32::MAX);
    assert_eq!(s.global_instruction_count, 7);
    compare_lists(s, reference);
}

#[test]
fn indexed_trim_preserves_every_partial_budget_and_cancellation_boundary() {
    use crate::interpreter::{InterpreterError, dispatch_loop_table};
    use std::sync::{Arc, atomic::AtomicBool};
    let seq = indexed_trim_body(0);
    for cancel in [false, true] {
        for steps in 1..=14 {
            let mut vm = indexed_frame(&seq, " a ");
            let mut oracle = indexed_frame(&seq, " a ");
            for (s, counted) in [(&mut vm.state, false), (&mut oracle.state, true)] {
                s.transient.leave(false);
                if counted {
                    // Keep both the indexed plan and the independent Trim
                    // loan unavailable on the wire reference machine.
                    s.transient.admit(&s.module, 0);
                }
                s.set_reg(Reg(6), Value::from_small_string("a").unwrap());
                s.global_instruction_count = POLL_MASK - steps;
                s.config.count_instructions = counted;
                s.config.max_instructions = POLL_MASK;
                s.config.cancel_flag = Some(Arc::new(AtomicBool::new(cancel)));
                let error = dispatch_loop_table(s).unwrap_err();
                assert!(
                    matches!(error, InterpreterError::InstructionLimitExceeded { count, limit }
                    if count == POLL_MASK + 1 && limit == if cancel { 0 } else { POLL_MASK })
                );
                assert_eq!(s.call_stack.current().unwrap().operand_end, u32::MAX);
                assert_eq!(s.transient.numeric_loops.indexed.sites.is_empty(), counted);
            }
            compare_lists(&vm.state, &oracle.state);
        }
    }
}

#[test]
fn fitting_seed_initializes_spare_slots_and_refuses_an_unpaid_poll() {
    use crate::interpreter::dispatch_table::{
        handlers::list_storage::resolve_live_list_view, osr_construction,
    };
    for (len, value, interrupt) in [(8, -0.0, false), (7, 3.25, false), (7, -0.0, true)] {
        let mut seq = append_body(8, len);
        seq.insert(2, I::LoadF { dst: Reg(1), value });
        let (mut vm, _, _) = frame(&seq, 0);
        let (mut reference, _, _) = frame(&seq, 0);
        let (s, oracle) = (&mut vm.state, &mut reference.state);
        s.config.timeout_ms = 0;
        s.config.max_instructions = 0;
        oracle.config.count_instructions = true;
        ordinary(s, 1);
        ordinary(oracle, 1);
        if interrupt {
            // NewList can run, but its last push crosses the next poll.
            s.global_instruction_count = 225;
            oracle.global_instruction_count = 225;
            let deadline = Some(std::time::Instant::now());
            s.dispatch_deadline = deadline;
            let image = s.module.clone();
            assert!(
                osr_construction::advance(s, &image.bytecode, ID, 0, deadline)
                    .unwrap()
                    .is_none()
            );
            ordinary(oracle, 1);
        } else {
            ordinary(s, 1);
            ordinary(oracle, 7 + 6 * (len as u64 - 1) + 4);
        }
        compare_lists(s, oracle);
        let (data, count) = resolve_live_list_view(s, s.get_reg(LIST), false).unwrap();
        assert_eq!(count, if interrupt { 0 } else { len as u64 });
        let backing = s.heap.get_object(data.cast()).unwrap();
        assert_eq!(backing.type_id(), TypeId::LIST);
        assert_eq!(backing.data_slice().len(), 8 * size_of::<Value>());
        for (i, word) in backing.data_slice().chunks_exact(8).enumerate() {
            let bits = if i < count as usize {
                value.to_bits()
            } else {
                0
            };
            assert_eq!(word, bits.to_ne_bytes());
        }
        assert_eq!(s.heap.stats().total_allocs, 2);
        assert_eq!(s.heap.stats().elided_allocs, 0);
        assert_eq!(s.heap.stats().peak_bytes, oracle.heap.stats().peak_bytes);
    }
}
