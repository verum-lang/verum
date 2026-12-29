//! Start precisely at a linked edge after one real turn. A fallback to
//! ordinary entry cannot accidentally satisfy the positive batch check.
use super::super::tests::cycle::{Loop, ROUND, enter_cycle, fixture};
use super::{Edge, FunctionId, InterpreterState, Opcode, Reg, Site, batch};
use crate::{Instruction, bytecode::decode_instruction, value::Value};

#[cfg(feature = "heap_census")]
fn assert_three_returns(s: &InterpreterState, requested: u16, full: u16) {
    let report = s.heap.census();
    assert!(report.complete);
    assert_eq!(report.iteration_losses, 0);
    assert_eq!(report.iteration_runs.len(), 1);
    let (run, n) = report.iteration_runs[0];
    assert_eq!(n, 1);
    assert_eq!((run.caller, run.header), (FunctionId(1), 0));
    assert_eq!(run.target, FunctionId(0));
    let start = s.module.get_function(run.caller).unwrap().bytecode_offset;
    let mut pc = (start + run.return_pc) as usize;
    assert!(matches!(
        decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
        Instruction::IsVar { .. }
    ));
    assert!(!run.bind_paid);
    assert_eq!(run.requested_turns, requested);
    assert_eq!(run.projected_turns, 3);
    assert_eq!(run.full_turns, full);
    if full < 3 {
        assert_eq!(report.iteration_early_exits, Default::default());
    }
    assert_eq!(run.exit_pc, s.pc());
    assert_eq!(run.scheduled_steps, ROUND);
    assert_eq!(run.charged_steps, s.global_instruction_count - ROUND);
}

fn first_turn(s: &mut InterpreterState) -> (Edge, usize) {
    s.config.max_instructions = ROUND;
    enter_cycle(s);
    assert_eq!(s.global_instruction_count, ROUND);
    assert_eq!(s.pc(), 0);
    assert_eq!(s.call_stack.depth(), 1);
    s.config.max_instructions = 0;
    linked_edge(s)
}

fn linked_edge(s: &mut InterpreterState) -> (Edge, usize) {
    let site = Site::header(s, false).unwrap();
    let call = s.bound_cache.prefix(&s.module, site).unwrap();
    let edge = Edge::link(s, FunctionId(0), call.resume).unwrap();
    let slot = s
        .transient
        .iterations
        .slots
        .iter()
        .position(|entry| matches!(entry, Some((FunctionId(0), Some(_)))))
        .unwrap();
    (edge, slot)
}

#[test]
fn terminal_admission_rechecks_poll_fuel_and_receiver_epoch_after_the_last_store() {
    use super::super::tests::cycle::terminal::{EMPTY, PREFIX, TURN, image};
    use std::{
        sync::{Arc, atomic::AtomicBool},
        time::Instant,
    };
    use verum_common::cbgr::GEN_MAX;

    const HEADER: u64 = super::POLL_MASK + 1 - EMPTY / 2;
    const DUE: u64 = HEADER + EMPTY;
    for mode in ["exact", "short", "cancel", "expired", "unarmed", "epoch"] {
        let mut vm = image(false);
        let s = &mut vm.state;
        s.config.timeout_ms = 0;
        s.global_instruction_count = HEADER - PREFIX;
        s.config.max_instructions = HEADER - TURN;
        enter_cycle(s);
        assert_eq!((s.global_instruction_count, s.pc()), (HEADER - TURN, 0));
        let (edge, slot) = linked_edge(s);
        let epoch = s.heap.current_epoch();
        s.config.max_instructions = DUE;
        match mode {
            "exact" => {}
            "short" => s.config.max_instructions -= 1,
            "cancel" => s.config.cancel_flag = Some(Arc::new(AtomicBool::new(false))),
            "expired" => s.dispatch_deadline = Some(Instant::now()),
            "unarmed" => s.config.timeout_ms = 1000,
            "epoch" => {
                // The last payload retires generation MAX. The numeric
                // turn is valid, but its loan cannot authorize the exit.
                let next = s.heap.next_generation() + 1;
                assert_eq!(s.heap.transfer_budget(GEN_MAX - next, 0), Some(next));
            }
            _ => unreachable!(),
        }
        let before = s.heap.stats().clone();
        // Bypass whole-turn scheduling so the terminal comparison really
        // runs even with a short budget or a cancellable poll crossing.
        batch::run(s, &edge, slot, 2, TURN, false)
            .unwrap()
            .expect("last payload turn");
        let committed = mode == "exact";
        let returns = 1 + u64::from(committed);
        let count = if committed { DUE } else { HEADER };
        let after = s.heap.stats();
        assert_eq!(s.global_instruction_count, count, "{mode}");
        assert_eq!(after.total_allocs - before.total_allocs, returns, "{mode}");
        assert_eq!(after.total_frees - before.total_frees, returns, "{mode}");
        assert_eq!(s.heap.current_epoch() != epoch, mode == "epoch");
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.get_reg(Reg(3)).bits(), Value::from_f64(9.).bits());
        if committed {
            assert!(s.get_reg(Reg(1)).is_unit());
            assert_eq!(s.get_reg(Reg(2)).bits(), Value::from_bool(true).bits());
            let caller = s.call_stack.current().unwrap().function;
            let start = s.module.get_function(caller).unwrap().bytecode_offset;
            let mut pc = (start + s.pc()) as usize;
            assert!(matches!(
                decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
                Instruction::JmpIf { cond: Reg(2), .. }
            ));
        } else {
            assert_eq!(s.pc(), edge.header, "{mode}");
            assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(3));
        }
        #[cfg(feature = "heap_census")]
        {
            let exits = s.heap.census_early_exits();
            assert_eq!(exits.producer_branch, 1, "{mode}");
            assert_eq!(exits.terminal_committed, u64::from(committed), "{mode}");
        }
    }
}

#[cfg(feature = "heap_census")]
#[test]
fn early_exits_distinguish_taken_branch_from_request_limit() {
    use crate::interpreter::IterationEarlyExits;
    // The cursor reaches 8 after one ordinary and three private turns.
    // Only an additional request observes the comparison at 8.
    for (requested, branches) in [(4u16, 1), (3, 0)] {
        let mut vm = fixture(8, Loop::Borrowed);
        let s = &mut vm.state;
        let (edge, slot) = first_turn(s);
        batch::run(s, &edge, slot, u64::from(requested), ROUND, false)
            .unwrap()
            .expect("private prefix");
        assert_three_returns(s, requested, 3);
        assert_eq!(
            s.heap.census().iteration_early_exits,
            IterationEarlyExits {
                producer_branch: branches,
                ..Default::default()
            }
        );
        assert_eq!((s.pc(), s.global_instruction_count), (0, 4 * ROUND));
        assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(6));
    }
}

#[test]
fn private_turns_match_physical_inactive_slots_and_cbgr_lifetimes() {
    compare_three_turns(false);
}

#[test]
fn epoch_rollover_finishes_the_return_but_refuses_the_next_private_store() {
    compare_three_turns(true);
}

fn compare_three_turns(rollover: bool) {
    use verum_common::cbgr::{GEN_INITIAL, GEN_MAX};

    let execute = |private| {
        let mut vm = fixture(98, Loop::Borrowed);
        let s = &mut vm.state;
        let (edge, slot) = first_turn(s);
        let base = s.registers.top() as u32;
        let vacancy = s.registers.get(base, Reg(2));
        assert!(vacancy.is_regular_ptr());
        if rollover {
            // Issue MAX-2 and MAX-1, then the ordinary return at MAX must
            // roll the heap epoch. Only the private path attempts a fourth
            // turn on the same loan. Ignore all synthetic setup charges.
            let next = s.heap.next_generation() + 1;
            assert_eq!(s.heap.transfer_budget(GEN_MAX - 2 - next, 0), Some(next));
        }
        let epoch = s.heap.current_epoch();
        let before = s.heap.stats().clone();
        if private {
            let requested = if rollover { 4 } else { 3 };
            batch::run(s, &edge, slot, requested, ROUND, false)
                .unwrap()
                .expect("private turns");
        } else {
            for turn in 2..=4 {
                s.config.max_instructions = turn * ROUND;
                enter_cycle(s);
            }
        }
        assert_eq!(s.global_instruction_count, ROUND * 4);
        assert_eq!(s.heap.stats().total_allocs - before.total_allocs, 3);
        assert_eq!(s.heap.stats().total_frees - before.total_frees, 3);
        assert_eq!(
            s.heap.current_epoch(),
            epoch.wrapping_add(u16::from(rollover))
        );
        let next = s.heap.next_generation();
        if rollover {
            assert_eq!(next, GEN_INITIAL);
        }
        let record = super::super::memory_collections::direct_record(s, s.get_reg(Reg(0))).unwrap();
        assert_eq!(record.field(0).unwrap().try_as_i64(), Some(8));
        assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(6));
        #[cfg(feature = "heap_census")]
        {
            let census = s.heap.census();
            assert_eq!(census.iteration_batches, u64::from(private));
            assert_eq!(census.elided_method_frames, if private { 3 } else { 0 });
            assert_eq!(census.materialized_method_frames, 0);
            if private {
                // No loop-carried Float input. Only r3 and r4 are delayed.
                // Rolling the epoch flushes the second image before the third.
                let (run, n) = census.iteration_runs[0];
                assert_eq!(n, 1);
                assert_eq!(run.full_turns, 3);
                assert_eq!(census.iteration_early_exits.store_guard, u64::from(rollover));
                assert_eq!(run.carried_turns, if rollover { 1 } else { 2 });
                assert_eq!(run.forwarded_lanes, 0);
                assert_eq!(run.saved_writes, 2 * u32::from(run.carried_turns));
            }
        }
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.pc(), 0);
        assert_eq!(s.registers.top(), base as usize);
        assert!(
            s.call_stack
                .current()
                .unwrap()
                .receiver_may_be_borrowed(Reg(0))
        );
        let slots = std::array::from_fn::<_, 6, _>(|i| s.registers.get(base, Reg(i as u16)).bits());
        let borrow = Value::cbgr_regref(0, s.registers.get_generation(0), true);
        assert_eq!(
            slots,
            [
                borrow.bits(),
                Value::from_i64(8).bits(),
                vacancy.bits(),
                vacancy.bits(),
                Value::unit().bits(),
                vacancy.bits()
            ]
        );
        // Reading a generation requires a live slot. Reopen both windows once.
        assert_eq!(s.registers.push_frame(6), base);
        let lifetimes =
            std::array::from_fn::<_, 6, _>(|i| s.registers.get_generation_epoch(base + i as u32));
        (
            lifetimes,
            s.heap.stats().total_bytes - before.total_bytes,
            s.heap.stats().elided_allocs - before.elided_allocs,
            next,
        )
    };
    assert_eq!(execute(true), execute(false));
}

#[test]
fn fuel_refusal_after_one_return_materializes_only_the_unfinished_turn() {
    let mut vm = fixture(98, Loop::Borrowed);
    let s = &mut vm.state;
    let (edge, slot) = first_turn(s);
    let before = s.heap.stats().clone();
    // Deliberately over-schedule the private runner to test its own barrier.
    // After one full return the next SetF is paid, the constructor is not.
    s.config.max_instructions = 2 * ROUND + 9;
    let (_, opcode) = batch::run(s, &edge, slot, 3, ROUND, false)
        .unwrap()
        .expect("materialized producer");
    assert_eq!(opcode, Opcode::SetF);
    assert_eq!(s.global_instruction_count, s.config.max_instructions);
    assert_eq!(s.heap.stats().total_allocs - before.total_allocs, 1);
    assert_eq!(s.heap.stats().total_frees - before.total_frees, 1);
    assert_eq!(s.heap.stats().elided_allocs - before.elided_allocs, 1);
    assert_eq!(s.call_stack.depth(), 2);
    let parent = s.call_stack.parent().unwrap();
    assert_eq!(parent.pc, edge.call.resume);
    assert_eq!(
        s.registers.get(parent.reg_base, Reg(1)).try_as_i64(),
        Some(2)
    );
    assert_eq!(s.call_stack.current().unwrap().function, edge.call.target);
    let start = s
        .module
        .get_function(edge.call.target)
        .unwrap()
        .bytecode_offset;
    let mut pc = (start + s.pc()) as usize;
    assert!(matches!(
        decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
        Instruction::MakeVariantTyped { tag: 1, .. }
    ));
    for (slot, value) in [(1, 6), (2, 98), (4, 4), (5, 2)] {
        assert_eq!(s.get_reg(Reg(slot)).try_as_i64(), Some(value));
    }
    assert!(!s.get_reg(Reg(3)).is_truthy());
    let record = super::super::memory_collections::direct_record(s, s.get_reg(Reg(0))).unwrap();
    assert_eq!(record.field(0).unwrap().try_as_i64(), Some(6));
}

#[test]
fn indexed_alias_sees_each_private_store_before_the_next_receiver_read() {
    for turns in 1..=4 {
        let mut vm = fixture(98, Loop::BorrowedAlias);
        let s = &mut vm.state;
        let (edge, slot) = first_turn(s);
        assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(2));
        batch::run(s, &edge, slot, turns, ROUND, false)
            .unwrap()
            .expect("shared backing still permits private turns");
        assert_eq!(s.global_instruction_count, ROUND * (turns + 1));
        assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(2 + 2 * turns as i64));
    }
}

#[test]
fn repeated_reads_recheck_each_index_and_leave_the_exact_unpaid_prefix_on_miss() {
    use crate::TypeId;
    let mut vm = fixture(98, Loop::BorrowedShort);
    let s = &mut vm.state;
    // The caller reads at indices 0, 2, 4, then 6. The first turn is
    // physical. Two private turns must see different elements, and the
    // last one must decline before publishing any indexed arithmetic.
    let mut words = |ty, values: &[Value]| {
        let object = s
            .heap
            .alloc_with_init(ty, size_of_val(values), |bytes| {
                for (to, value) in bytes.chunks_exact_mut(size_of::<Value>()).zip(values) {
                    to.copy_from_slice(&value.bits().to_ne_bytes());
                }
            })
            .unwrap();
        Value::from_ptr(object.as_ptr())
    };
    let data = words(TypeId::UNIT, &[1., 2., 3., 4., 5., 6.].map(Value::from_f64));
    let six = Value::from_i64(6);
    let owner = words(TypeId::LIST, &[six, six, data]);
    s.set_reg(Reg(5), owner);
    let (edge, slot) = first_turn(s);
    batch::run(s, &edge, slot, 4, ROUND, false)
        .unwrap()
        .expect("two completed reads followed by an out-of-bounds projection");
    assert_eq!(s.global_instruction_count, 4 * ROUND - 9);
    #[cfg(feature = "heap_census")]
    assert_three_returns(s, 4, 2);
    assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(6));
    // Last complete turn used values 5 and 2. Its final r3 is
    // (5 + 2) + (((5 + 2) + 5) + 2).
    assert_eq!(s.get_reg(Reg(3)).bits(), Value::from_f64(21.).bits());
    let parent = s.call_stack.current().unwrap().function;
    let start = s.module.get_function(parent).unwrap().bytecode_offset as usize;
    let mut pc = start + s.pc() as usize;
    assert!(matches!(
        decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
        Instruction::LoadI { dst: Reg(4), .. }
    ));
}

#[test]
fn recycled_banks_recompute_invariants_on_each_new_loan() {
    use super::super::memory_collections::{RecordUpdate, direct_record};
    use super::super::tests::cycle::invariant_fixture;
    use crate::interpreter::{InterpreterError, dispatch_table::dispatch_loop_table};

    let mut vm = invariant_fixture(1);
    let s = &mut vm.state;
    let owner = s.get_reg(Reg(0));
    let (edge, slot) = first_turn(s);
    let restart = |s: &mut InterpreterState, factor| {
        assert!(
            RecordUpdate::borrow(s, owner)
                .unwrap()
                .try_store_scalar(0, Value::from_i64(2))
        );
        s.set_reg(Reg(3), Value::from_i64(factor));
    };

    // Keep the VM, bytecode, cursor, list and linked site. Populate both
    // banks, inspect bank zero after one turn, then bank one after two.
    // Only the external factor changes the first read at index 2 * r3.
    for (factor, turns) in [(1, 2_u64), (2, 1), (0, 2), (2, 2)] {
        restart(s, factor);
        let before = s.global_instruction_count;
        batch::run(s, &edge, slot, turns, ROUND, false)
            .unwrap()
            .expect("private turns at the same linked site");
        assert_eq!((s.pc(), s.call_stack.depth()), (0, 1));
        assert_eq!(s.global_instruction_count - before, turns * ROUND);
        let payload = 2 * turns as i64;
        let x = (2 * factor + 1) as f64;
        let y = (payload + 1) as f64;
        assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(payload));
        assert_eq!(
            s.get_reg(Reg(2)).bits(),
            Value::from_f64(2. * x + 3. * y).bits()
        );
        assert_eq!(s.get_reg(Reg(3)).try_as_i64(), Some(factor));
        assert_eq!(
            s.get_reg(Reg(4)).bits(),
            Value::from_f64(3. * x + 5. * y).bits()
        );
        let cursor = direct_record(s, owner).unwrap();
        assert_eq!(cursor.field(0).unwrap().try_as_i64(), Some(payload + 2));
    }

    // Index 6 now fails on the first read. No old index can mask the
    // failure and no earlier loan's pending scratch may be restored.
    restart(s, 3);
    let sentinel = Value::from_f64(-17.5);
    s.set_reg(Reg(4), sentinel);
    let before = s.global_instruction_count;
    batch::run(s, &edge, slot, 2, ROUND, false)
        .unwrap()
        .expect("only the cursor and projection commit");
    assert_eq!(s.global_instruction_count - before, ROUND - 9);
    assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(2));
    assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(2));
    assert_eq!(s.get_reg(Reg(4)).bits(), sentinel.bits());
    let cursor = direct_record(s, owner).unwrap();
    assert_eq!(cursor.field(0).unwrap().try_as_i64(), Some(4));
    #[cfg(feature = "heap_census")]
    {
        let census = s.heap.census();
        assert!(census.complete);
        assert_eq!(census.iteration_losses, 0);
        // Only the second visit of each two-turn loan replaces an image.
        let carried = census
            .iteration_runs
            .iter()
            .map(|(run, n)| u64::from(run.carried_turns) * *n)
            .sum::<u64>();
        assert_eq!(carried, 3);
    }
    s.transient.leave(false);
    assert!(matches!(
        dispatch_loop_table(s),
        Err(InterpreterError::IndexOutOfBounds {
            index: 6,
            length: 6
        })
    ));
    assert_eq!(s.global_instruction_count - before, ROUND - 9 + 3);
}

#[test]
fn recycled_banks_recheck_the_live_length_of_the_same_list() {
    use super::super::memory_collections::{RecordUpdate, direct_record, set_field};
    use super::super::tests::cycle::invariant_fixture;
    use crate::interpreter::{InterpreterError, dispatch_table::dispatch_loop_table};

    let mut vm = invariant_fixture(2);
    let s = &mut vm.state;
    let owner = s.get_reg(Reg(0));
    let list = s.get_reg(Reg(5));
    let (edge, slot) = first_turn(s);
    let sentinel = Value::from_f64(-17.5);

    // Two turns populate both banks. Change only the List length. Its
    // header, capacity, backing, index (2 * r3) and initialized data stay put.
    for len in [6, 4, 6, 4] {
        s.set_pc(0);
        assert!(
            RecordUpdate::borrow(s, owner)
                .unwrap()
                .try_store_scalar(0, Value::from_i64(2))
        );
        s.set_reg(Reg(4), Value::from_i64(len));
        set_field(s, Reg(5), 0, Reg(4)).unwrap();
        s.set_reg(Reg(4), sentinel);
        let before = s.global_instruction_count;
        batch::run(s, &edge, slot, 2, ROUND, false)
            .unwrap()
            .expect("private projection");
        assert_eq!(s.get_reg(Reg(5)).bits(), list.bits());
        let cursor = direct_record(s, owner).unwrap();
        if len == 6 {
            assert_eq!(s.global_instruction_count - before, 2 * ROUND);
            assert_eq!(s.pc(), 0);
            assert_eq!(cursor.field(0).unwrap().try_as_i64(), Some(6));
            assert_eq!(s.get_reg(Reg(2)).bits(), Value::from_f64(25.).bits());
            assert_eq!(s.get_reg(Reg(4)).bits(), Value::from_f64(40.).bits());
        } else {
            assert_eq!(s.global_instruction_count - before, ROUND - 9);
            assert_eq!(cursor.field(0).unwrap().try_as_i64(), Some(4));
            assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(2));
            assert_eq!(s.get_reg(Reg(4)).bits(), sentinel.bits());
        }
    }
    let before = s.global_instruction_count;
    s.transient.leave(false);
    assert!(matches!(
        dispatch_loop_table(s),
        Err(InterpreterError::IndexOutOfBounds {
            index: 4,
            length: 4
        })
    ));
    assert_eq!(s.global_instruction_count - before, 3);
}

#[test]
fn invariant_product_keeps_payload_reads_live_across_batch_exits_and_fuel() {
    use super::super::tests::cycle::invariant_fixture;
    use crate::interpreter::{InterpreterError, dispatch_table::dispatch_loop_table};

    // Caller suffix: LoadI, MulI, GetE, GetE, four AddF and Jmp. At
    // payload 6 the first read still succeeds, the second is out of bounds.
    const PREFIX: u64 = 4 * ROUND - 9;
    const FAULT: u64 = PREFIX + 4;
    for factor in [1_i64, 2] {
        for fuel in (PREFIX..=FAULT).chain([0]) {
            let execute = |private: bool| {
                let mut vm = invariant_fixture(factor);
                let s = &mut vm.state;
                let owner = s.get_reg(Reg(0));
                let list = s.get_reg(Reg(5));
                if private {
                    let (edge, slot) = first_turn(s);
                    s.config.max_instructions = fuel;
                    batch::run(s, &edge, slot, 4, ROUND, false)
                        .unwrap()
                        .expect("two private turns and the last committed projection");
                    assert_eq!(s.global_instruction_count, PREFIX);
                    #[cfg(feature = "heap_census")]
                    assert_three_returns(s, 4, 2);
                    // The commit includes the cursor update and payload Mov,
                    // but none of the partially evaluated read window.
                    let caller = s.call_stack.current().unwrap().function;
                    let start = s.module.get_function(caller).unwrap().bytecode_offset;
                    let mut pc = (start + s.pc()) as usize;
                    assert!(matches!(
                        decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
                        Instruction::LoadI {
                            dst: Reg(4),
                            value: 2
                        }
                    ));
                    assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(6));
                    assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(6));
                    let x = (2 * factor + 1) as f64;
                    assert_eq!(
                        s.get_reg(Reg(4)).bits(),
                        Value::from_f64(3. * x + 5. * 5.).bits()
                    );
                }
                // The counted reference runs the entire program from PC 0.
                // The batch resumes at the first unpaid caller instruction.
                s.transient.leave(false);
                s.config.count_instructions = !private;
                s.config.max_instructions = fuel;
                let error = dispatch_loop_table(s).expect_err("fuel or indexed read must stop");
                if fuel != 0 && fuel < FAULT {
                    assert!(
                        matches!(&error, InterpreterError::InstructionLimitExceeded {
                        count, limit
                    } if *limit == fuel && *count == fuel + 1)
                    );
                    assert_eq!(s.global_instruction_count, fuel + 1);
                } else {
                    assert!(matches!(
                        &error,
                        InterpreterError::IndexOutOfBounds {
                            index: 6,
                            length: 6
                        }
                    ));
                    assert_eq!(s.global_instruction_count, FAULT);
                }
                assert_eq!(s.call_stack.depth(), 1);
                assert_eq!(s.get_reg(Reg(0)).bits(), owner.bits());
                assert_eq!(s.get_reg(Reg(5)).bits(), list.bits());
                assert_eq!(s.get_reg(Reg(3)).try_as_i64(), Some(factor));
                let cursor = super::super::memory_collections::direct_record(s, owner).unwrap();
                assert_eq!(cursor.field(0).unwrap().try_as_i64(), Some(8));
                let generation = s.heap.next_generation();
                let stats = s.heap.stats();
                (
                    format!("{error:?}"),
                    s.call_stack.current().unwrap().function,
                    s.pc(),
                    s.global_instruction_count,
                    [1, 2, 3, 4].map(|i| s.get_reg(Reg(i)).bits()),
                    [0, 1, 2, 3, 4, 5].map(|i| s.registers.get_generation_epoch(i)),
                    s.registers.top(),
                    generation,
                    stats.total_allocs,
                    stats.total_frees,
                )
            };
            assert_eq!(execute(true), execute(false), "factor={factor} fuel={fuel}");
        }
    }
}

#[test]
fn carried_float_and_scratch_match_dispatch_on_every_exit_from_the_read_window() {
    use super::super::tests::cycle::accumulator_fixture;
    use crate::interpreter::{InterpreterError, dispatch_table::dispatch_loop_table};

    // The first real turn produces (2, 5.5). Two private turns must consume
    // the previous accumulator, producing (7, 19), then (19, 50). The next
    // payload, 6, is out of range on the second GetE only.
    const THIRD: u64 = 3 * ROUND;
    const MISS: u64 = 4 * ROUND - 9;
    const FAULT: u64 = MISS + 4;
    for fuel in (THIRD - 9..=THIRD).chain(MISS..=FAULT).chain([0]) {
        let execute = |private: bool| {
            let mut vm = accumulator_fixture();
            let s = &mut vm.state;
            let owner = s.get_reg(Reg(0));
            let list = s.get_reg(Reg(5));
            let stop_early = fuel != 0 && fuel <= THIRD;
            if private {
                let (edge, slot) = first_turn(s);
                assert_eq!(s.get_reg(Reg(3)).bits(), Value::from_f64(2.).bits());
                assert_eq!(s.get_reg(Reg(4)).bits(), Value::from_f64(5.5).bits());
                s.config.max_instructions = fuel;
                let requested = if stop_early { 2 } else { 4 };
                batch::run(s, &edge, slot, requested, ROUND, false)
                    .unwrap()
                    .expect("run the actual private batch");
                #[cfg(feature = "heap_census")]
                {
                    let census = s.heap.census();
                    assert!(census.complete);
                    let [(run, 1)] = census.iteration_runs.as_slice() else {
                        panic!("expected one private run");
                    };
                    // An incomplete second private turn has already copied
                    // r3, but restores r3 and r4. A later failed index must
                    // preserve the one successful replacement before it.
                    let expected = if stop_early && fuel < THIRD {
                        (0, 0, 0)
                    } else {
                        (1, 1, 2)
                    };
                    assert_eq!(
                        (run.carried_turns, run.forwarded_lanes, run.saved_writes),
                        expected,
                        "fuel={fuel}"
                    );
                }
                let (steps, acc, scratch) = if !stop_early {
                    #[cfg(feature = "heap_census")]
                    assert_three_returns(s, 4, 2);
                    (MISS, 19., 50.)
                } else if fuel == THIRD {
                    (THIRD, 19., 50.)
                } else if fuel >= THIRD - 5 {
                    // Only the index prefix is paid. Preserve its fresh
                    // read alongside the previous turn's accumulator.
                    (THIRD - 5, 7., 5.)
                } else {
                    (THIRD - 9, 7., 19.)
                };
                assert_eq!(s.global_instruction_count, steps);
                assert_eq!(s.get_reg(Reg(3)).bits(), Value::from_f64(acc).bits());
                assert_eq!(s.get_reg(Reg(4)).bits(), Value::from_f64(scratch).bits());
            }
            // Reference execution starts at PC 0 and charges every opcode.
            // The other path resumes at the first unpaid instruction.
            s.transient.leave(false);
            s.config.count_instructions = !private;
            s.config.max_instructions = fuel;
            let error = dispatch_loop_table(s).expect_err("fuel or invalid index");
            if fuel != 0 && fuel < FAULT {
                assert!(matches!(
                    &error,
                    InterpreterError::InstructionLimitExceeded { count, limit }
                        if *limit == fuel && *count == fuel + 1
                ));
            } else {
                assert!(matches!(
                    &error,
                    InterpreterError::IndexOutOfBounds {
                        index: 6,
                        length: 6
                    }
                ));
            }
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(s.registers.top(), 6);
            // Pointer words are local to each VM. Check their original
            // identities in place and compare every scalar slot by bits.
            assert_eq!(s.get_reg(Reg(0)).bits(), owner.bits());
            assert_eq!(s.get_reg(Reg(5)).bits(), list.bits());
            let cursor = super::super::memory_collections::direct_record(s, owner).unwrap();
            let pos = cursor.field(0).unwrap().try_as_i64();
            assert_eq!(pos, Some(if stop_early { 6 } else { 8 }));
            let live = [1, 2, 3, 4].map(|i| s.get_reg(Reg(i)).bits());
            let inactive = [0, 1, 2, 3, 4, 5].map(|i| s.registers.get(6, Reg(i)));
            assert!(inactive[2].is_regular_ptr());
            for i in [3, 5] {
                assert_eq!(inactive[i].bits(), inactive[2].bits());
            }
            // Reopen the retired producer window to read live generations.
            assert_eq!(s.registers.push_frame(6), 6);
            let lifetimes =
                std::array::from_fn::<_, 12, _>(|i| s.registers.get_generation_epoch(i as u32));
            let generation = s.heap.next_generation();
            let stats = s.heap.stats();
            (
                format!("{error:?}"),
                s.call_stack.current().unwrap().function,
                s.pc(),
                s.global_instruction_count,
                live,
                [0, 1, 4].map(|i| inactive[i].bits()),
                lifetimes,
                generation,
                s.heap.current_epoch(),
                (stats.total_allocs, stats.total_frees, stats.total_bytes),
                (
                    stats.cbgr_failures,
                    stats.generation_mismatches,
                    stats.epoch_violations,
                ),
            )
        };
        assert_eq!(execute(true), execute(false), "fuel={fuel}");
    }
}

#[test]
fn a_new_batch_cannot_reuse_checked_storage_after_the_owner_becomes_a_projection() {
    let mut vm = fixture(98, Loop::Borrowed);
    let s = &mut vm.state;
    warm(s);
    let owner = s.get_reg(Reg(5));
    let address = owner.as_ptr::<u8>().addr();
    assert!(s.cbgr_mutable_ptrs.insert(address));
    s.config.max_instructions = WARM + 2 * ROUND;
    charge_bind(s);
    assert!(s.cbgr_mutable_ptrs.remove(&address));
    assert_eq!(s.global_instruction_count, WARM + ROUND - 9);
    assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(8));
    let cursor = super::super::memory_collections::direct_record(s, s.get_reg(Reg(0))).unwrap();
    assert_eq!(cursor.field(0).unwrap().try_as_i64(), Some(10));
}

#[test]
fn projection_rebinding_an_active_loan_stops_before_the_second_private_store() {
    let mut vm = fixture(98, Loop::BorrowedRebind);
    let s = &mut vm.state;
    let root = s.get_reg(Reg(0));
    let (edge, slot) = first_turn(s);
    s.set_reg(Reg(0), root);
    batch::run(s, &edge, slot, 3, ROUND, false)
        .unwrap()
        .expect("one private turn");
    assert_eq!(s.global_instruction_count, ROUND * 2);
    assert_eq!((s.pc(), s.call_stack.depth()), (0, 1));
    assert_eq!(s.get_reg(Reg(0)).bits(), Value::from_f64(9.0).bits());
    let record = super::super::memory_collections::direct_record(s, root).unwrap();
    assert_eq!(record.field(0).unwrap().try_as_i64(), Some(4));
}

#[test]
fn every_new_loan_rechecks_register_generation_and_live_address_authority() {
    use super::super::memory_collections::RepeatedUpdate;
    let mut vm = fixture(98, Loop::Borrowed);
    let s = &mut vm.state;
    first_turn(s);
    let owner = s.get_reg(Reg(0));
    let address = owner.as_ptr::<u8>().addr();
    let generation = s.registers.get_generation(0);
    let old = Value::cbgr_regref(0, generation, true);
    let read_only = Value::cbgr_regref(0, generation, false);
    assert!(RepeatedUpdate::borrow(s, read_only, [0, 1], 0).is_none());
    assert!(RepeatedUpdate::borrow(s, old, [0, 1], 2).is_none());
    s.config.cbgr_enabled = true;
    s.registers.bump_generation(0);
    assert!(RepeatedUpdate::borrow(s, old, [0, 1], 0).is_none());
    let fresh = Value::cbgr_regref(0, s.registers.get_generation(0), true);
    assert!(s.cbgr_mutable_ptrs.insert(address));
    assert!(RepeatedUpdate::borrow(s, fresh, [0, 1], 0).is_none());
    assert!(s.cbgr_mutable_ptrs.remove(&address));
    let (mut loan, inputs) = RepeatedUpdate::borrow(s, fresh, [0, 1], 0).unwrap();
    assert_eq!(inputs[0].try_as_i64(), Some(2));
    assert!(!loan.store(Value::from_f64(9.0), 1));
    assert!(loan.store(Value::from_i64(11), 1));
    let record = super::super::memory_collections::direct_record(s, owner).unwrap();
    assert_eq!(record.field(0).unwrap().try_as_i64(), Some(11));
}

#[test]
fn protected_vacancy_materializes_at_uncharged_constructor_after_one_store() {
    let mut vm = fixture(98, Loop::Borrowed);
    let s = &mut vm.state;
    let (edge, slot) = first_turn(s);
    let base = s.registers.top() as u32;
    let vacancy = s.registers.get(base, Reg(2));
    let address = vacancy.as_ptr::<u8>().addr();
    assert!(s.cbgr_mutable_ptrs.insert(address));
    let before = s.heap.stats().total_allocs;
    let (_, opcode) = batch::run(s, &edge, slot, 3, ROUND, false)
        .unwrap()
        .expect("resume producer");
    assert!(s.cbgr_mutable_ptrs.remove(&address));
    assert_eq!(opcode, Opcode::SetF);
    #[cfg(feature = "heap_census")]
    {
        let census = s.heap.census();
        assert_eq!(census.iteration_batches, 0);
        assert_eq!(census.elided_method_frames, 0);
        assert_eq!(census.materialized_method_frames, 1);
        assert!(census.iteration_runs.is_empty());
        assert_eq!(census.iteration_losses, 0);
    }
    assert_eq!(s.heap.stats().total_allocs, before);
    assert_eq!(s.call_stack.depth(), 2);
    assert_eq!(s.call_stack.parent().unwrap().pc, edge.call.resume);
    assert_eq!(s.global_instruction_count, ROUND + 9);
    let mut pc = s.pc() as usize;
    assert!(matches!(
        decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
        Instruction::MakeVariantTyped { .. }
    ));
    for (slot, value) in [(1, 4), (2, 98), (4, 2), (5, 2)] {
        assert_eq!(s.get_reg(Reg(slot)).try_as_i64(), Some(value));
    }
    assert!(!s.get_reg(Reg(3)).is_truthy());
    let record = super::super::memory_collections::direct_record(s, s.get_reg(Reg(0))).unwrap();
    assert_eq!(record.field(0).unwrap().try_as_i64(), Some(4));
}

#[test]
fn a_value_receiver_or_rebound_borrow_cannot_reuse_the_previous_grant() {
    for mode in [Loop::Stable, Loop::BorrowedRebind] {
        let mut vm = fixture(98, mode);
        let s = &mut vm.state;
        let (edge, slot) = first_turn(s);
        let before = (
            s.global_instruction_count,
            s.pc(),
            s.get_reg(Reg(0)).bits(),
            s.heap.stats().total_allocs,
        );
        assert!(
            batch::run(s, &edge, slot, 3, ROUND, false)
                .unwrap()
                .is_none()
        );
        assert_eq!(
            before,
            (
                s.global_instruction_count,
                s.pc(),
                s.get_reg(Reg(0)).bits(),
                s.heap.stats().total_allocs
            )
        );
    }
}

#[cfg(feature = "heap_census")]
#[test]
fn ordinary_entry_counts_private_turns_but_not_the_first_real_call() {
    let mut vm = fixture(98, Loop::Borrowed);
    let s = &mut vm.state;
    s.config.max_instructions = 4 * ROUND;
    enter_cycle(s);
    assert_eq!(s.global_instruction_count, 4 * ROUND);
    let census = s.heap.census();
    assert!(census.complete);
    assert_eq!(census.iteration_batches, 1);
    assert_eq!(census.elided_method_frames, 3);
    assert_eq!(census.materialized_method_frames, 0);
    assert_three_returns(s, 3, 3);
}

const WARM: u64 = 4 * ROUND;

fn warm(s: &mut InterpreterState) -> u32 {
    s.config.max_instructions = WARM;
    enter_cycle(s);
    assert_eq!((s.global_instruction_count, s.pc()), (WARM, 0));
    assert_eq!(s.call_stack.depth(), 1);
    let key = Site::header(s, false).unwrap();
    s.bound_cache.prefix(&s.module, key).unwrap().resume
}

fn charge_bind(s: &mut InterpreterState) {
    use super::super::extended;
    s.global_instruction_count += 1;
    s.set_pc(1);
    assert!(matches!(
        extended::handle_extended(s),
        Ok(super::DispatchResult::Continue)
    ));
}

#[test]
fn warm_bind_counts_the_paid_instruction_once_and_skips_the_first_frame() {
    for turns in 1..=5 {
        let mut vm = fixture(98, Loop::Borrowed);
        let s = &mut vm.state;
        warm(s);
        s.config.max_instructions = WARM + turns * ROUND;
        charge_bind(s);
        assert_eq!(s.global_instruction_count, s.config.max_instructions);
        assert_eq!((s.call_stack.depth(), s.pc()), (1, 0));
        let record = super::super::memory_collections::direct_record(s, s.get_reg(Reg(0))).unwrap();
        assert_eq!(
            record.field(0).unwrap().try_as_i64(),
            Some(8 + 2 * turns as i64)
        );
        #[cfg(feature = "heap_census")]
        {
            let census = s.heap.census();
            assert_eq!(census.iteration_batches, 2);
            assert_eq!(census.elided_method_frames, 3 + turns);
            assert_eq!(census.materialized_method_frames, 0);
            assert_eq!(census.iteration_runs.len(), 2);
            let (warm, count) = census
                .iteration_runs
                .iter()
                .find(|(run, _)| run.bind_paid)
                .unwrap();
            assert_eq!(*count, 1);
            assert_eq!(u64::from(warm.requested_turns), turns);
            assert_eq!(u64::from(warm.projected_turns), turns);
            assert_eq!(u64::from(warm.full_turns), turns);
            assert_eq!(warm.charged_steps, turns * ROUND - 1);
        }
    }
}

fn configure_poll(s: &mut InterpreterState, mode: &str) {
    use std::{
        sync::{Arc, atomic::AtomicBool},
        time::{Duration, Instant},
    };

    s.config.timeout_ms = 0;
    match mode {
        "plain" => {}
        "flag" | "cancelled" => {
            s.config.cancel_flag = Some(Arc::new(AtomicBool::new(mode == "cancelled")));
        }
        "deadline" => s.dispatch_deadline = Some(Instant::now() + Duration::from_secs(60)),
        "expired" => s.dispatch_deadline = Some(Instant::now()),
        "uninstalled" => s.config.timeout_ms = 1000,
        _ => unreachable!(),
    }
}

#[test]
fn first_loan_checks_the_crossing_store_and_keeps_the_bind_unpaid() {
    // One real turn and eight private turns reach 252. The next SetF
    // would cross 256. A refusal must leave the cursor at 18.
    for (mode, limit, completed) in [
        ("plain", 26 * ROUND, 26),
        ("plain", 26 * ROUND - 1, 25),
        ("deadline", 26 * ROUND, 26),
        ("expired", 26 * ROUND, 9),
        ("uninstalled", 26 * ROUND, 9),
        ("flag", 26 * ROUND, 9),
        ("cancelled", 26 * ROUND, 9),
    ] {
        let mut vm = fixture(98, Loop::Borrowed);
        let s = &mut vm.state;
        configure_poll(s, mode);
        s.config.max_instructions = limit;
        enter_cycle(s);
        assert_eq!(s.global_instruction_count, completed * ROUND, "{mode}");
        assert_eq!((s.call_stack.depth(), s.pc()), (1, 0), "{mode}");
        let record = super::super::memory_collections::direct_record(s, s.get_reg(Reg(0))).unwrap();
        assert_eq!(
            record.field(0).unwrap().try_as_i64(),
            Some(2 * completed as i64),
            "{mode}"
        );
        #[cfg(feature = "heap_census")]
        {
            let census = s.heap.census();
            assert!(census.complete);
            assert_eq!(census.iteration_batches, 1);
            assert_eq!(census.elided_method_frames, completed - 1);
            assert_eq!(census.materialized_method_frames, 0);
            assert_eq!(census.iteration_runs.len(), 1);
            let (run, n) = census.iteration_runs[0];
            assert_eq!(n, 1);
            assert!(!run.bind_paid);
            assert_eq!(u64::from(run.full_turns), completed - 1);
            assert_eq!(run.charged_steps, (completed - 1) * ROUND);
        }
    }
}

#[test]
fn projection_move_polls_before_overwriting_the_destination() {
    // Two private turns, with the second projection at 255. The move is
    // instruction 256 and exactly nine instructions remain after it.
    for (mode, limit, end) in [
        ("plain", 0, 265),
        ("deadline", 265, 265),
        ("plain", 255, 255),
        ("plain", 256, 256),
        ("expired", 0, 255),
        ("uninstalled", 0, 255),
        ("flag", 0, 255),
        ("cancelled", 0, 255),
    ] {
        let mut vm = fixture(98, Loop::Borrowed);
        let s = &mut vm.state;
        let (edge, slot) = first_turn(s);
        configure_poll(s, mode);
        s.global_instruction_count = 265 - 2 * ROUND;
        s.config.max_instructions = limit;
        // Deliberately bypass the scheduler's earlier refusal. The move
        // must protect itself after the store and projection are final.
        batch::run(s, &edge, slot, 2, ROUND, false)
            .unwrap()
            .expect("two projected payloads");
        assert_eq!(s.global_instruction_count, end, "{mode}");
        assert_eq!(s.call_stack.depth(), 1);
        let record = super::super::memory_collections::direct_record(s, s.get_reg(Reg(0))).unwrap();
        assert_eq!(record.field(0).unwrap().try_as_i64(), Some(6));
        if end == 265 {
            assert_eq!(s.pc(), 0);
            assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(4));
            continue;
        }
        let caller = s.call_stack.current().unwrap().function;
        let start = s.module.get_function(caller).unwrap().bytecode_offset;
        let mut pc = (start + s.pc()) as usize;
        let next = decode_instruction(&s.module.bytecode, &mut pc).unwrap();
        assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(4));
        if end == 255 {
            assert_eq!(s.get_reg(Reg(1)), Value::unit());
            assert!(matches!(
                next,
                Instruction::Mov {
                    dst: Reg(1),
                    src: Reg(2)
                }
            ));
        } else {
            assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(4));
            assert!(matches!(next, Instruction::LoadI { dst: Reg(4), .. }));
        }
    }
}

#[test]
fn warmed_loans_cross_only_unobserved_or_live_clock_boundaries() {
    for (mode, turns) in [
        ("plain", 26),
        ("deadline", 26),
        ("expired", 5),
        ("uninstalled", 5),
        ("flag", 5),
    ] {
        let mut vm = fixture(98, Loop::Borrowed);
        let s = &mut vm.state;
        warm(s);
        // The sixth turn starts at 252. Its cursor store crosses the
        // first polling boundary. A refusal must leave the cursor intact.
        s.config.max_instructions = WARM + 26 * ROUND;
        configure_poll(s, mode);
        charge_bind(s);
        assert_eq!(s.global_instruction_count, WARM + turns * ROUND, "{mode}");
        assert_eq!((s.call_stack.depth(), s.pc()), (1, 0));
        let record = super::super::memory_collections::direct_record(s, s.get_reg(Reg(0))).unwrap();
        assert_eq!(
            record.field(0).unwrap().try_as_i64(),
            Some(8 + 2 * turns as i64),
            "{mode}"
        );
    }
}

#[test]
fn warm_refusals_enter_the_physical_method_without_recharging_bind() {
    for reason in ["fuel", "count", "poll", "exhausted", "readmit"] {
        let mut vm = fixture(if reason == "exhausted" { 8 } else { 98 }, Loop::Borrowed);
        let s = &mut vm.state;
        let resume = warm(s);
        let cursor = s.get_reg(Reg(0));
        s.config.max_instructions = 0;
        match reason {
            "fuel" => s.config.max_instructions = WARM + ROUND - 1,
            "count" => s.config.count_instructions = true,
            "poll" => s.global_instruction_count = 256 - ROUND,
            "exhausted" => {}
            "readmit" => s.transient.admit(&s.module, s.module.functions.len()),
            _ => unreachable!(),
        }
        let count = s.global_instruction_count;
        charge_bind(s);
        assert_eq!(s.global_instruction_count, count + 1, "{reason}");
        assert_eq!((s.call_stack.depth(), s.pc()), (2, 0), "{reason}");
        assert_eq!(s.call_stack.parent().unwrap().pc, resume);
        assert_eq!(s.call_stack.current().unwrap().function, FunctionId(0));
        let record = super::super::memory_collections::direct_record(s, cursor).unwrap();
        assert_eq!(record.field(0).unwrap().try_as_i64(), Some(8));
    }
}

#[cfg(feature = "heap_census")]
#[test]
fn probes_partition_hits_before_the_first_private_return() {
    for (end, fuel, expected) in [
        (98, ROUND - 1, "warm_window"),
        (8, ROUND, "first_branch"),
    ] {
        let mut vm = fixture(end, Loop::Borrowed);
        let s = &mut vm.state;
        warm(s);
        s.config.max_instructions = WARM + fuel;
        charge_bind(s);
        assert_eq!((s.global_instruction_count, s.pc()), (WARM + 1, 0));
        assert_eq!(s.call_stack.depth(), 2);
        let report = s.heap.census();
        assert!(report.complete);
        assert_eq!(report.iteration_batches, 1);
        assert_eq!(report.iteration_early_exits, Default::default());
        let events = |reason: &str| {
            report
                .iteration_probes
                .iter()
                .filter(|(key, _)| key.reason == reason)
                .map(|(_, n)| *n)
                .sum::<u64>()
        };
        assert_eq!(events("lookup_hit"), 1);
        assert_eq!(events("warm_window") + events("batch_warm"), 1);
        assert_eq!(events(expected), 1);
    }
}

#[test]
fn warm_late_refusal_materializes_without_a_second_store_or_bind_charge() {
    let mut vm = fixture(98, Loop::Borrowed);
    let s = &mut vm.state;
    let resume = warm(s);
    let cursor = s.get_reg(Reg(0));
    let vacancy = s.registers.get(s.registers.top() as u32, Reg(2));
    assert!(vacancy.is_regular_ptr());
    let address = vacancy.as_ptr::<u8>().addr();
    assert!(s.cbgr_mutable_ptrs.insert(address));
    let before = s.heap.stats().total_allocs;
    s.config.max_instructions = WARM + 2 * ROUND;
    charge_bind(s);
    assert!(s.cbgr_mutable_ptrs.remove(&address));
    assert_eq!(s.heap.stats().total_allocs, before);
    assert_eq!(s.call_stack.depth(), 2);
    assert_eq!(s.call_stack.parent().unwrap().pc, resume);
    assert_eq!(s.global_instruction_count, WARM + 9);
    let mut pc = s.pc() as usize;
    assert!(matches!(
        decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
        Instruction::MakeVariantTyped { .. }
    ));
    assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(8));
    let record = super::super::memory_collections::direct_record(s, cursor).unwrap();
    assert_eq!(record.field(0).unwrap().try_as_i64(), Some(10));
    #[cfg(feature = "heap_census")]
    {
        let census = s.heap.census();
        assert_eq!(census.elided_method_frames, 3);
        assert_eq!(census.materialized_method_frames, 1);
    }
}

#[test]
fn shadowed_context_is_retired_but_parent_handler_survives_private_returns() {
    use crate::interpreter::state::ExceptionHandler;
    let mut vm = fixture(98, Loop::Borrowed);
    let s = &mut vm.state;
    let (edge, slot) = first_turn(s);
    let parent = ExceptionHandler {
        stack_depth: 1,
        reg_base: 0,
        func_id: s.call_stack.current().unwrap().function,
        handler_pc: 0,
        grad_guard_watermark: 0,
        hessian_watermark: None,
    };
    s.exception_handlers.push(parent.clone());
    s.context_stack.provide(7, Value::from_i64(1), 1);
    s.context_stack.provide(7, Value::from_i64(2), 2);
    // Do not retire anything while an unexpected deeper handler exists.
    s.exception_handlers.push(ExceptionHandler {
        stack_depth: 2,
        func_id: edge.call.target,
        reg_base: s.registers.top(),
        ..parent
    });
    assert!(
        batch::run(s, &edge, slot, 3, ROUND, false)
            .unwrap()
            .is_none()
    );
    assert_eq!(s.context_stack.get(7).unwrap().try_as_i64(), Some(2));
    assert_eq!(s.global_instruction_count, ROUND);
    assert_eq!(s.exception_handlers.pop().unwrap().stack_depth, 2);
    batch::run(s, &edge, slot, 3, ROUND, false)
        .unwrap()
        .expect("valid parent");
    assert_eq!(s.context_stack.get(7).unwrap().try_as_i64(), Some(1));
    assert_eq!(s.exception_handlers.len(), 1);
    assert_eq!(s.exception_handlers.peek().unwrap().stack_depth, 1);
    assert_eq!(s.global_instruction_count, ROUND * 4);
}
