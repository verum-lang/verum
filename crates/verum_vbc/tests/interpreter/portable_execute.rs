//! Compare each observable prefix of a real lowered loop against the ordinary
//! wire handlers. The dispatcher, not execute::run, owns polling and charging.
use super::super::{
    blocks::Source,
    plan::tests::{nested, nested_drop},
};
use super::*;
use crate::{
    interpreter::dispatch_table::{
        DISPATCH_TABLE, DispatchResult, alloc_list_from_values, handlers::list_storage::DirectList,
    },
    module::VbcModule,
    types::TypeId,
};
use std::sync::Arc;

const OWNER: Reg = Reg(2);
const TEMP: Reg = Reg(6);

fn enter(module: &Arc<VbcModule>, plan: &Plan, generation: u32) -> InterpreterState {
    let mut s = InterpreterState::new(module.clone());
    // Use a nonzero base so a logical slot cannot substitute for an absolute one.
    s.registers
        .seed_observer_generation(plan.registers + TEMP.0, generation - 1);
    for _ in 0..2 {
        s.call_stack
            .push_frame(plan.function, plan.registers, 0, Reg(0))
            .unwrap();
        s.registers.push_frame(plan.registers);
        s.call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
    }
    s.registers.prepare_entry();
    let list = alloc_list_from_values(&mut s, [Value::from_f64(1.0); 2]).unwrap();
    s.set_reg(Reg(0), Value::from_i64(0));
    s.set_reg(Reg(1), Value::from_i64(2));
    s.set_reg(OWNER, list);
    s.set_reg(Reg(5), Value::from_f64(1.0));
    s.set_pc(plan.entry_pc);
    s.global_instruction_count = 1;
    s
}

fn elements(s: &InterpreterState) -> [u64; 2] {
    let list = DirectList::borrow(s, s.get_reg(OWNER)).unwrap();
    [0, 1].map(|i| list.get(i).unwrap().to_bits())
}

fn wire(s: &mut InterpreterState, exit: u32, limit: usize) -> usize {
    let mut steps = 0;
    while steps < limit && s.pc() != exit {
        let pc = s.pc();
        let opcode = s.module.bytecode[pc as usize];
        s.set_pc(pc + 1);
        assert!(matches!(
            DISPATCH_TABLE[opcode as usize](s).unwrap(),
            DispatchResult::Continue
        ));
        steps += 1;
    }
    steps
}

#[test]
fn nested_stores_and_drops_match_the_wire_at_every_prefix() {
    let (module, verified) = nested(0);
    let exit = verified.exit_pcs[0];
    let plan = Plan::lower(&module, verified).unwrap();
    let module = Arc::new(module);
    for limit in 0..=51 {
        let mut actual = enter(&module, &plan, 9);
        let mut expected = enter(&module, &plan, 9);
        let owner = actual.get_reg(OWNER).to_bits();
        let n = wire(&mut expected, exit, limit);
        assert_eq!(n, limit.min(50));
        let result = run(&mut actual, &plan, limit);
        #[cfg(feature = "heap_census")]
        if limit >= 50 {
            let m = &result.as_ref().unwrap().mix;
            assert!(m.blocks >= 4);
            assert!(m.actions < m.block_steps);
            assert!(m.block_steps <= n as u32);
            assert!(m.outputs <= m.block_steps);
        }
        assert_eq!(
            result.map(|p| (p.steps, p.next_pc)),
            (n > 0).then_some((n, expected.pc()))
        );
        assert_eq!(
            (actual.pc(), actual.global_instruction_count),
            (plan.entry_pc, 1)
        );
        assert_eq!(actual.get_reg(OWNER).to_bits(), owner);
        assert_eq!(elements(&actual), elements(&expected), "prefix {limit}");
        for i in 0..actual.registers.top() as u32 {
            assert_eq!(
                actual.registers.get_generation_epoch(i),
                expected.registers.get_generation_epoch(i)
            );
            if i != actual.reg_base() + u32::from(OWNER.0) {
                assert_eq!(
                    actual.registers.get_absolute(i).to_bits(),
                    expected.registers.get_absolute(i).to_bits(),
                    "slot {i}, prefix {limit}"
                );
            }
        }
    }
}

#[test]
fn block_directory_skips_control_stores_and_refused_scalar_tails() {
    let (module, verified) = nested(0);
    let plan = Plan::lower(&module, verified).unwrap();
    let module = Arc::new(module);
    // Start at the inner comparison. It falls through to the four steps
    // GetE, CloneTyped, LoadK, MulF and then to the uncommitted SetE.
    for (limit, bad_cache, steps, probes, store) in [
        (1, false, 1, 0, false),
        (2, false, 2, 0, false),
        (4, false, 4, 1, false),
        (9, false, 5, 1, true),
        (9, true, 3, 1, false),
    ] {
        let mut state = enter(&module, &plan, 7);
        if bad_cache {
            state.literal_cache.resize(1, None);
            state.literal_cache[0] = Some(Value::from_f64(0.0));
        }
        let mut w = Window::new(state.reg_base());
        w.index = 3;
        w.words[1] = Value::from_i64(2);
        w.words[4] = Value::from_i64(0);
        for (i, literal) in plan.literals.iter().enumerate() {
            w.words[blocks::LITERALS + i] = literal.value;
        }
        let arrays = arrays::Arrays::borrow(&mut state, &plan.views).unwrap();
        let pending = w.segment(&arrays, &plan, limit);
        assert_eq!(pending.is_some(), store);
        assert_eq!(
            (w.steps, w.index, w.block_lookups),
            (steps, 3 + steps, probes)
        );
        if bad_cache {
            assert_eq!(w.read(Slot(6)).to_bits(), 1.0_f64.to_bits());
            assert!(w.read(Slot(7)).is_unit());
        } else if store {
            assert_eq!(w.read(Slot(8)).to_bits(), (-0.0_f64).to_bits());
        }
        assert_eq!(elements(&state), [1.0_f64.to_bits(); 2]);
    }
    // The outer branch jumps directly to Exit. Neither may probe the
    // directory even with enough remaining fuel for a full piece.
    let mut state = enter(&module, &plan, 7);
    let mut w = Window::new(state.reg_base());
    w.index = 1;
    w.words[3] = Value::from_bool(false);
    let arrays = arrays::Arrays::borrow(&mut state, &plan.views).unwrap();
    assert!(w.segment(&arrays, &plan, 64).is_none());
    assert_eq!((w.steps, w.index, w.block_lookups), (1, 14, 0));
    // A backward jump followed by a taken inner guard is also probe-free.
    let mut w = Window::new(w.base);
    w.index = 11;
    w.words[1] = Value::from_i64(2);
    w.words[4] = Value::from_i64(2);
    assert!(w.segment(&arrays, &plan, 2).is_none());
    assert_eq!((w.steps, w.index, w.block_lookups), (2, 12, 0));
}

#[test]
fn decline_only_the_first_unsafe_operation_and_preserve_prior_stores() {
    let (module, verified) = nested(0);
    let plan = Plan::lower(&module, verified).unwrap();
    let module = Arc::new(module);
    let mut s = enter(&module, &plan, 4);
    s.set_reg(Reg(0), Value::from_bool(false));
    assert!(run(&mut s, &plan, 80).is_none());
    assert!(s.get_reg(Reg(3)).is_unit());
    assert_eq!(elements(&s), [1.0f64.to_bits(); 2]);

    let mut s = enter(&module, &plan, 4);
    s.config.typed_copy_limits.max_work = 0;
    let p = run(&mut s, &plan, 80).unwrap();
    assert_eq!((p.steps, p.next_pc), (5, plan.resume[5]));
    assert!(s.get_reg(TEMP).is_unit());

    let mut s = enter(&module, &plan, 4);
    s.literal_cache.resize(1, None);
    s.literal_cache[0] = Some(Value::from_f64(0.0));
    let p = run(&mut s, &plan, 80).unwrap();
    assert_eq!((p.steps, p.next_pc), (6, plan.resume[6]));
    assert_eq!(s.get_reg(TEMP).to_bits(), 1.0f64.to_bits());
    assert!(s.get_reg(Reg(7)).is_unit());

    let mut s = enter(&module, &plan, GEN_MAX - 1);
    let slot = s.reg_base() + u32::from(TEMP.0);
    let epoch = s.registers.get_epoch(slot);
    let p = run(&mut s, &plan, 80).unwrap();
    // The second store completes. The second drop would roll the epoch.
    assert_eq!((p.steps, p.next_pc), (18, plan.resume[9]));
    assert_eq!(s.registers.get_generation_epoch(slot), (GEN_MAX, epoch));
    assert_eq!(s.get_reg(TEMP).to_bits(), 1.0f64.to_bits());
    assert_eq!(elements(&s), [(-0.0f64).to_bits(); 2]);

    let mut s = enter(&module, &plan, 4);
    let short = alloc_list_from_values(&mut s, [Value::from_f64(1.0)]).unwrap();
    s.set_reg(OWNER, short);
    let p = run(&mut s, &plan, 80).unwrap();
    assert_eq!((p.steps, p.next_pc), (13, plan.resume[4]));
    assert_eq!(
        DirectList::borrow(&s, short)
            .unwrap()
            .get(0)
            .unwrap()
            .to_bits(),
        (-0.0f64).to_bits()
    );
    assert!(s.get_reg(TEMP).is_unit());

    let mut s = enter(&module, &plan, 4);
    let list = alloc_list_from_values(&mut s, [1.0, f64::INFINITY].map(Value::from_f64)).unwrap();
    s.set_reg(OWNER, list);
    let p = run(&mut s, &plan, 80).unwrap();
    // Multiplying infinity by negative zero requires ordinary NaN handling.
    assert_eq!((p.steps, p.next_pc), (16, plan.resume[7]));
    assert_eq!(elements(&s), [(-0.0f64).to_bits(), f64::INFINITY.to_bits()]);
    assert_eq!(s.get_reg(TEMP).to_bits(), f64::INFINITY.to_bits());
}

#[test]
fn skipped_writes_preserve_the_original_wide_handle() {
    let (module, verified) = nested(0);
    let exit = verified.exit_pcs[0];
    let plan = Plan::lower(&module, verified).unwrap();
    let mut s = enter(&Arc::new(module), &plan, 7);
    let old = Value::from_i64(MAX_SMALL_INT + 1);
    s.set_reg(TEMP, old);
    s.set_reg(Reg(0), Value::from_i64(2));
    let p = run(&mut s, &plan, 80).unwrap();
    assert_eq!((p.steps, p.next_pc), (2, exit));
    assert_eq!(s.get_reg(TEMP).to_bits(), old.to_bits());
    assert_eq!(
        s.registers.get_generation(s.reg_base() + u32::from(TEMP.0)),
        7
    );
}

#[test]
fn drop_only_slot_is_checked_when_reached_after_a_store() {
    let extra = Reg(9);
    let (module, verified) = nested_drop(0, extra, false);
    let exit = verified.exit_pcs[0];
    let plan = Plan::lower(&module, verified).unwrap();
    assert!(plan.live.iter().all(|&(r, _)| r != extra.0));
    let module = Arc::new(module);

    // An incompatible word must survive both a skipped drop and a side exit
    // at the drop itself. Only the latter path has published the first SetE.
    for skip in [true, false] {
        let mut s = enter(&module, &plan, 4);
        let slot = s.reg_base() + u32::from(extra.0);
        let before = s.registers.get_generation_epoch(slot);
        let old = Value::from_bool(true);
        s.set_reg(extra, old);
        if skip {
            s.set_reg(Reg(0), Value::from_i64(2));
        }
        let p = run(&mut s, &plan, 10).unwrap();
        if skip {
            assert_eq!((p.steps, p.next_pc), (2, exit));
            assert_eq!(elements(&s), [1.0f64.to_bits(); 2]);
        } else {
            assert_eq!((p.steps, p.next_pc), (9, plan.resume[9]));
            assert_eq!(elements(&s), [(-0.0f64).to_bits(), 1.0f64.to_bits()]);
        }
        assert_eq!(s.get_reg(extra).to_bits(), old.to_bits());
        assert_eq!(s.registers.get_generation_epoch(slot), before);
    }

    let mut s = enter(&module, &plan, 4);
    s.set_reg(extra, Value::from_f64(2.0));
    let slot = s.reg_base() + u32::from(extra.0);
    let before = s.registers.get_generation_epoch(slot);
    let p = run(&mut s, &plan, 10).unwrap();
    assert_eq!((p.steps, p.next_pc), (10, plan.resume[10]));
    assert!(s.get_reg(extra).is_unit());
    assert_eq!(
        s.registers.get_generation_epoch(slot),
        (before.0 + 1, before.1)
    );
    assert_eq!(elements(&s), [(-0.0f64).to_bits(), 1.0f64.to_bits()]);
}

#[test]
fn sparse_publication_preserves_both_ends_of_each_bank_and_drains_retirements() {
    let mut s = InterpreterState::new(Arc::new(VbcModule::new("sparse".into())));
    s.registers.push_frame(5);
    let base = s.registers.push_frame(MAX_JIT_REGISTERS);
    s.registers.prepare_entry();
    let mut window = Window::new(base);
    let untouched = Value::from_bool(true);
    for slot in 0..MAX_JIT_REGISTERS {
        s.registers.set(base, Reg(slot), untouched);
    }
    let (initial, epoch) = s.registers.get_generation_epoch(base);
    for bank in (0..MASKS).rev() {
        let first = Slot((bank * 64) as u8);
        let last = Slot(first.0 + 63);
        window.write(first, Value::from_i64(1));
        window.retire(&s, first).unwrap();
        window.write(first, Value::from_i64(i64::from(first.0)));
        for _ in 0..2 {
            window.write(last, Value::from_i64(2));
            window.retire(&s, last).unwrap();
        }
    }
    window.publish(&mut s.registers);
    for slot in 0..MAX_JIT_REGISTERS {
        let (expected, drops) = match slot % 64 {
            0 => (Value::from_i64(i64::from(slot)), 1),
            63 => (Value::unit(), 2),
            _ => (untouched, 0),
        };
        assert_eq!(
            s.registers.get(base, Reg(slot)).to_bits(),
            expected.to_bits()
        );
        assert_eq!(
            s.registers.get_generation_epoch(base + u32::from(slot)),
            (initial + drops, epoch)
        );
    }
    // A new segment changes just one of the previously retired slots.
    // A stale mask or a stale retirement count would be visible here.
    s.registers.set(base, Reg(0), untouched);
    window.write(Slot(255), Value::from_i64(7));
    window.publish(&mut s.registers);
    assert_eq!(s.registers.get(base, Reg(0)).to_bits(), untouched.to_bits());
    assert_eq!(s.registers.get(base, Reg(255)).try_as_i64(), Some(7));
    assert_eq!(
        s.registers.get_generation_epoch(base + 255),
        (initial + 2, epoch)
    );
}

#[test]
fn drop_uses_the_unpublished_clone_before_the_first_store() {
    let (module, verified) = nested_drop(0, TEMP, true);
    let plan = Plan::lower(&module, verified).unwrap();
    let mut s = enter(&Arc::new(module), &plan, 4);
    // CloneTyped overwrites this Bool only in the private register window.
    s.set_reg(TEMP, Value::from_bool(true));
    let slot = s.reg_base() + u32::from(TEMP.0);
    let before = s.registers.get_generation_epoch(slot);
    let p = run(&mut s, &plan, 9).unwrap();
    assert_eq!((p.steps, p.next_pc), (9, plan.resume[9]));
    assert!(s.get_reg(TEMP).is_unit());
    assert_eq!(
        s.registers.get_generation_epoch(slot),
        (before.0 + 1, before.1)
    );
    assert_eq!(elements(&s), [1.0f64.to_bits(); 2]);
}

#[test]
fn multiple_retirements_in_one_segment_stop_before_boxing_or_rollover() {
    use crate::{
        bytecode::encode_instructions_with_fixup,
        instruction::{BinaryIntOp, CompareOp, Instruction as I},
        jit::verify::verify_osr_loop_regions,
        module::FunctionDescriptor,
        typed_facts::TypedExecutionFacts,
        types::TypeRef,
    };
    let mut m = VbcModule::new("doubling".into());
    let mut f = FunctionDescriptor::new(m.intern_string("double_until_exit"));
    f.register_count = 10;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let body = [
        I::LoadI {
            dst: Reg(0),
            value: -1,
        },
        I::LoadI {
            dst: Reg(1),
            value: 2,
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: Reg(0),
            b: Reg(1),
            offset: 5,
        },
        I::CloneTyped {
            dst: TEMP,
            src: Reg(0),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::DropTyped {
            src: TEMP,
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::BinaryI {
            op: BinaryIntOp::Mul,
            dst: Reg(0),
            a: Reg(0),
            b: Reg(1),
        },
        I::Jmp { offset: -4 },
        I::Ret { value: Reg(0) },
    ];
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let mut loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
    assert_eq!(loops.len(), 1);
    let exit = loops[0].exit_pcs[0];
    let plan = Plan::lower(&m, loops.pop().unwrap()).unwrap();
    assert!(plan.views.is_empty());
    let m = Arc::new(m);
    for (generation, expected_steps, drops) in [(7, 8, 2), (GEN_MAX - 1, 7, 1)] {
        let mut actual = enter(&m, &plan, generation);
        let mut expected = enter(&m, &plan, generation);
        for s in [&mut actual, &mut expected] {
            s.set_reg(Reg(0), Value::from_i64(MIN_SMALL_INT / 2));
        }
        let slot = actual.reg_base() + u32::from(TEMP.0);
        assert_eq!(wire(&mut expected, exit, expected_steps), expected_steps);
        let p = run(&mut actual, &plan, 100).unwrap();
        assert_eq!((p.steps, p.next_pc), (expected_steps, expected.pc()));
        assert_eq!(
            actual.get_reg(Reg(0)).to_bits(),
            Value::from_i64(MIN_SMALL_INT).to_bits()
        );
        assert_eq!(
            actual.get_reg(TEMP).to_bits(),
            expected.get_reg(TEMP).to_bits()
        );
        assert_eq!(actual.registers.get_generation(slot), generation + drops);
    }
}

fn around_drop<const B: usize, const A: usize>(
    before: [crate::instruction::Instruction; B],
    after: [crate::instruction::Instruction; A],
) -> (Arc<VbcModule>, Plan, u32) {
    use crate::{
        bytecode::{decode_relocatable, encode_instructions_with_fixup},
        instruction::Instruction as I,
        jit::verify::verify_osr_loop_regions,
        typed_facts::TypedExecutionFacts,
    };
    let (mut module, original) = nested(0);
    let id = original.region.func_id;
    let mut body = decode_relocatable(&module.bytecode).unwrap();
    let drop = body
        .iter()
        .position(|i| matches!(i, I::DropTyped { .. }))
        .unwrap();
    let delta = (B + A) as i32;
    for op in &mut body {
        match op {
            I::JmpNot { offset, .. } | I::JmpCmp { offset, .. } => *offset += delta,
            I::Jmp { offset } => *offset -= delta,
            _ => {}
        }
    }
    let _ = body.splice(drop + 1..drop + 1, after);
    let _ = body.splice(drop..drop, before);
    module.bytecode.clear();
    let len = encode_instructions_with_fixup(&body, &mut module.bytecode);
    module.get_function_mut(id).unwrap().bytecode_length = len as u32;
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let mut loops = verify_osr_loop_regions(&module, id, &module.typed_facts);
    assert_eq!(loops.len(), 1);
    let exit = loops[0].exit_pcs[0];
    let plan = Plan::lower(&module, loops.pop().unwrap()).unwrap();
    (Arc::new(module), plan, exit)
}

#[test]
fn a_swap_and_repeated_entry_reads_commit_only_after_the_final_drop_guard() {
    use crate::instruction::Instruction as I;
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    // Swap r5 and r7, duplicate the old r5 in r8 and overwrite the
    // temporary with the old r6 just before r6 is retired.
    let extra = [mov(9, 5), mov(5, 7), mov(7, 9), mov(8, 9), mov(9, 6)];
    let (module, plan, exit) = around_drop(extra, []);
    let block = plan.blocks.at(9).unwrap();
    assert_eq!((block.len, block.direct, block.outputs.len()), (7, 4, 6));
    assert!(!block.retirements.is_empty());
    // Both cases enter with fuel for the entire block. If the drop cannot
    // retire, a premature direct write would corrupt the replayed swap.
    for (generation, n) in [(7, 16), (GEN_MAX, 14)] {
        let mut actual = enter(&module, &plan, generation);
        let mut expected = enter(&module, &plan, generation);
        assert_eq!(wire(&mut expected, exit, n), n);
        let p = run(&mut actual, &plan, 16).unwrap();
        assert_eq!((p.steps, p.next_pc), (n, expected.pc()));
        assert_eq!(elements(&actual), elements(&expected));
        for reg in 0..plan.registers {
            let slot = actual.reg_base() + u32::from(reg);
            assert_eq!(
                actual.registers.get_generation_epoch(slot),
                expected.registers.get_generation_epoch(slot)
            );
            if Reg(reg) != OWNER {
                assert_eq!(
                    actual.get_reg(Reg(reg)).to_bits(),
                    expected.get_reg(Reg(reg)).to_bits(),
                    "generation {generation}, r{reg}"
                );
            }
        }
    }
}

#[test]
fn cyclic_outputs_keep_retirements_on_destinations_at_every_prefix() {
    use crate::{instruction::Instruction as I, types::TypeRef};
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    let retire = |src| I::DropTyped {
        src: Reg(src),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    // The first DropTyped is in the original body. The second reads Unit
    // and needs no tag guard, but it still owes a generation increment.
    // Both retired slots are overwritten by the swap. r8 and r9 retain the
    // old r6, so they must be published before the cycle reuses scratch.
    let (module, plan, exit) = around_drop(
        [mov(9, 6)],
        [retire(6), mov(6, 7), retire(7), mov(7, 9), mov(8, 7)],
    );
    let block = plan.blocks.at(9).unwrap();
    assert_eq!((block.len, block.direct, block.outputs.len()), (8, 3, 5));
    assert_eq!(block.retirements.len(), 2);
    for (dst, drops) in [(6, 2), (7, 1)] {
        let member = block.outputs[block.direct..]
            .iter()
            .find(|output| output.dst == Slot(dst))
            .unwrap();
        assert!(block.retirements.contains(&(member.dst, drops)));
    }
    for (generation, safe) in [(GEN_MAX - 2, 17), (GEN_MAX - 1, 11), (GEN_MAX, 10)] {
        for limit in 9..=17 {
            let mut actual = enter(&module, &plan, generation);
            let mut expected = enter(&module, &plan, generation);
            let n = limit.min(safe);
            assert_eq!(wire(&mut expected, exit, n), n);
            let p = run(&mut actual, &plan, limit).unwrap();
            assert_eq!((p.steps, p.next_pc), (n, expected.pc()));
            assert_eq!(elements(&actual), elements(&expected));
            for reg in 4..plan.registers {
                let slot = actual.reg_base() + u32::from(reg);
                assert_eq!(
                    actual.registers.get_generation_epoch(slot),
                    expected.registers.get_generation_epoch(slot),
                    "gen {generation}, limit {limit}, r{reg}"
                );
                assert_eq!(
                    actual.get_reg(Reg(reg)).to_bits(),
                    expected.get_reg(Reg(reg)).to_bits(),
                    "gen {generation}, limit {limit}, r{reg}"
                );
            }
            if n == 17 {
                assert_eq!(actual.get_reg(TEMP).to_bits(), (-0.0_f64).to_bits());
                for reg in [7, 8, 9] {
                    assert_eq!(actual.get_reg(Reg(reg)).to_bits(), 1.0_f64.to_bits());
                }
                #[cfg(feature = "heap_census")]
                assert!(p.mix.block_steps >= block.len as u32);
            }
        }
    }
}

#[test]
fn a_successful_drop_of_unit_never_licenses_a_float_clone() {
    let (module, verified) = nested(0);
    let mut plan = Plan::lower(&module, verified).unwrap();
    let Op::DropTyped { src, ty } = plan.steps[9] else {
        panic!("missing retirement")
    };
    let alias = Slot(9);
    let dst = Slot(7);
    plan.steps = Box::new([
        Op::Mov { dst: alias, src },
        Op::DropTyped { src, ty },
        Op::Mov {
            dst: src,
            src: alias,
        },
        Op::CloneTyped { dst, src, ty },
        Op::Exit,
    ]);
    plan.blocks = blocks::Blocks::lower(&plan.steps, &plan.literals, &[]).unwrap();
    let block = plan.blocks.at(0).unwrap();
    let module = Arc::new(module);
    for (entry, expected) in [
        (Value::from_f64(-0.0), 4),
        (Value::unit(), 3),
        (Value::from_bool(true), 1),
    ] {
        let mut state = enter(&module, &plan, 7);
        let mut window = Window::new(state.reg_base());
        window.write(src, entry);
        window.write(dst, Value::from_f64(12.0));
        let arrays = arrays::Arrays::borrow(&mut state, &[]).unwrap();
        if expected < block.len {
            let (s, mut views) = arrays.segment();
            let before = window.words.map(|v| v.to_bits());
            let dirty = window.dirty;
            assert_eq!(window.try_block(s, &mut views, &plan, 0, block), None);
            assert_eq!(window.words.map(|v| v.to_bits())[..WIDTH], before[..WIDTH]);
            assert_eq!(window.dirty, dirty);
            assert_eq!(window.drops, [0; WIDTH]);
        }
        assert!(window.segment(&arrays, &plan, block.len).is_none());
        assert_eq!((window.index, window.steps), (expected, expected));
        assert_eq!(window.read(src).to_bits(), entry.to_bits());
        assert_eq!(window.read(alias).to_bits(), entry.to_bits());
        assert_eq!(window.drops[usize::from(src.0)], u16::from(expected > 1));
        let word = if expected == 4 {
            entry
        } else {
            Value::from_f64(12.0)
        };
        assert_eq!(window.read(dst).to_bits(), word.to_bits());
    }
}

#[test]
fn refused_second_store_publishes_both_drops_and_resumes_at_the_store() {
    use crate::{
        bytecode::{decode_relocatable, encode_instructions_with_fixup},
        instruction::Instruction as I,
        interpreter::OBJECT_HEADER_SIZE,
        jit::verify::verify_osr_loop_regions,
        typed_facts::TypedExecutionFacts,
    };
    let (mut module, original) = nested_drop(0, TEMP, true);
    let id = original.region.func_id;
    let mut body = decode_relocatable(&module.bytecode).unwrap();
    // Read by outer index, write by inner index. The second GetE must
    // observe the first store and must never touch the refused destination.
    for op in &mut body {
        if let I::GetE { idx, .. } = op {
            *idx = Reg(0);
        }
    }
    module.bytecode.clear();
    let len = encode_instructions_with_fixup(&body, &mut module.bytecode);
    module.get_function_mut(id).unwrap().bytecode_length = len as u32;
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let mut loops = verify_osr_loop_regions(&module, id, &module.typed_facts);
    assert_eq!(loops.len(), 1);
    let store_pc = loops[0].region.instructions[9].pc;
    let after_store = loops[0].region.instructions[9].next_pc;
    assert_eq!(module.bytecode[store_pc as usize], Opcode::SetE as u8);
    let exit = loops[0].exit_pcs[0];
    let plan = Plan::lower(&module, loops.pop().unwrap()).unwrap();
    let module = Arc::new(module);

    for loan in [false, true] {
        let second = if loan {
            Value::from_f64(7.0)
        } else {
            Value::from_bool(true)
        };
        let prepare = |s: &mut InterpreterState| {
            let list = alloc_list_from_values(s, [Value::from_f64(1.0), second]).unwrap();
            s.set_reg(OWNER, list);
            let (_, backing) = DirectList::borrow_frame_output(s, list).unwrap();
            let address = backing + OBJECT_HEADER_SIZE + size_of::<Value>();
            if loan {
                assert!(s.cbgr_mutable_ptrs.insert(address));
            }
            (list.to_bits(), address)
        };
        let mut actual = enter(&module, &plan, 7);
        let mut expected = enter(&module, &plan, 7);
        let (owner, address) = prepare(&mut actual);
        let (reference, other_address) = prepare(&mut expected);
        // The first twelve instructions include the inner backedge. The
        // following six include the next DropTyped, immediately before SetE.
        assert_eq!(wire(&mut expected, exit, 18), 18);
        assert_eq!(expected.pc(), store_pc);
        let p = run(&mut actual, &plan, 80).unwrap();
        assert_eq!((p.steps, p.next_pc), (18, expected.pc()));
        assert_eq!(
            (actual.pc(), actual.global_instruction_count),
            (plan.entry_pc, 1)
        );
        assert_eq!(actual.get_reg(OWNER).to_bits(), owner);
        assert_eq!(expected.get_reg(OWNER).to_bits(), reference);
        assert_eq!(actual.get_reg(Reg(5)).to_bits(), (-0.0f64).to_bits());
        assert_eq!(actual.get_reg(Reg(8)).to_bits(), 0.0f64.to_bits());
        let base = actual.reg_base();
        assert!(actual.get_reg(TEMP).is_unit());
        assert_eq!(actual.registers.get_generation(base + u32::from(TEMP.0)), 9);
        for slot in 0..actual.registers.top() as u32 {
            assert_eq!(
                actual.registers.get_generation_epoch(slot),
                expected.registers.get_generation_epoch(slot)
            );
            if slot != base + u32::from(OWNER.0) {
                assert_eq!(
                    actual.registers.get_absolute(slot).to_bits(),
                    expected.registers.get_absolute(slot).to_bits(),
                    "slot {slot}, loan {loan}"
                );
            }
        }
        if loan {
            assert!(actual.cbgr_mutable_ptrs.remove(&address));
            assert!(expected.cbgr_mutable_ptrs.remove(&other_address));
        }
        assert_eq!(elements(&actual), [(-0.0f64).to_bits(), second.to_bits()]);
        assert_eq!(elements(&actual), elements(&expected));
        // Resume just the refused operation with the now published operands.
        actual.set_pc(p.next_pc);
        assert_eq!(wire(&mut actual, exit, 1), 1);
        assert_eq!(actual.pc(), after_store);
        assert_eq!(elements(&actual), [(-0.0f64).to_bits(), 0.0f64.to_bits()]);
        assert_eq!(actual.registers.get_generation(base + u32::from(TEMP.0)), 9);
    }
}

#[test]
fn parallel_outputs_and_reused_arithmetic_see_the_entry_versions() {
    let (module, verified) = nested(0);
    let mut plan = Plan::lower(&module, verified).unwrap();
    let mov = |dst, src| Op::Mov {
        dst: Slot(dst),
        src: Slot(src),
    };
    let sub = |dst| Op::BinaryI {
        op: Opcode::SubI,
        dst: Slot(dst),
        a: Slot(0),
        b: Slot(1),
    };
    plan.steps = Box::new([
        mov(4, 0),
        mov(0, 1),
        mov(1, 4),
        sub(5),
        sub(6),
        mov(4, 5),
        Op::Exit,
    ]);
    let blocks = blocks::Blocks::lower(&plan.steps, &plan.literals, &plan.views).unwrap();
    let block = blocks.at(0).unwrap();
    assert_eq!(block.actions.len(), 1);
    let mut state = enter(&Arc::new(module), &plan, 7);
    let mut w = Window::new(state.reg_base());
    let arrays = arrays::Arrays::borrow(&mut state, &plan.views).unwrap();
    let (s, mut views) = arrays.segment();
    w.write(Slot(0), Value::from_i64(13));
    w.write(Slot(1), Value::from_i64(31));
    for (left, right) in [(31, 13), (13, 31)] {
        assert_eq!(w.try_block(s, &mut views, &plan, 0, block), Some(6));
        assert_eq!(w.read(Slot(0)).try_as_i64(), Some(left));
        assert_eq!(w.read(Slot(1)).try_as_i64(), Some(right));
        for dst in [4, 5, 6] {
            assert_eq!(w.read(Slot(dst)).try_as_i64(), Some(left - right));
        }
    }
    // The arithmetic is evaluated before publishing either side of the swap.
    w.write(Slot(0), Value::from_i64(-1));
    w.write(Slot(1), Value::from_i64(MAX_SMALL_INT));
    let before = std::array::from_fn::<_, WIDTH, _>(|i| w.words[i].to_bits());
    assert_eq!(w.try_block(s, &mut views, &plan, 0, block), None);
    assert_eq!(std::array::from_fn(|i| w.words[i].to_bits()), before);
    #[cfg(feature = "heap_census")]
    assert_eq!((w.mix.blocks, w.mix.block_steps, w.mix.actions), (2, 12, 2));
}

#[test]
fn refusal_at_second_retirement_keeps_the_entire_private_window_unmodified() {
    let (module, verified) = nested(0);
    let mut plan = Plan::lower(&module, verified).unwrap();
    let drop = plan
        .steps
        .iter()
        .copied()
        .find(|op| matches!(op, Op::DropTyped { src: Slot(6), .. }))
        .unwrap();
    let copy = Op::Mov {
        dst: Slot(6),
        src: Slot(5),
    };
    plan.steps = Box::new([copy, drop, copy, drop, copy, Op::Exit]);
    plan.blocks = blocks::Blocks::lower(&plan.steps, &plan.literals, &plan.views).unwrap();
    let block = plan.blocks.at(0).unwrap();
    let module = Arc::new(module);
    for (generation, permitted) in [(GEN_MAX - 2, true), (GEN_MAX - 1, false)] {
        let mut state = enter(&module, &plan, generation);
        let mut w = Window::new(state.reg_base());
        w.words[5] = Value::from_f64(-0.0);
        let mut arrays = arrays::Arrays::borrow(&mut state, &plan.views).unwrap();
        let (s, mut views) = arrays.segment();
        let result = w.try_block(s, &mut views, &plan, 0, block);
        assert_eq!(result, permitted.then_some(5));
        if permitted {
            assert_eq!(w.drops[6], 2);
            assert_eq!(w.read(Slot(6)).bits(), (-0.0f64).to_bits());
        } else {
            assert_eq!(w.drops, [0; WIDTH]);
            assert_eq!(w.dirty, [0; MASKS]);
            assert!(w.read(Slot(6)).is_unit());
            // The ordinary operation loop recovers the prefix right up to
            // the second retirement. No part of the first commit is lost.
            assert!(w.segment(&arrays, &plan, 5).is_none());
            assert_eq!((w.index, w.steps, w.drops[6]), (3, 3, 1));
        }
        w.publish(arrays.registers_mut());
        let slot = w.base + u32::from(TEMP.0);
        assert_eq!(state.registers.get_generation(slot), GEN_MAX);
        assert_eq!(state.get_reg(TEMP).bits(), (-0.0f64).to_bits());
    }
}

#[test]
fn guard_actions_preserve_scratch_and_replay_the_first_refused_step() {
    let (module, verified) = nested(0);
    let mut plan = Plan::lower(&module, verified).unwrap();
    let Op::DropTyped { src, ty } = plan.steps[9] else {
        panic!("expected retirement")
    };
    // The clean retirement checks the physical frame. The forwarded one
    // must use the source of the move even if r9 holds a conflicting word.
    plan.steps = Box::new([
        plan.steps[6],
        Op::DropTyped { src, ty },
        Op::Mov {
            dst: Slot(9),
            src: Slot(5),
        },
        Op::DropTyped { src: Slot(9), ty },
        Op::CloneTyped {
            dst: Slot(8),
            src: Slot(5),
            ty,
        },
        Op::Exit,
    ]);
    plan.blocks = blocks::Blocks::lower(&plan.steps, &plan.literals, &plan.views).unwrap();
    let block = plan.blocks.at(0).unwrap();
    assert_eq!(block.actions.len(), 4);
    let good = Value::from_f64(-0.0);
    let bad = Value::from_bool(true);
    let module = Arc::new(module);
    for (cache, entry, forwarded, prefix) in [
        (bad, good, good, 0),
        (good, bad, good, 1),
        (good, good, bad, 3),
        (good, good, Value::unit(), 4),
        (good, good, good, 5),
    ] {
        let mut state = enter(&module, &plan, 7);
        state.set_reg(TEMP, entry);
        state.set_reg(Reg(9), bad);
        state.literal_cache.resize(1, None);
        state.literal_cache[0] = Some(cache);
        let mut w = Window::new(state.reg_base());
        w.words[5] = forwarded;
        w.words[blocks::LITERALS + 1] = good;
        w.words[blocks::RESULTS..blocks::LITERALS].fill(Value::from_i64(91));
        let arrays = arrays::Arrays::borrow(&mut state, &plan.views).unwrap();
        assert!(w.segment(&arrays, &plan, block.len).is_none());
        assert_eq!((w.index, w.steps), (prefix, prefix));
        assert!(
            w.words[blocks::RESULTS..blocks::LITERALS]
                .iter()
                .all(|v| v.try_as_i64() == Some(91))
        );
        assert_eq!(w.drops[6], u16::from(prefix >= 2));
        assert_eq!(w.drops[9], u16::from(prefix >= 4));
        if prefix > 0 {
            assert_eq!(w.read(Slot(7)).to_bits(), good.to_bits());
        }
        if prefix == 3 {
            assert_eq!(w.read(Slot(9)).to_bits(), bad.to_bits());
        }
        if prefix == 5 {
            assert_eq!(w.read(Slot(8)).to_bits(), good.to_bits());
        }
        #[cfg(feature = "heap_census")]
        assert_eq!(w.mix.blocks, u32::from(prefix == 5));
    }
}

#[test]
fn deferred_words_restore_every_prefix_and_retirement_guard() {
    let (module, verified) = nested_drop(0, TEMP, true);
    let exit = verified.exit_pcs[0];
    let plan = Plan::lower(&module, verified).unwrap();
    let block = plan.blocks.at(4).unwrap();
    assert_eq!(block.deferred, 2);
    // The temporary ends this block as Unit. The literal must retain
    // negative zero. The dynamic read and the store operand stay explicit.
    assert_eq!(
        &*plan.blocks.recovery,
        &[(Slot(6), Source::UNIT), (Slot(7), Source::literal(1)),]
    );

    let module = Arc::new(module);
    // At the second attempted retirement the old Unit must not overwrite
    // the new clone from the scalar prefix. This also crosses a SetE.
    for (generation, cap) in [(9, 50), (GEN_MAX - 1, 17)] {
        for limit in 0..=51 {
            let mut actual = enter(&module, &plan, generation);
            let mut expected = enter(&module, &plan, generation);
            for state in [&mut actual, &mut expected] {
                state.set_reg(TEMP, Value::from_f64(12.0));
                state.set_reg(Reg(7), Value::from_f64(0.0));
            }
            let n = limit.min(cap);
            assert_eq!(wire(&mut expected, exit, n), n);
            let p = run(&mut actual, &plan, limit);
            #[cfg(feature = "heap_census")]
            if n == 50 {
                // Four executions of the five-step piece. Materialize two
                // dynamic words each time and two recoveries only once.
                assert_eq!(p.as_ref().unwrap().mix.outputs, 4 * 2 + 2);
            }
            assert_eq!(
                p.map(|p| (p.steps, p.next_pc)),
                (n > 0).then_some((n, expected.pc()))
            );
            assert_eq!(elements(&actual), elements(&expected));
            for reg in 0..plan.registers {
                let abs = actual.reg_base() + u32::from(reg);
                assert_eq!(
                    actual.registers.get_generation_epoch(abs),
                    expected.registers.get_generation_epoch(abs)
                );
                if Reg(reg) != OWNER {
                    assert_eq!(
                        actual.get_reg(Reg(reg)).to_bits(),
                        expected.get_reg(Reg(reg)).to_bits(),
                        "limit {limit} generation {generation} r{reg}"
                    );
                }
            }
        }
    }
}

#[test]
fn separate_cycles_restore_the_same_word_across_backedges_and_budgets() {
    use crate::instruction::{CompareOp, Instruction as I};
    let mov = |dst, src| I::Mov {
        dst: Reg(dst),
        src: Reg(src),
    };
    // After each SetE take B on the diagonal and A otherwise. The arms swap
    // r5 and r7 through r6 in opposite orders. Their only recoverable word
    // is r9. A partial execution can write a counter there instead of r1.
    let (module, plan, exit) = around_drop(
        [
            I::JmpCmp {
                op: CompareOp::Eq,
                a: Reg(0),
                b: Reg(4),
                offset: 7,
            },
            mov(6, 5),
            mov(5, 7),
            mov(7, 6),
            mov(9, 0),
            mov(9, 1),
            I::Jmp { offset: 6 },
            mov(6, 7),
            mov(7, 5),
            mov(5, 6),
            mov(9, 4),
            mov(9, 1),
        ],
        [],
    );
    assert_eq!(
        plan.blocks.recovery.as_ref(),
        &[(Slot(9), Source::entry(Slot(1)))]
    );
    for entry in [10, 16] {
        let b = plan.blocks.at(entry).unwrap();
        assert_eq!((b.len, b.direct, b.deferred, b.outputs.len()), (5, 2, 1, 4));
        assert_eq!(b.outputs[0].dst, Slot(9));
        assert!(b.actions.is_empty());
    }
    // The same wire trace has 37 steps per outer turn, then a two-step
    // exit. At step 31 the second store and both swaps already committed,
    // but the second retirement can still refuse at the generation limit.
    let start = |generation| {
        let mut s = enter(&module, &plan, generation);
        s.set_reg(Reg(9), Value::from_i64(19));
        s
    };
    let compare_frame = |actual: &InterpreterState, expected: &InterpreterState, n| {
        assert_eq!(elements(actual), elements(expected), "after {n}");
        for reg in 0..plan.registers {
            let slot = actual.reg_base() + u32::from(reg);
            assert_eq!(
                actual.registers.get_generation_epoch(slot),
                expected.registers.get_generation_epoch(slot),
                "after {n} r{reg}"
            );
            if Reg(reg) != OWNER {
                assert_eq!(
                    actual.get_reg(Reg(reg)).to_bits(),
                    expected.get_reg(Reg(reg)).to_bits(),
                    "after {n} r{reg}"
                );
            }
        }
    };

    for (generation, cap) in [(7, 76), (GEN_MAX - 1, 31)] {
        for limit in 0..=77 {
            let mut actual = start(generation);
            let mut expected = start(generation);
            let owner = actual.get_reg(OWNER).to_bits();
            let n = limit.min(cap);
            assert_eq!(wire(&mut expected, exit, n), n);
            let result = run(&mut actual, &plan, limit);
            #[cfg(feature = "heap_census")]
            if let Some(p) = &result {
                // Independent end positions on the wire. A partial piece
                // uses ordinary steps, which are absent from block totals.
                let count =
                    |ends: [usize; 4]| ends.into_iter().filter(|&end| end <= n).count() as u32;
                let reads = count([8, 23, 45, 61]);
                let swaps = count([15, 30, 52, 68]);
                let m = &p.mix;
                assert_eq!(m.blocks, reads + swaps, "limit {limit}");
                assert_eq!(m.block_steps, 4 * reads + 5 * swaps);
                assert_eq!(m.actions, 3 * reads);
                assert_eq!(
                    m.outputs,
                    4 * reads + 3 * swaps + u32::from(swaps > 0),
                    "limit {limit}"
                );
            }
            assert_eq!(
                result.map(|p| (p.steps, p.next_pc)),
                (n > 0).then_some((n, expected.pc()))
            );
            assert_eq!(actual.get_reg(OWNER).to_bits(), owner);
            compare_frame(&actual, &expected, n);
        }
    }

    // Re-enter at the actual outer header after polling. Each visit owes
    // exactly one restoration, so the split trace has 30 outputs versus 29.
    let mut actual = start(7);
    let mut expected = start(7);
    for (budget, pc, n) in [(37, plan.entry_pc, 37), (39, exit, 76)] {
        assert_eq!(actual.pc(), plan.entry_pc);
        assert_eq!(wire(&mut expected, exit, budget), budget);
        let p = run(&mut actual, &plan, budget).unwrap();
        assert_eq!((p.steps, p.next_pc, expected.pc()), (budget, pc, pc));
        #[cfg(feature = "heap_census")]
        assert_eq!(
            (
                p.mix.blocks,
                p.mix.block_steps,
                p.mix.actions,
                p.mix.outputs,
                p.published
            ),
            (4, 18, 6, 15, 8)
        );
        actual.set_pc(p.next_pc);
        compare_frame(&actual, &expected, n);
    }
}

#[test]
fn caller_input_reopens_after_independent_stores_at_every_budget() {
    use crate::{instruction::Instruction as I, types::TypeRef};
    // The ordinary nested loop stores a float. Read a second float from
    // a caller loan into the same destination before the existing Drop.
    let input = Reg(9);
    let (module, plan, exit) = around_drop(
        [
            I::GetE {
                dst: Reg(5),
                arr: input,
                idx: Reg(4),
            },
            I::CloneTyped {
                dst: Reg(7),
                src: Reg(5),
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            },
            I::SetE {
                arr: OWNER,
                idx: Reg(4),
                value: Reg(7),
            },
        ],
        [],
    );
    assert!(
        plan.views
            .iter()
            .any(|v| v.param_idx == input.0 && !v.writable)
    );
    let words = [2.25, -0.5].map(Value::from_f64);
    // At the first saturated drop both stores are visible. A short source
    // misses its second GetE after the next ordinary store has succeeded.
    for (len, generation, cap) in [(2, 9, 62), (2, GEN_MAX, 12), (1, 9, 21)] {
        let prepare = || {
            let mut s = enter(&module, &plan, generation);
            s.config.cbgr_enabled = true;
            let owner = alloc_list_from_values(&mut s, &words[..len]).unwrap();
            s.registers.set(0, OWNER, owner);
            let slot = u32::from(OWNER.0);
            s.set_reg(
                input,
                Value::cbgr_regref(slot, s.registers.get_generation(slot), false),
            );
            (s, owner)
        };
        for limit in 0..=63 {
            let (mut actual, source) = prepare();
            let (mut expected, _) = prepare();
            let n = limit.min(cap);
            assert_eq!(wire(&mut expected, exit, n), n);
            let p = run(&mut actual, &plan, limit);
            assert_eq!(
                p.map(|p| (p.steps, p.next_pc)),
                (n > 0).then_some((n, expected.pc()))
            );
            assert_eq!(elements(&actual), elements(&expected), "prefix {n}");
            if n == 62 {
                assert_eq!(elements(&actual), words.map(|w| w.to_bits()));
            }
            let alias = actual.registers.get(0, OWNER);
            assert_eq!(alias.to_bits(), source.to_bits());
            let loan = DirectList::borrow(&actual, alias).unwrap();
            for (i, word) in words[..len].iter().enumerate() {
                assert_eq!(loan.get(i as i64).unwrap().to_bits(), word.to_bits());
            }
            for slot in 0..actual.registers.top() as u32 {
                assert_eq!(
                    actual.registers.get_generation_epoch(slot),
                    expected.registers.get_generation_epoch(slot)
                );
                if slot != u32::from(OWNER.0) && slot != actual.reg_base() + u32::from(OWNER.0) {
                    assert_eq!(
                        actual.registers.get_absolute(slot).to_bits(),
                        expected.registers.get_absolute(slot).to_bits(),
                        "slot {slot}, prefix {n}"
                    );
                }
            }
        }
    }

    // The carrier differs from the direct destination, but aliases the
    // same storage. Refuse before charging or committing the first store.
    let mut s = enter(&module, &plan, 9);
    s.config.cbgr_enabled = true;
    let owner = s.get_reg(OWNER);
    s.registers.set(0, OWNER, owner);
    let slot = u32::from(OWNER.0);
    s.set_reg(
        input,
        Value::cbgr_regref(slot, s.registers.get_generation(slot), false),
    );
    let before = elements(&s);
    assert!(run(&mut s, &plan, 62).is_none());
    assert_eq!(elements(&s), before);
}
