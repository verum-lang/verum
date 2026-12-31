//! Compare each observable prefix of a real lowered loop against the ordinary
//! wire handlers. The dispatcher, not execute::run, owns polling and charging.
use super::super::plan::tests::{nested, nested_drop};
use super::*;
use crate::{
    interpreter::dispatch_table::{
        DISPATCH_TABLE, DispatchResult, alloc_list_from_values, handlers::list_storage::DirectList,
    },
    module::VbcModule,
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
    let plan = Plan::lower(&module, &verified).unwrap();
    let module = Arc::new(module);
    for limit in 0..=51 {
        let mut actual = enter(&module, &plan, 9);
        let mut expected = enter(&module, &plan, 9);
        let owner = actual.get_reg(OWNER).to_bits();
        let n = wire(&mut expected, verified.exit_pcs[0], limit);
        assert_eq!(n, limit.min(50));
        let result = run(&mut actual, &plan, limit);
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
fn decline_only_the_first_unsafe_operation_and_preserve_prior_stores() {
    let (module, verified) = nested(0);
    let plan = Plan::lower(&module, &verified).unwrap();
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
    let plan = Plan::lower(&module, &verified).unwrap();
    let mut s = enter(&Arc::new(module), &plan, 7);
    let old = Value::from_i64(MAX_SMALL_INT + 1);
    s.set_reg(TEMP, old);
    s.set_reg(Reg(0), Value::from_i64(2));
    let p = run(&mut s, &plan, 80).unwrap();
    assert_eq!((p.steps, p.next_pc), (2, verified.exit_pcs[0]));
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
    let plan = Plan::lower(&module, &verified).unwrap();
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
            assert_eq!((p.steps, p.next_pc), (2, verified.exit_pcs[0]));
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
    let plan = Plan::lower(&module, &verified).unwrap();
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
    let verified = verify_osr_loop_regions(&m, id, &m.typed_facts);
    let plan = Plan::lower(&m, &verified[0]).unwrap();
    assert!(plan.views.is_empty());
    let m = Arc::new(m);
    for (generation, expected_steps, drops) in [(7, 8, 2), (GEN_MAX - 1, 7, 1)] {
        let mut actual = enter(&m, &plan, generation);
        let mut expected = enter(&m, &plan, generation);
        for s in [&mut actual, &mut expected] {
            s.set_reg(Reg(0), Value::from_i64(MIN_SMALL_INT / 2));
        }
        let slot = actual.reg_base() + u32::from(TEMP.0);
        assert_eq!(
            wire(&mut expected, verified[0].exit_pcs[0], expected_steps),
            expected_steps
        );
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
    let loops = verify_osr_loop_regions(&module, id, &module.typed_facts);
    assert_eq!(loops.len(), 1);
    let plan = Plan::lower(&module, &loops[0]).unwrap();
    let module = Arc::new(module);
    let store_pc = loops[0].region.instructions[9].pc;
    assert_eq!(module.bytecode[store_pc as usize], Opcode::SetE as u8);
    let exit = loops[0].exit_pcs[0];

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
        assert_eq!(actual.pc(), loops[0].region.instructions[9].next_pc);
        assert_eq!(elements(&actual), [(-0.0f64).to_bits(), 0.0f64.to_bits()]);
        assert_eq!(actual.registers.get_generation(base + u32::from(TEMP.0)), 9);
    }
}
