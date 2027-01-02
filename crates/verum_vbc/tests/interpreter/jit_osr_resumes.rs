//! Sparse OSR writeback uses the actual resume PC, including synthetic exits.
use super::*;
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Instruction as I, UnaryIntOp},
    module::{Constant, FunctionDescriptor, ParamDescriptor},
    types::{TypeId, TypeRef},
    value::{BoxedIntegerCapacityGuard, ValueTableUsage},
};
use verify::{ArrayElemKind, MAX_JIT_REGISTERS, ScalarSlotKind as K, verify_osr_loop_regions};

fn regions(mut module: VbcModule, code: &[I]) -> List<VerifiedOsrLoop> {
    let mut f = FunctionDescriptor::new(module.intern_string("loops"));
    f.id = FunctionId(0);
    f.register_count = 4;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.bytecode_length = encode_instructions_with_fixup(code, &mut module.bytecode) as u32;
    let id = module.add_function(f);
    module.header.function_table_count = 1;
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    verify_osr_loop_regions(&module, id, &module.typed_facts)
}

#[test]
fn only_reachable_jumps_can_name_a_new_external_exit() {
    let check = |route, site| {
        let code = [
            I::LoadI { dst: Reg(0), value: 0 },
            I::LoadI { dst: Reg(1), value: 4 },
            // Region indices 0..=5. The header exits to 6, the inner
            // jump to 7. Only the path through index 4 can loop.
            I::JmpCmp { op: CompareOp::Ge, a: Reg(0), b: Reg(1), offset: 6 },
            route,
            site,
            I::Jmp { offset: 4 },
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
            I::Jmp { offset: -5 },
            I::Nop,
            I::Ret { value: Reg(0) },
        ];
        regions(VbcModule::new("external_exit".into()), &code)
    };
    // No cold barrier. The skipped jump has no exit slot and the entire
    // unverified interval must be declined without indexing a missing PC.
    assert!(check(I::Jmp { offset: 3 }, I::Nop).is_empty());

    let branch = || I::JmpCmp { op: CompareOp::Ne, a: Reg(0), b: Reg(1), offset: 3 };
    let both = check(branch(), I::Nop);
    assert_eq!(both.len(), 1);
    assert_eq!(both[0].exit_pcs.len(), 2);
    let region = &both[0].region;
    let (slot, pc, back) = region.instructions[3].branch_target.unwrap();
    assert!(!back);
    assert_eq!(pc, both[0].exit_pcs[1]);
    assert_eq!(region.pc_to_index[&pc], slot);
    assert_eq!(region.instructions[slot].pc, pc);
    let mut two = both[0].clone();
    let pcs = two.exit_pcs.clone();
    let resumes = OsrResumes::compile(&mut two, pcs.as_slice()).unwrap();
    let exits = OsrNormalExits::new(pcs, &resumes);
    assert!(matches!(exits, OsrNormalExits::Other(_)));
    let mut state = InterpreterState::new(Arc::new(VbcModule::new("multiple".into())));
    state.registers.push_frame(4);
    for &pc in &two.exit_pcs {
        for status in [STATUS_DEOPT_TO_TIER0, STATUS_FUEL_EXHAUSTED] {
            let clean = resumes
                .restore(pc, exits.for_status(status), &mut state, 0, &[0; 4], &[])
                .unwrap();
            assert_eq!(clean, status == STATUS_DEOPT_TO_TIER0);
        }
    }

    // An unsupported operation can still hand off to Tier 0. Its
    // unreachable successor must not acquire a synthetic native exit.
    let cold = check(branch(), I::NewList { dst: Reg(2), capacity_hint: 0 });
    assert_eq!(cold.len(), 1);
    assert_eq!(cold[0].exit_pcs.len(), 1);
    for op in &cold[0].region.instructions.as_slice()[2..=3] {
        assert!(op.deopt_to_tier0);
        assert!(op.branch_target.is_none());
    }
}

#[test]
fn only_closed_untargeted_native_gaps_can_be_lowered_to_stubs() {
    let mut code = [
        I::LoadI { dst: Reg(0), value: 0 },
        I::LoadI { dst: Reg(1), value: 4 },
        I::Nop,
        I::JmpCmp { op: CompareOp::Ge, a: Reg(0), b: Reg(1), offset: 6 },
        I::Jmp { offset: 3 },
        I::LoadUnit { dst: Reg(2) },
        I::Jmp { offset: 1 },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
        I::Jmp { offset: -5 },
        I::Ret { value: Reg(0) },
    ];
    let check = |code: &[I]| regions(VbcModule::new("gap".into()), code);
    let loops = check(&code);
    assert_eq!(loops.len(), 1);
    let osr = &loops[0];
    assert_eq!(osr.exit_pcs.len(), 1);
    assert!(!osr.written_regs.contains(&2));
    for op in &osr.region.instructions.as_slice()[2..=3] {
        assert!(op.deopt_to_tier0 && op.branch_target.is_none());
    }
    for emitted in [
        aarch64::emit_region(&osr.region, true).unwrap(),
        x86_64::emit_region_for_abi(&osr.region, true, X86CallingConv::SysV),
    ] {
        assert!(OsrResumes::compile(&mut osr.clone(), &emitted.deopt_pcs).is_some());
    }
    // The ordinary branch table does not include these entry points.
    // A target at the header is valid. A target inside the gap is not.
    let guard = |deopt_offset| I::Guard {
        reg: Reg(0), expected_type: TypeId::INT.0, deopt_offset,
    };
    let switch = |default_offset, offset| I::Switch {
        value: Reg(0), default_offset, cases: vec![(1, offset)],
    };
    for incoming in [guard(1), switch(1, 1)] {
        code[2] = incoming;
        assert_eq!(check(&code).len(), 1);
    }
    for incoming in [guard(3), switch(1, 4), switch(3, 1)] {
        code[2] = incoming;
        assert!(check(&code).is_empty());
    }
    code[2] = I::Nop;
    code[6] = I::Jmp { offset: 3 }; // dead edge to a live external exit
    assert!(check(&code).is_empty());
    code[6] = I::Jmp { offset: 1 };
    code[2] = I::Jmp { offset: 3 }; // entry into the gap from the preheader
    assert!(check(&code).is_empty());
}

#[test]
fn osr_checked_read_stops_at_the_first_unpaid_loan() {
    let mut code = [
        I::LoadI { dst: Reg(0), value: 0 },
        I::LoadI { dst: Reg(1), value: 2 },
        I::JmpCmp { op: CompareOp::Ge, a: Reg(0), b: Reg(1), offset: 7 },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
        I::JmpCmp { op: CompareOp::Ne, a: Reg(0), b: Reg(1), offset: 4 },
        I::Ref { dst: Reg(2), src: Reg(0) },
        I::ChkRef { ref_reg: Reg(2) },
        I::Deref { dst: Reg(3), ref_reg: Reg(2) },
        I::Jmp { offset: -6 },
        I::Ret { value: Reg(0) },
    ];
    let check = |code: &[I]| regions(VbcModule::new("checked_load".into()), code);
    let loops = check(&code);
    assert_eq!(loops.len(), 1);
    let osr = &loops[0];
    let site = &osr.region.instructions[3];
    assert!(site.deopt_to_tier0 && matches!(site.instr, I::Ref { .. }));
    if host_supports_native_jit() {
        let emitted = emit_host_region(&osr.region, true).unwrap();
        let mut arena = ExecCodeArena::new();
        let entry = arena.allocate(emitted.code.as_slice()).unwrap().as_ptr() as usize;
        let mut slots = [0, 2, -1, -2];
        let mut retired = 0;
        let exit = run_native_window(
            entry, &mut slots, NativeViews::Fixed(&[]), 4, &mut retired,
        ).unwrap();
        assert_eq!((exit.status, exit.vbc_pc), (STATUS_DEOPT_TO_TIER0, site.pc));
        // Four operations on the bypass and three on the second trip.
        assert_eq!(retired, 7);
        assert_eq!(slots, [2, 2, -1, -2]);
    }
    for offset in [5, 6] {
        code[1] = I::Jmp { offset }; // external entry at ChkRef or Deref
        assert!(check(&code).is_empty());
    }
    code[1] = I::LoadI { dst: Reg(1), value: 2 };
    code[4] = I::Nop; // no remaining backedge without the checked read
    assert!(check(&code).is_empty());
}

#[test]
fn checked_read_distinguishes_reborrow_and_both_generation_guards() {
    use crate::instruction::CbgrSubOpcode;
    use crate::interpreter::{CbgrViolationKind, dispatch_loop_table};

    // A prior data dereference survives overwriting its destination. The
    // same three opcodes must then read the allocation instead of the slot.
    let code = [
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::AllocateUser as u8,
            operands: vec![4, 6, 7],
        },
        I::Deref { dst: Reg(0), ref_reg: Reg(5) },
        I::LoadI { dst: Reg(0), value: 41 },
        I::Ref { dst: Reg(1), src: Reg(0) },
        I::ChkRef { ref_reg: Reg(1) },
        I::Deref { dst: Reg(2), ref_reg: Reg(1) },
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::DeallocUser as u8,
            operands: vec![3, 4],
        },
        I::Ret { value: Reg(0) },
    ];
    let mut m = VbcModule::new("checked_loan".into());
    let mut f = FunctionDescriptor::new(m.intern_string("loan"));
    f.id = FunctionId(0);
    f.register_count = 8;
    let pcs = code.map(|op| {
        let pc = m.bytecode.len() as u32;
        crate::bytecode::encode_instruction(&op, &mut m.bytecode);
        pc
    });
    f.bytecode_length = m.bytecode.len() as u32;
    let id = m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let s = &mut InterpreterState::new(Arc::new(m));
    s.config.count_instructions = true;
    s.config.cbgr_enabled = true;
    s.config.timeout_ms = 0;
    s.call_stack.push_frame(id, 8, 0, Reg(0)).unwrap();
    s.registers.push_frame(8);
    s.set_reg(Reg(6), Value::from_i64(8));
    s.set_reg(Reg(7), Value::from_i64(8));
    let until = |s: &mut InterpreterState, steps: u64, boundary: usize| {
        let max = s.global_instruction_count + steps;
        s.config.max_instructions = max;
        assert!(matches!(dispatch_loop_table(s),
            Err(InterpreterError::InstructionLimitExceeded { count, limit })
                if limit == max && count == max + 1));
        assert_eq!(s.pc(), pcs[boundary]);
    };
    until(s, 1, 1);
    let addr = s.get_reg(Reg(4)).try_as_i64().unwrap() as usize;
    assert_ne!(addr, 0);
    let pointer = Value::from_ptr(addr as *mut u8);
    s.set_reg(Reg(5), pointer);
    s.cbgr_mutable_ptrs.insert(addr);
    until(s, 2, 3);
    assert_eq!(s.get_reg(Reg(0)).try_as_i64(), Some(41));
    assert_eq!(s.cbgr_deref_source, Some((0, addr)));
    until(s, 1, 4);
    assert_eq!(s.get_reg(Reg(1)).bits(), pointer.bits());
    assert!(!s.cbgr_mutable_ptrs.contains(&addr));
    assert_eq!(s.cbgr_ref_creation_epoch.get(&addr), Some(&s.heap.epoch()));
    assert_eq!(s.cbgr_deref_source, None);
    until(s, 1, 5);
    until(s, 1, 6);
    assert_eq!(s.get_reg(Reg(2)).bits(), 0); // zero-initialized CBGR payload
    assert_eq!(s.cbgr_deref_source, Some((2, addr)));

    // A different pending source must be consumed but cannot redirect Ref.
    s.set_pc(pcs[3]);
    until(s, 1, 4);
    assert!(s.get_reg(Reg(1)).is_cbgr_regref());
    assert_eq!(s.cbgr_deref_source, None);
    until(s, 2, 6);
    assert_eq!(s.get_reg(Reg(2)).try_as_i64(), Some(41));
    assert_eq!(s.stats.cbgr_stats.tier0_refs, 2);
    assert_eq!(s.stats.cbgr_stats.cbgr_checks, 2);
    assert_eq!(s.stats.cbgr_stats.tier0_derefs, 3);
    until(s, 1, 7); // release the allocation once, before the failure probes
    for paid in [1_u64, 2] {
        s.set_pc(pcs[3]);
        s.set_reg(Reg(2), Value::unit());
        until(s, paid, 3 + paid as usize);
        s.registers.bump_generation(0);
        let before = s.global_instruction_count;
        s.config.max_instructions = before + 1;
        assert!(matches!(dispatch_loop_table(s),
            Err(InterpreterError::CbgrPanic { failure, .. })
                if failure.kind == CbgrViolationKind::GenerationMismatch));
        assert_eq!(s.global_instruction_count, before + 1);
        assert!(s.get_reg(Reg(2)).is_unit());
    }
}

// A branch bypasses the last operation on all but the last trip. A native
// backedge exists even when the operation must be handed back to Tier 0.
fn check_bypass(module: VbcModule, setup: I, op: I, must_exit: bool) {
    let code = [
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::LoadI {
            dst: Reg(1),
            value: 4,
        },
        I::LoadI {
            dst: Reg(2),
            value: 9,
        },
        setup,
        I::JmpCmp {
            op: CompareOp::Ge,
            a: Reg(0),
            b: Reg(1),
            offset: 5,
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(0),
            src: Reg(0),
        },
        I::JmpCmp {
            op: CompareOp::Ne,
            a: Reg(0),
            b: Reg(1),
            offset: 2,
        },
        op,
        I::Jmp { offset: -4 },
        I::Ret { value: Reg(0) },
    ];
    let mut loops = regions(module, &code);
    assert_eq!(loops.len(), 1);
    let osr = loops.pop().unwrap();
    let region = &osr.region;
    let site = &region.instructions[3];
    assert_eq!(site.deopt_to_tier0, must_exit, "{:?}", site.instr);
    // Both a cold opcode using r2 and a synthetic exit flush earlier
    // definitions only. Check the native spill before sparse VM writeback.
    if must_exit {
        assert_eq!(osr_window_words(&osr), Some(2));
        if host_supports_native_jit() {
            let emitted = emit_host_region(region, true).unwrap();
            let mut arena = ExecCodeArena::new();
            let ptr = arena.allocate(emitted.code.as_slice()).unwrap().as_ptr() as usize;
            for (start, fuel, status, pc, result, steps) in [
                (4, 0, STATUS_DEOPT_TO_TIER0, osr.exit_pcs[0], 4, 1),
                (0, 0, STATUS_FUEL_EXHAUSTED, osr.entry_pc, 1, 4),
                (0, 3, STATUS_DEOPT_TO_TIER0, site.pc, 4, 15),
            ] {
                for tail in [0_i64, i64::MIN] {
                    let mut buf = [start, 4, tail, !tail];
                    let mut retired = 0;
                    let exit = run_native_window(
                        ptr,
                        &mut buf,
                        NativeViews::Fixed(&[]),
                        fuel,
                        &mut retired,
                    ).unwrap();
                    assert_eq!((exit.status, exit.vbc_pc), (status, pc));
                    assert_eq!((exit.remaining_fuel, retired), (0, steps));
                    assert_eq!(buf, [result, 4, tail, !tail]);
                }
            }
        }
    }
    for emitted in [
        aarch64::emit_region(region, true).unwrap(),
        x86_64::emit_region_for_abi(region, true, X86CallingConv::SysV),
    ] {
        let map = OsrResumes::compile(&mut osr.clone(), &emitted.deopt_pcs).unwrap();
        let live = [OsrWrite::Int(Reg(0))];
        assert_eq!(map.at(site.pc), must_exit.then_some(live.as_slice()));
        assert_eq!(map.at(osr.entry_pc).unwrap(), &live);
        assert_eq!(map.at(osr.exit_pcs[0]).unwrap(), &live);
    }
}

#[test]
fn an_addressed_drop_requires_a_resume_even_when_a_branch_skips_it() {
    for addressed in [false, true] {
        let setup = if addressed {
            I::Ref {
                src: Reg(2),
                dst: Reg(3),
            }
        } else {
            I::Nop
        };
        let drop = I::DropTyped {
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::INT),
        };
        check_bypass(VbcModule::new("retire".into()), setup, drop, addressed);
    }
}

#[test]
fn a_cold_literal_preserves_the_original_fault_even_for_a_dead_destination() {
    for (bits, must_exit) in [
        (0x7ff8_0000_0000_0042, false),
        (0x7ff9_0000_0000_0042, true),
    ] {
        let value = f64::from_bits(bits);
        for from_pool in [false, true] {
            let mut module = VbcModule::new("literal".into());
            let dst = Reg(2);
            let op = if from_pool {
                let const_id = module.add_constant(Constant::Float(value)).0;
                module.header.constant_pool_count = 1;
                I::LoadK { dst, const_id }
            } else {
                I::LoadF { dst, value }
            };
            check_bypass(module, I::Nop, op, must_exit);
        }
    }
}

#[test]
fn many_loops_admit_header_entries_but_exclude_either_external_source_to_an_interior_pc() {
    let mut code = List::from_iter([
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::LoadI {
            dst: Reg(1),
            value: 5,
        },
    ]);
    const COUNT: usize = 768;
    for i in 0..COUNT {
        // The increment already has an internal predecessor at +2. An
        // external source can be before or after that predecessor.
        code.extend([
            I::JmpCmp {
                op: CompareOp::Ge,
                a: Reg(0),
                b: Reg(1),
                offset: if i % 3 == 1 { 4 } else { 1 },
            },
            I::JmpCmp {
                op: CompareOp::Ge,
                a: Reg(0),
                b: Reg(1),
                offset: 5,
            },
            I::JmpCmp {
                op: CompareOp::Ne,
                a: Reg(0),
                b: Reg(1),
                offset: 2,
            },
            I::LoadI {
                dst: Reg(2),
                value: i as i64,
            },
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(0),
                src: Reg(0),
            },
            I::Jmp { offset: -4 },
            if i % 3 == 2 {
                I::Jmp { offset: -2 }
            } else {
                I::Nop
            },
        ]);
    }
    code.push(I::Ret { value: Reg(0) });
    let loops = regions(VbcModule::new("many".into()), &code);
    assert_eq!(loops.len(), COUNT / 3);
    for (i, mut osr) in loops.into_iter().enumerate() {
        assert!(matches!(
            osr.region.instructions[2].instr,
            I::LoadI { value, .. } if value == (i * 3) as i64
        ));
        let pcs = [osr.entry_pc, osr.exit_pcs[0]];
        let map = OsrResumes::compile(&mut osr, &pcs).unwrap();
        assert_eq!(map.writes.as_ref(), &[OsrWrite::Int(Reg(0))]);
        assert_eq!(map.at(pcs[0]), map.at(pcs[1]));
    }
}

// r0 and r2 are live inputs, only r1 is live at the return. The high
// temporary has been assigned before the fault but is dead at all exits.
fn division_image(temp: Reg) -> Arc<VbcModule> {
    let mut m = VbcModule::new("osr_resumes".into());
    let mut f = FunctionDescriptor::new(m.intern_string("divide"));
    f.id = FunctionId(0);
    f.register_count = MAX_JIT_REGISTERS;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    for _ in 0..3 {
        f.params.push(ParamDescriptor {
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    }
    let code = [
        I::NewList {
            dst: Reg(4),
            capacity_hint: 0,
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: Reg(3),
            b: Reg(0),
            offset: 5,
        },
        I::LoadI {
            dst: temp,
            value: 91,
        },
        I::BinaryI {
            op: BinaryIntOp::Div,
            dst: Reg(1),
            a: Reg(1),
            b: Reg(2),
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(3),
            src: Reg(3),
        },
        I::Jmp { offset: -4 },
        I::Ret { value: Reg(1) },
    ];
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    Arc::new(m)
}

fn verified() -> VerifiedOsrLoop {
    let m = division_image(Reg(MAX_JIT_REGISTERS - 1));
    let mut loops = verify_osr_loop_regions(&m, FunctionId(0), &m.typed_facts);
    assert_eq!(loops.len(), 1);
    loops.pop().unwrap()
}

#[test]
fn osr_window_preserves_temporary_and_implicit_slots() {
    let mut osr = verified();
    // The temporary is dead in every resume row. It can still spill.
    assert_eq!(osr_window_words(&osr), Some(MAX_JIT_REGISTERS));
    // Isolate the sources of the bound. These synthetic rows are never run.
    osr.written_regs.clear();
    assert_eq!(osr_window_words(&osr), Some(MAX_JIT_REGISTERS));
    osr.region.instructions.clear();
    osr.live_in_scalars.clear();
    assert_eq!(osr_window_words(&osr), Some(1));
    osr.region.param_count = 4;
    assert_eq!(osr_window_words(&osr), Some(4));
    osr.live_in_scalars.push((61, K::Bool));
    assert_eq!(osr_window_words(&osr), Some(62));
    osr.written_regs.push(201);
    assert_eq!(osr_window_words(&osr), Some(202));
    osr.written_regs.push(MAX_JIT_REGISTERS);
    assert_eq!(osr_window_words(&osr), None);
}

#[test]
fn narrow_osr_prefix_agrees_with_a_full_window_on_each_exit() {
    if !host_supports_native_jit() {
        return;
    }
    let m = division_image(Reg(5));
    let mut loops = verify_osr_loop_regions(&m, FunctionId(0), &m.typed_facts);
    assert_eq!(loops.len(), 1);
    let osr = loops.pop().unwrap();
    let fault = osr.region.instructions[2].pc;
    let mut arena = ExecCodeArena::new();
    for metered in [false, true] {
        let installed = JitCache::install_osr_group(
            &mut arena,
            List::from_iter([osr.clone()]),
            List::new(),
            metered,
            &m,
            &[],
        );
        assert_eq!(installed.len(), 1);
        let entry = &installed[0];
        assert_eq!(entry.entry_pc, osr.entry_pc);
        assert_eq!((entry.window_words, entry.frame_reg_count), (6, MAX_JIT_REGISTERS));
        for (divisor, fuel, status, pc, expected) in [
            (0, 2, STATUS_DIVISION_BY_ZERO, fault, 24),
            (2, 0, STATUS_FUEL_EXHAUSTED, osr.entry_pc, 12),
            (2, 2, STATUS_DEOPT_TO_TIER0, osr.exit_pcs[0], 6),
        ] {
            let run = |count| {
                let mut storage = EMPTY_WINDOW;
                let buf = register_window(&mut storage, count).unwrap();
                assert_eq!(buf.len(), usize::from(count));
                buf[..4].copy_from_slice(&[2, 24, divisor, 0]);
                let mut retired = 0;
                let exit = run_native_window(
                    entry.entry_ptr,
                    buf,
                    NativeViews::Fixed(&[]),
                    fuel,
                    &mut retired,
                ).unwrap();
                assert_eq!((exit.status, exit.vbc_pc), (status, pc));
                let mut state = InterpreterState::new(m.clone());
                state.registers.push_frame(entry.frame_reg_count);
                let untouched = Reg(MAX_JIT_REGISTERS - 1);
                state.registers.set(0, untouched, Value::from_i64(-9));
                let clean = entry
                    .resumes
                    .restore(pc, entry.exits.for_status(exit.status), &mut state, 0, buf, &[])
                    .unwrap();
                assert_eq!(clean, status == STATUS_DEOPT_TO_TIER0);
                assert_eq!(state.registers.get(0, Reg(1)).try_as_i64(), Some(expected));
                assert_eq!(state.registers.get(0, untouched).try_as_i64(), Some(-9));
                (exit.remaining_fuel, retired, buf[1], buf[3])
            };
            assert_eq!(run(entry.window_words), run(osr.region.register_count));
        }
    }
}

#[test]
fn both_backends_select_the_target_of_a_fuel_exit_and_the_faulting_instruction() {
    let osr = verified();
    let region = &osr.region;
    let div = region.instructions[2].pc;
    let jump = region.instructions[4].pc;
    let clean = osr.exit_pcs[0];
    assert_eq!(osr.written_regs.as_slice(), &[1, 3, MAX_JIT_REGISTERS - 1]);
    for metered in [false, true] {
        for emitted in [
            aarch64::emit_region(region, metered).unwrap(),
            x86_64::emit_region_for_abi(region, metered, X86CallingConv::SysV),
            x86_64::emit_region_for_abi(region, metered, X86CallingConv::Win64),
        ] {
            let resumes = OsrResumes::compile(&mut osr.clone(), &emitted.deopt_pcs).unwrap();
            let live = [OsrWrite::Int(Reg(1)), OsrWrite::Int(Reg(3))];
            assert_eq!(resumes.at(osr.entry_pc).unwrap(), &live);
            assert_eq!(resumes.at(div).unwrap(), &live);
            assert_eq!(resumes.at(clean).unwrap(), &live[..1]);
            assert!(resumes.at(jump).is_none());
            // Backends are free to emit the two equivalent exits apart.
            assert!(resumes.writes.len() <= 5);
            assert_eq!(resumes.rows.len(), 3);
        }
    }
}

#[test]
fn repeated_guards_share_a_row_and_no_live_writes_differs_from_no_row() {
    let mut osr = verified();
    let pc = osr.exit_pcs[0];
    let resumes = OsrResumes::compile(&mut osr.clone(), &[pc, pc]).unwrap();
    assert_eq!(resumes.writes.as_ref(), &[OsrWrite::Int(Reg(1))]);
    assert_eq!(resumes.rows.len(), 1);
    assert!(resumes.at(osr.entry_pc).is_none());
    osr.written_regs = List::from_iter([3, MAX_JIT_REGISTERS - 1]);
    let empty = OsrResumes::compile(&mut osr.clone(), &[pc]).unwrap();
    assert!(empty.at(pc).unwrap().is_empty());
    let mut vm = Interpreter::new(Arc::new(VbcModule::new("empty".into())));
    let exits = OsrNormalExits::new(osr.exit_pcs.clone(), &empty);
    assert!(matches!(exits, OsrNormalExits::Single { .. }));
    for status in [
        STATUS_DEOPT_TO_TIER0,
        STATUS_RUNTIME_ERROR,
        STATUS_DIVISION_BY_ZERO,
        STATUS_FUEL_EXHAUSTED,
    ] {
        let clean = empty
            .restore(pc, exits.for_status(status), &mut vm.state, 0, &[], &[])
            .unwrap();
        assert_eq!(clean, status == STATUS_DEOPT_TO_TIER0);
    }
    assert!(matches!(
        empty.restore(osr.entry_pc, exits.for_status(STATUS_DEOPT_TO_TIER0), &mut vm.state, 0, &[], &[]),
        Err(InterpreterError::InvalidBytecode { .. })
    ));
    assert!(OsrResumes::compile(&mut osr, &[u32::MAX]).is_none());
    let index = *osr.region.pc_to_index.get(&pc).unwrap();
    osr.region.instructions[index].in_slot_kinds.clear();
    assert!(OsrResumes::compile(&mut osr, &[pc]).is_none());
}

#[test]
fn guarded_exits_bind_both_intervals_without_reclassifying_faults_or_guards() {
    let mut osr = verified();
    let head = osr.entry_pc;
    let side = osr.region.instructions[2].pc;
    let normal = osr.exit_pcs[0];
    let mut resumes = OsrResumes::compile(&mut osr, &[head, side, normal]).unwrap();
    let edge = verify::guarded_join::Contract {
        normal,
        side,
        prefix_steps: 1,
        joined_steps: 3,
        retired: Some(Reg(MAX_JIT_REGISTERS - 1)),
    };
    let rows = GuardedRows::bind(edge, &resumes).unwrap();
    let exits = OsrNormalExits::Guarded(Box::new(rows));
    assert_eq!(exits.pcs(), &[normal]);
    let active = exits.for_status(STATUS_DEOPT_TO_TIER0);
    let mut state = InterpreterState::new(division_image(Reg(MAX_JIT_REGISTERS - 1)));
    state.registers.push_frame(MAX_JIT_REGISTERS);
    let buf = [0, 31, 0, 2];

    // An earlier guard still needs the emitted map. Only the normal and
    // side PCs can resolve without it, and only normal is a clean transfer.
    assert!(
        !resumes
            .restore(head, active, &mut state, 0, &buf, &[])
            .unwrap()
    );
    resumes.rows.clear();
    state.registers.set(0, Reg(3), Value::from_i64(17));
    assert!(
        resumes
            .restore(normal, active, &mut state, 0, &buf, &[])
            .unwrap()
    );
    assert_eq!(state.registers.get(0, Reg(3)).try_as_i64(), Some(17));
    assert!(
        !resumes
            .restore(side, active, &mut state, 0, &buf, &[])
            .unwrap()
    );
    assert_eq!(state.registers.get(0, Reg(3)).try_as_i64(), Some(2));
    assert!(
        resumes
            .restore(head, active, &mut state, 0, &buf, &[])
            .is_err()
    );
    for status in [
        STATUS_RUNTIME_ERROR,
        STATUS_DIVISION_BY_ZERO,
        STATUS_FUEL_EXHAUSTED,
    ] {
        for pc in [side, normal] {
            assert!(
                resumes
                    .restore(pc, exits.for_status(status), &mut state, 0, &buf, &[])
                    .is_err()
            );
        }
    }
}

#[test]
fn guarded_binding_rejects_stale_sources_and_writes_on_every_post_split_exit() {
    let mut osr = verified();
    let head = osr.entry_pc;
    let side = osr.region.instructions[2].pc;
    let guard = osr.region.instructions[3].pc;
    let normal = osr.exit_pcs[0];
    let mut resumes = OsrResumes::compile(&mut osr, &[head, side, normal]).unwrap();
    let slot = Reg(3);
    let edge = verify::guarded_join::Contract {
        normal,
        side,
        prefix_steps: 1,
        joined_steps: 3,
        retired: Some(slot),
    };
    // Only head may use the old value. A present empty row is legitimate.
    resumes.rows.insert(side, 0..0);
    assert!(GuardedRows::bind(edge, &resumes).is_some());
    assert!(
        GuardedRows::bind(
            verify::guarded_join::Contract {
                side: normal,
                ..edge
            },
            &resumes
        )
        .is_none()
    );
    resumes.rows.remove(&side);
    assert!(GuardedRows::bind(edge, &resumes).is_none());
    resumes.rows.insert(side, 0..u32::MAX);
    assert!(GuardedRows::bind(edge, &resumes).is_none());

    for pc in [side, guard, normal] {
        resumes.rows.insert(side, 0..0);
        resumes.rows.insert(normal, 0..0);
        resumes.rows.remove(&guard);
        resumes.rows.insert(pc, 0..1);
        for write in [
            OsrWrite::Int(slot),
            OsrWrite::Field {
                dst: slot,
                owner: 0,
                index: 0,
            },
            OsrWrite::Alias {
                dst: Reg(1),
                src: slot,
            },
            OsrWrite::Alias {
                dst: slot,
                src: Reg(1),
            },
        ] {
            resumes.writes[0] = write;
            assert!(
                GuardedRows::bind(edge, &resumes).is_none(),
                "{pc}: {write:?}"
            );
        }
        resumes.writes[0] = OsrWrite::Alias {
            dst: Reg(1),
            src: Reg(2),
        };
        assert!(GuardedRows::bind(edge, &resumes).is_some());
    }
}

#[test]
fn an_unemitted_normal_exit_cannot_borrow_another_resume_row() {
    let mut osr = verified();
    let head = osr.entry_pc;
    let exit = osr.exit_pcs[0];
    let both = OsrResumes::compile(&mut osr.clone(), &[head, exit]).unwrap();
    let single = OsrNormalExits::new(osr.exit_pcs.clone(), &both);
    let normal = single.for_status(STATUS_DEOPT_TO_TIER0);
    let mut state = InterpreterState::new(division_image(Reg(MAX_JIT_REGISTERS - 1)));
    state.registers.push_frame(MAX_JIT_REGISTERS);
    // The backedge and the normal exit have different live registers.
    let buf = [0, 31, 0, 2];
    assert!(!both.restore(head, normal, &mut state, 0, &buf, &[]).unwrap());
    assert!(both.restore(exit, normal, &mut state, 0, &[0; 4], &[]).unwrap());
    assert_eq!(state.registers.get(0, Reg(3)).try_as_i64(), Some(2));

    let resumes = OsrResumes::compile(&mut osr, &[head]).unwrap();
    let exits = OsrNormalExits::new(osr.exit_pcs, &resumes);
    let normal = exits.for_status(STATUS_DEOPT_TO_TIER0);
    assert!(!resumes.restore(head, normal, &mut state, 0, &buf, &[]).unwrap());
    assert_eq!(state.registers.get(0, Reg(1)).try_as_i64(), Some(31));
    assert!(matches!(
        resumes.restore(exit, normal, &mut state, 0, &[0; 4], &[]),
        Err(InterpreterError::InvalidBytecode { pc, message })
            if pc == exit as usize && message == format!("missing OSR resume map at bytecode PC {exit}")
    ));
    assert_eq!(state.registers.get(0, Reg(1)).try_as_i64(), Some(31));
}

#[test]
fn sparse_writes_follow_dense_frame_order_and_reuse_the_original_wide_integer() {
    // Exercise every write kind directly against the full-frame materializer.
    // Test rows never enter a native emitter or become executable code.
    let mut osr = verified();
    let pc = osr.entry_pc;
    let array = |param_idx, source_field| K::ArrayView {
        view_idx: 1,
        param_idx,
        source_field,
        elem: ArrayElemKind::Int,
        writable: false,
    };
    let record = |param_idx| K::RecordView {
        view_idx: 0,
        param_idx,
        type_id: TypeId(100),
        field_count: 2,
        writable: false,
    };
    let kinds = [
        K::Int,
        K::Float,
        K::Bool,
        K::Unit,
        array(4, None),
        record(5),
        array(4, None),
        record(5),
        array(8, Some((0, 1))),
        array(8, None),
        K::Unknown,
        K::Dead,
        K::Int,
    ];
    osr.written_regs = (0..kinds.len() as u16).collect();
    for (i, kind) in kinds.into_iter().enumerate() {
        osr.region.instructions[0].in_slot_kinds[i] = kind;
    }
    let map = OsrResumes::compile(&mut osr, &[pc]).unwrap();
    assert_eq!(
        map.at(pc).unwrap(),
        &[
            OsrWrite::Int(Reg(0)),
            OsrWrite::Float(Reg(1)),
            OsrWrite::Bool(Reg(2)),
            OsrWrite::Unit(Reg(3)),
            OsrWrite::Alias {
                dst: Reg(6),
                src: Reg(4)
            },
            OsrWrite::Alias {
                dst: Reg(7),
                src: Reg(5)
            },
            OsrWrite::Field {
                dst: Reg(8),
                owner: 0,
                index: 1
            },
            OsrWrite::Alias {
                dst: Reg(9),
                src: Reg(8)
            },
            OsrWrite::Int(Reg(12)),
        ]
    );
    assert!(std::mem::size_of::<OsrWrite>() <= 8);

    let mut vm = Interpreter::new(Arc::new(VbcModule::new("writeback".into())));
    let count = kinds.len() as u16;
    let state = &mut vm.state;
    let a = state.registers.try_push_frame(count).unwrap();
    let b = state.registers.try_push_frame(count).unwrap();
    let seed = Value::from_i64(i64::MAX);
    for base in [a, b] {
        state.registers.set(base, Reg(0), seed);
        for i in 1..count {
            state
                .registers
                .set(base, Reg(i), Value::from_i64(i64::from(i)));
        }
    }
    let mut fields = [Value::unit(), Value::from_i64(771)];
    let views = [JitArrayView {
        data: fields.as_mut_ptr().cast(),
        len: 2,
    }];
    let mut buf = [0i64; 13];
    buf[0] = i64::MAX;
    buf[1] = (-0.0f64).to_bits() as i64;
    buf[2] = -1;
    buf[12] = 77;
    let before = ValueTableUsage::current_thread();
    let _guard = BoxedIntegerCapacityGuard::with_max_entries(
        before.boxed_i64.entries as u64,
        before.boxed_i128.entries as u64,
    );
    let exits = OsrNormalExits::new(List::from_iter([pc]), &map);
    for (value, status) in [(771, STATUS_DEOPT_TO_TIER0), (772, STATUS_FUEL_EXHAUSTED)] {
        fields[1] = Value::from_i64(value);
        let clean = map.restore(pc, exits.for_status(status), state, a, &buf, &views).unwrap();
        assert_eq!(clean, status == STATUS_DEOPT_TO_TIER0);
        materialize_live_regs(state, b, count, &buf, &kinds, &views).unwrap();
        for i in 0..count {
            assert_eq!(
                state.registers.get(a, Reg(i)).to_bits(),
                state.registers.get(b, Reg(i)).to_bits(),
                "r{i}"
            );
        }
        assert_eq!(state.registers.get(a, Reg(0)).to_bits(), seed.to_bits());
        assert_eq!(
            state.registers.get(a, Reg(9)).to_bits(),
            fields[1].to_bits()
        );
        assert_eq!(state.registers.get(a, Reg(10)).as_i64(), 10);
        assert_eq!(state.registers.get(a, Reg(11)).as_i64(), 11);
    }
    assert_eq!(
        ValueTableUsage::current_thread().boxed_i64,
        before.boxed_i64
    );
}

#[test]
fn wide_resume_map_consumes_dense_rows_and_keeps_offsets_above_u16() {
    // Exercise metadata only. A dense projection spans more than 65,535
    // writes and two kinds of exit may share the last PC.
    let mut osr = verified();
    let mut template = osr.region.instructions[0].clone();
    let count = osr.region.register_count;
    osr.written_regs = (0..count).collect();
    template.in_slot_kinds.fill(K::Int);
    let mut pcs = List::new();
    let rows = usize::from(u16::MAX) / usize::from(count) + 2;
    let first = osr.region.instructions.len();
    for i in 0..rows {
        let pc = 0x8000_0000 + i as u32;
        template.pc = pc;
        template.in_slot_kinds[0] = if i + 1 == rows {
            K::Float
        } else if i % 2 == 0 {
            K::Int
        } else {
            K::Bool
        };
        osr.region.pc_to_index.insert(pc, first + i);
        osr.region.instructions.push(template.clone());
        pcs.push(pc);
    }
    let last = *pcs.last().unwrap();
    pcs.push(last);
    let resumes = OsrResumes::compile(&mut osr, &pcs).unwrap();
    assert_eq!(resumes.rows.len(), rows);
    assert_eq!(resumes.writes.len(), rows * usize::from(count));
    assert!(resumes.rows[&last].start > u32::from(u16::MAX));
    let exits = OsrNormalExits::new(List::from_iter([last]), &resumes);
    assert!(matches!(exits, OsrNormalExits::Single { pc, start, len }
        if pc == last && start == resumes.rows[&last].start && len == count));
    assert_eq!(resumes.at(last).unwrap()[0], OsrWrite::Float(Reg(0)));
    assert_eq!(resumes.at(pcs[0]).unwrap()[0], OsrWrite::Int(Reg(0)));
    assert!(
        osr.region.instructions.as_slice()[first..]
            .iter()
            .all(|item| item.in_slot_kinds.capacity() == 0)
    );
    assert_eq!(
        osr.region.instructions[0].in_slot_kinds.len(),
        usize::from(count)
    );
}

#[test]
fn distinct_guard_pcs_share_identical_recovery_programs_but_not_different_sources() {
    let mut osr = verified();
    let mut pcs = List::new();
    osr.written_regs = List::from_iter([1, 3]);
    for (i, item) in osr.region.instructions.iter_mut().enumerate() {
        item.in_slot_kinds[1] = K::Int;
        item.in_slot_kinds[3] = K::RecordView {
            param_idx: if i < 3 { 0 } else { 2 },
            view_idx: 0,
            type_id: TypeId(100),
            field_count: 2,
            writable: false,
        };
        pcs.push(item.pc);
    }
    let resumes = OsrResumes::compile(&mut osr, &pcs).unwrap();
    assert_eq!(resumes.writes.len(), 4);
    for (i, pc) in pcs.iter().enumerate() {
        let src = if i < 3 { Reg(0) } else { Reg(2) };
        assert_eq!(
            resumes.at(*pc).unwrap(),
            &[OsrWrite::Int(Reg(1)), OsrWrite::Alias { dst: Reg(3), src }]
        );
    }
}

#[test]
fn decimal_bridge_checks_the_retired_prefix_before_any_allocation() {
    use crate::interpreter::dispatch_table::handlers::cbgr::drop_typed_text;
    use super::runtime_bridge::{
        BRIDGE_DEOPT_AT_PC, BRIDGE_OK, JitRuntimeContext, TEXT_OP_INT_TO_TEXT, jit_rt_text_op,
        pack_pc_meta,
    };

    let mut state = InterpreterState::new(Arc::new(VbcModule::new("budget".into())));
    state.call_stack.push_frame(FunctionId(0), 1, 0, Reg(0)).unwrap();
    state.registers.push_frame(1);
    state.set_reg(Reg(0), Value::from_i64(-100_000));
    let before = state.heap.stats().total_allocs;
    let meta = pack_pc_meta(u16::from(TEXT_OP_INT_TO_TEXT), 17);
    for retired in [4u64, 3] {
        let mut bridge = JitRuntimeContext::new(&mut state, 0, &[], &[], &mut [], &[], 12, 8, true, None);
        bridge.retired_ptr = &retired;
        bridge.out_value = 91;
        // SAFETY: The state, context and retired count remain live and exclusively
        // accessible through this synchronous call. There are no native views.
        let status = unsafe { jit_rt_text_op(&mut bridge, meta, -100_000, 0) };
        assert_eq!(state.get_reg(Reg(0)).try_as_i64(), Some(-100_000));
        if retired == 4 {
            assert_eq!((status, bridge.out_value), (BRIDGE_DEOPT_AT_PC, 91));
            assert_eq!((bridge.stats.reentries, bridge.stats.runtime_calls), (1, 0));
            assert_eq!(state.heap.stats().total_allocs, before);
        } else {
            assert_eq!(status, BRIDGE_OK);
            assert_eq!(bridge.stats.native_continuations, 1);
            assert_eq!(state.heap.stats().total_allocs, before + 1);
            let owner = Value::from_bits(bridge.out_value as u64);
            assert!(owner.is_regular_ptr() && state.heap.contains(owner.as_ptr()));
            state.set_reg(Reg(0), owner);
            drop_typed_text(&mut state, Reg(0)).unwrap();
            assert!(state.get_reg(Reg(0)).is_unit());
            assert!(!state.heap.contains(owner.as_ptr()));
        }
    }
}

#[test]
fn decimal_envelope_and_mandatory_side_exit_do_not_speculate() {
    use crate::instruction::TextSubOpcode;
    let op = TextSubOpcode::IntToText as u8;
    assert!(backend::decode_runtime_text_op(op, &[3]).is_none());
    assert!(backend::decode_runtime_text_op(op, &[3, 0, 1]).is_none());
    assert!(backend::decode_runtime_text_op(op, &[3, 0]).is_some());

    let code = [
        I::LoadI { dst: Reg(0), value: 1_000_000 },
        I::LoadI { dst: Reg(1), value: 1_000_002 },
        I::LoadI { dst: Reg(2), value: 1_000_001 },
        I::JmpCmp { op: CompareOp::Ge, a: Reg(0), b: Reg(1), offset: 7 }, // 3 -> 10
        I::JmpCmp { op: CompareOp::Ne, a: Reg(0), b: Reg(2), offset: 4 }, // 4 -> 8
        I::TextExtended { sub_op: op, operands: vec![3, 0] },
        I::Concat { dst: Reg(2), a: Reg(3), b: Reg(3) },
        I::Jmp { offset: 4 }, // 7 -> 11
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
        I::Jmp { offset: -6 }, // 9 -> 3
        I::Ret { value: Reg(0) },
        I::DropTyped { src: Reg(2), type_ref: TypeRef::Concrete(TypeId::TEXT) },
        I::DropTyped { src: Reg(3), type_ref: TypeRef::Concrete(TypeId::TEXT) },
        I::Ret { value: Reg(0) },
    ];
    let loops = regions(VbcModule::new("mandatory".into()), &code);
    assert_eq!(loops.len(), 1);
    let region = &loops[0].region;
    let render = &region.instructions[2];
    assert!(matches!(render.instr, I::TextExtended { .. }));
    assert!(render.deopt_to_tier0);
    assert!(!region.has_runtime_ops);
}

#[test]
fn osr_forwarded_scalar_requires_consistent_value_parameter_and_live_tag() {
    let check = |ty, semantic: Option<TypeId>| {
        let mut module = VbcModule::new("forwarded".into());
        let mut f = FunctionDescriptor::new(module.intern_string("forward"));
        f.id = FunctionId(0);
        f.register_count = 4;
        f.params.push(ParamDescriptor {
            type_ref: TypeRef::Concrete(ty),
            ..Default::default()
        });
        f.semantic_params = semantic.map(|t| List::from_iter([Some(TypeRef::Concrete(t))]));
        f.return_type = TypeRef::Concrete(ty);
        // The copy reaches the exit, but never a typed use in the loop.
        let code = [
            I::LoadI { dst: Reg(1), value: 0 },
            I::LoadI { dst: Reg(2), value: 5 },
            I::Mov { dst: Reg(3), src: Reg(0) },
            I::JmpCmp { op: CompareOp::Ge, a: Reg(1), b: Reg(2), offset: 4 },
            I::Mov { dst: Reg(3), src: Reg(0) },
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(1), src: Reg(1) },
            I::Jmp { offset: -3 },
            I::Ret { value: Reg(3) },
        ];
        f.bytecode_length = encode_instructions_with_fixup(&code, &mut module.bytecode) as u32;
        let id = module.add_function(f);
        module.header.function_table_count = 1;
        module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
        verify_osr_loop_regions(&module, id, &module.typed_facts)
    };
    for (ty, kind, wrong) in [
        (TypeId::INT, K::Int, Value::from_bool(true)),
        (TypeId::BOOL, K::Bool, Value::from_i64(1)),
        (TypeId::FLOAT, K::Float, Value::from_i64(0)),
    ] {
        let loops = check(ty, Some(ty));
        assert_eq!(loops.len(), 1, "{ty:?}");
        let region = &loops[0];
        assert!(region.live_in_scalars.contains(&(0, kind)));
        assert!(!region.written_regs.contains(&0));
        assert_eq!(unbox_slot_kind(wrong, kind), None);
    }
    assert!(check(TypeId::INT, Some(TypeId::BOOL)).is_empty());
    assert!(check(TypeId::TEXT, None).is_empty());
}

fn live_index() -> I {
    I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(2), b: Reg(6) }
}

fn cold_moves(after_call: I) -> (VbcModule, FunctionId) {
    use crate::instruction::RegRange;

    // The handler keeps this ordinary callee out of the scalar region.
    let child = [
        I::TryBegin { handler_offset: 6 },
        I::JmpCmp { op: CompareOp::Ne, a: Reg(0), b: Reg(1), offset: 2 },
        I::Throw { error: Reg(0) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(0), b: Reg(1) },
        I::TryEnd,
        I::Ret { value: Reg(2) },
        I::RethrowException,
    ];
    let parent = [
        I::JmpCmp { op: CompareOp::Ge, a: Reg(2), b: Reg(3), offset: 8 },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
        I::JmpCmp { op: CompareOp::Ne, a: Reg(2), b: Reg(3), offset: 5 },
        I::Mov { dst: Reg(4), src: Reg(0) },
        I::Mov { dst: Reg(5), src: Reg(1) },
        I::Call { dst: Reg(6), func_id: 0, args: RegRange::new(Reg(4), 2) },
        after_call,
        I::Jmp { offset: -7 },
        I::Ret { value: Reg(2) },
    ];
    let mut m = VbcModule::new("cold_moves".into());
    let id = FunctionId(1);
    for (fid, name, count, ops) in [
        (FunctionId(0), "cold_add", 2, child.as_slice()),
        (id, "forward", 4, parent.as_slice()),
    ] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = fid;
        f.register_count = 7;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        for _ in 0..count {
            f.params.push(ParamDescriptor {
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
        }
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(ops, &mut m.bytecode) as u32;
        assert_eq!(m.add_function(f), fid);
    }
    m.header.function_table_count = 2;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    (m, id)
}

#[test]
fn osr_forwarded_moves_check_the_live_frame_and_resume_at_the_unpaid_call() {
    use crate::interpreter::{InterpreterConfig, InterpreterImage};

    let (m, id) = cold_moves(live_index());
    let loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
    assert_eq!(loops.len(), 1);
    let call = &loops[0].region.instructions[5];
    assert!(call.deopt_to_tier0 && matches!(call.instr, I::Call { .. }));
    if !host_supports_native_jit() {
        return;
    }
    let mut vm = InterpreterImage::from_linked(m.into()).unwrap().instantiate(InterpreterConfig {
        jit_policy: JitPolicy::AllowNative, max_instructions: 1000,
        count_instructions: false, timeout_ms: 0, cancel_flag: None, ..Default::default()
    }).unwrap();
    vm.execute_function_with_args(id, &[1, 2, 0, 0].map(Value::from_i64)).unwrap();
    let s = &mut vm.state;
    let base = s.call_stack.push_frame(id, 7, 0, Reg(0)).unwrap();
    s.registers.push_frame(7);
    s.call_stack.current_mut().unwrap().parameter_convention_checked = true;
    // Exercise both tag checks around a successful transfer in the same VM.
    let wide = [i64::MAX, i64::MIN].map(Value::from_i64);
    for bad in [Some(1usize), None, Some(0), None] {
        let mut input = [0, 0, 0, 2, -4, -5, -6].map(Value::from_i64);
        input[..2].copy_from_slice(&wide);
        if let Some(i) = bad {
            input[i] = Value::from_bool(true);
        }
        for (i, v) in input.into_iter().enumerate() {
            s.set_reg(Reg(i as u16), v);
        }
        s.set_pc(0);
        s.global_instruction_count = 1;
        let step = try_execute_live_osr_loop(s, 1000, None).unwrap();
        assert_eq!(s.call_stack.depth(), 1);
        if bad.is_some() {
            assert_eq!(step, LiveJitStep::Skipped);
            assert_eq!((s.pc(), s.global_instruction_count), (0, 1));
        } else {
            assert_eq!(step, LiveJitStep::Deopted);
            // Four instructions on the bypass, five to reach Call.
            assert_eq!((s.pc(), s.global_instruction_count), (call.pc, 9));
            input[2] = Value::from_i64(2);
            assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(i64::MAX));
            assert_eq!(s.get_reg(Reg(5)).try_as_i64(), Some(i64::MIN));
        }
        for (i, v) in input.into_iter().enumerate() {
            if bad.is_some() || !matches!(i, 4 | 5) {
                assert_eq!(s.get_reg(Reg(i as u16)).bits(), v.bits());
            }
        }
    }
    s.call_stack.pop_frame().unwrap();
    s.registers.pop_frame(base);
}

#[test]
fn only_the_paid_child_return_can_supply_the_next_osr_header() {
    use crate::interpreter::{InterpreterConfig, InterpreterImage, dispatch_loop_table};

    let (module, id) = cold_moves(live_index());
    let loops = verify_osr_loop_regions(&module, id, &module.typed_facts);
    assert_eq!(loops.len(), 1);
    let osr = &loops[0];
    let ops = &osr.region.instructions;
    let call = &ops[5];
    assert!(call.deopt_to_tier0 && matches!(call.instr, I::Call { .. }));
    // This path is reachable only through the unpaid Call. The add is
    // executable bytecode, but has no verified native inputs at this PC.
    assert!(ops[6].deopt_to_tier0);
    assert_eq!(call.next_pc, ops[6].pc);
    assert_eq!(call.in_slot_kinds[2], K::Int);
    let m = Arc::new(module);
    let run = |jit_policy, max_instructions, rhs| {
        let mut vm = InterpreterImage::from_linked(m.clone())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy,
                max_instructions,
                count_instructions: false,
                timeout_ms: 0,
                cancel_flag: None,
                ..Default::default()
            })
            .unwrap();
        let result = vm.execute_function_with_args(id, &[6, rhs, 0, 2].map(Value::from_i64));
        (vm, result)
    };
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        // Four steps on the bypass, five to reach Call, then Call and five
        // child steps. Ret publishes r6 before adding to the live index.
        for (limit, pc, index) in [
            (9, call.pc, 2),
            (15, call.next_pc, 2),
            (16, ops[7].pc, 11),
            (17, osr.entry_pc, 11),
        ] {
            let (mut vm, result) = run(policy, limit, 3);
            assert!(
                matches!(result, Err(InterpreterError::InstructionLimitExceeded { count, limit: cap }) if count == limit + 1 && cap == limit)
            );
            let s = &mut vm.state;
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!((s.pc(), s.get_reg(Reg(2)).try_as_i64()), (pc, Some(index)));
            if limit >= 15 {
                assert_eq!(s.get_reg(Reg(6)).try_as_i64(), Some(9));
            }
            if limit == 15 && policy == JitPolicy::AllowNative && host_supports_native_jit() {
                let cache = s.baseline_jit().unwrap();
                assert!(cache.osr_site(&s.module, id, call.next_pc).is_none());
                let site = cache.osr_site(&s.module, id, osr.entry_pc).unwrap();
                assert!(matches!(site, OsrSite::Installed(_)));
                s.config.max_instructions = 1000;
                // A stale hint must not redirect the add to the loop header.
                let reject = |s: &mut InterpreterState| {
                    let before = (s.pc(), s.global_instruction_count, s.get_reg(Reg(2)).bits());
                    assert_eq!(
                        execute_osr_site(s, site, 1000, None).unwrap(),
                        LiveJitStep::Skipped
                    );
                    assert_eq!(
                        (s.pc(), s.global_instruction_count, s.get_reg(Reg(2)).bits()),
                        before
                    );
                };
                reject(s);
                s.set_pc(osr.entry_pc);
                let extra = s.registers.push_frame(1);
                reject(s);
                s.registers.pop_frame(extra);
                s.call_stack
                    .current_mut()
                    .unwrap()
                    .parameter_convention_checked = false;
                reject(s);
                s.call_stack
                    .current_mut()
                    .unwrap()
                    .parameter_convention_checked = true;
                s.set_pc(call.next_pc);
                let exits = s.baseline_jit().unwrap().live_frame_exits();
                assert_eq!(dispatch_loop_table(s).unwrap().try_as_i64(), Some(11));
                assert_eq!(s.global_instruction_count, 20); // includes the refused step
                assert_eq!(
                    s.baseline_jit().unwrap().live_frame_exits().returned,
                    exits.returned + 1
                );
            }
        }
        let (vm, stopped) = run(policy, 14, 3);
        assert!(matches!(
            stopped,
            Err(InterpreterError::InstructionLimitExceeded {
                count: 15,
                limit: 14
            })
        ));
        let child = vm.state.call_stack.current().unwrap();
        assert_eq!(
            (child.function, child.return_pc, child.return_reg),
            (FunctionId(0), call.next_pc, Reg(6))
        );
        assert_eq!(vm.state.call_stack.parent().unwrap().pc, call.next_pc);
        let (vm, failed) = run(policy, 1000, 6);
        assert!(matches!(failed, Err(InterpreterError::Panic { .. })));
        assert_eq!(vm.state.global_instruction_count, 14); // TryBegin, comparison, Throw, Rethrow
        assert_eq!(vm.state.call_stack.depth(), 2);
        let parent = vm.state.call_stack.parent().unwrap();
        assert_eq!(
            vm.state.registers.get(parent.reg_base, Reg(2)).try_as_i64(),
            Some(2)
        );
        assert_ne!(
            vm.state.registers.get(parent.reg_base, Reg(6)).try_as_i64(),
            Some(12)
        );
        let (vm, done) = run(policy, 1000, 3);
        assert_eq!(done.unwrap().try_as_i64(), Some(11));
        assert_eq!(vm.state.global_instruction_count, 19);
    }
}

#[test]
fn overwrite_after_return_does_not_restore_the_dead_index_at_call() {
    use crate::interpreter::{InterpreterConfig, InterpreterImage, dispatch_loop_table};

    // Unlike an add, this continuation kills the index before the next read.
    // The sparse row must omit r2. Resuming still needs the returned r6.
    let (module, id) = cold_moves(I::Mov { dst: Reg(2), src: Reg(6) });
    let loops = verify_osr_loop_regions(&module, id, &module.typed_facts);
    assert_eq!(loops.len(), 1);
    let call = &loops[0].region.instructions[5];
    assert!(call.deopt_to_tier0 && matches!(call.instr, I::Call { .. }));
    assert_eq!(call.in_slot_kinds[2], K::Unknown);
    let m = Arc::new(module);
    for jit_policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        for (limit, pc) in [(9, call.pc), (15, call.next_pc)] {
            let mut vm = InterpreterImage::from_linked(m.clone())
                .unwrap()
                .instantiate(InterpreterConfig {
                    jit_policy,
                    max_instructions: limit,
                    count_instructions: false,
                    timeout_ms: 0,
                    cancel_flag: None,
                    ..Default::default()
                })
                .unwrap();
            let result = vm.execute_function_with_args(id, &[6, 3, 0, 2].map(Value::from_i64));
            assert!(matches!(
                result,
                Err(InterpreterError::InstructionLimitExceeded { count, limit: cap })
                    if count == limit + 1 && cap == limit
            ));
            let s = &mut vm.state;
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(s.pc(), pc);
            if limit == 15 {
                assert_eq!(s.get_reg(Reg(6)).try_as_i64(), Some(9));
            }
            s.config.max_instructions = 1000;
            assert_eq!(dispatch_loop_table(s).unwrap().try_as_i64(), Some(9));
            assert_eq!(s.global_instruction_count, 20);
        }
    }
}

fn preheader_module(before: I, load: I, after: I, ty: TypeId, value: Constant) -> VbcModule {
    let mut m = VbcModule::new("preheader".into());
    assert_eq!(m.add_constant(value).0, 0);
    m.header.constant_pool_count = 1;
    let code = [
        I::LoadI {
            dst: Reg(1),
            value: 0,
        },
        I::LoadI {
            dst: Reg(2),
            value: 5,
        },
        before,
        load,
        after,
        I::Mov {
            dst: Reg(3),
            src: Reg(0),
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: Reg(1),
            b: Reg(2),
            offset: 4,
        },
        I::Mov {
            dst: Reg(3),
            src: Reg(0),
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(1),
            src: Reg(1),
        },
        I::Jmp { offset: -3 },
        I::Ret { value: Reg(3) },
    ];
    let mut f = FunctionDescriptor::new(m.intern_string("forward"));
    f.id = FunctionId(0);
    f.register_count = 4;
    f.return_type = TypeRef::Concrete(ty);
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

fn preheader_move(
    before: I,
    load: I,
    after: I,
    ty: TypeId,
    value: Constant,
) -> List<VerifiedOsrLoop> {
    let m = preheader_module(before, load, after, ty, value);
    verify_osr_loop_regions(&m, FunctionId(0), &m.typed_facts)
}

#[test]
fn osr_local_origin_must_precede_every_external_entry() {
    let literal = || I::LoadI {
        dst: Reg(0),
        value: 19,
    };
    let via = |offset| I::JmpCmp {
        op: CompareOp::Eq,
        a: Reg(1),
        b: Reg(2),
        offset,
    };
    let check =
        |before, after| preheader_move(before, literal(), after, TypeId::INT, Constant::Int(0));
    // Entering at the definition preserves it. Skipping to its successor
    // or straight to the header must not grant the guard.
    let loops = check(via(1), I::Nop);
    assert_eq!(loops.len(), 1);
    assert!(loops[0].live_in_scalars.contains(&(0, K::Int)));
    assert!(!loops[0].written_regs.contains(&0));
    assert!(check(via(2), I::Nop).is_empty());
    assert!(check(via(4), I::Nop).is_empty());
    assert!(check(I::TryBegin { handler_offset: 4 }, I::TryEnd).is_empty());
    assert!(check(I::Nop, literal()).is_empty());
    assert!(
        check(
            I::Nop,
            I::Ref {
                dst: Reg(3),
                src: Reg(0)
            }
        )
        .is_empty()
    );
    let drop = I::DropTyped {
        src: Reg(0),
        type_ref: TypeRef::Concrete(TypeId::INT),
    };
    assert!(check(I::Nop, drop).is_empty());
    let bad = I::LoadI {
        dst: Reg(MAX_JIT_REGISTERS),
        value: 0,
    };
    assert!(check(I::Nop, bad).is_empty());
}

#[test]
fn osr_local_pool_bounds_and_full_width_integers() {
    let check = |const_id, value| {
        preheader_move(
            I::Nop,
            I::LoadK {
                dst: Reg(0),
                const_id,
            },
            I::Nop,
            TypeId::INT,
            Constant::Int(value),
        )
    };
    for value in [i64::MIN, i64::MAX] {
        let loops = check(0, value);
        assert_eq!(loops.len(), 1);
        assert!(loops[0].live_in_scalars.contains(&(0, K::Int)));
        assert!(check(1, value).is_empty());
    }
}

#[test]
fn osr_local_float_literals_use_the_same_payload_check_as_getters() {
    for (bits, exact) in [
        (0x8000_0000_0000_0000, true),
        (0x7ff8_0000_0000_0042, true),
        (0x7ff9_0000_0000_0042, false),
    ] {
        let value = f64::from_bits(bits);
        for load in [
            I::LoadF { dst: Reg(0), value },
            I::LoadK {
                dst: Reg(0),
                const_id: 0,
            },
        ] {
            let loops = preheader_move(I::Nop, load, I::Nop, TypeId::FLOAT, Constant::Float(value));
            assert_eq!(loops.len(), usize::from(exact));
            if exact {
                assert!(loops[0].live_in_scalars.contains(&(0, K::Float)));
            }
        }
    }
}

#[test]
fn osr_preheader_uses_the_current_slot_and_preserves_a_mistagged_frame() {
    use crate::interpreter::{InterpreterConfig, InterpreterImage};

    if !host_supports_native_jit() {
        return;
    }
    // The metered whole-function route cannot inline an ordinary
    // call with arguments. The call retires before this loop's header.
    let mut m = preheader_module(
        I::Call {
            dst: Reg(3),
            func_id: 1,
            args: crate::instruction::RegRange::new(Reg(1), 1),
        },
        I::LoadI {
            dst: Reg(0),
            value: 19,
        },
        I::Nop,
        TypeId::INT,
        Constant::Int(0),
    );
    let child = [
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
        I::Ret { value: Reg(0) },
    ];
    let mut f = FunctionDescriptor::new(m.intern_string("increment"));
    f.id = FunctionId(1);
    f.register_count = 1;
    f.params.push(ParamDescriptor {
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(&child, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 2;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let id = FunctionId(0);
    let loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
    assert_eq!(loops.len(), 1);
    assert!(loops[0].live_in_scalars.contains(&(0, K::Int)));
    assert!(!loops[0].written_regs.contains(&0));
    let header = loops[0].entry_pc;
    let mut vm = InterpreterImage::from_linked(m.into())
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            max_instructions: 1000,
            count_instructions: false,
            timeout_ms: 0,
            cancel_flag: None,
            ..Default::default()
        })
        .unwrap();
    assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(19));
    let s = &mut vm.state;
    let base = s.call_stack.push_frame(id, 4, 0, Reg(0)).unwrap();
    s.registers.push_frame(4);
    s.call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    for value in [
        Value::from_bool(true),
        Value::from_i64(77),
        Value::from_i64(i64::MIN),
    ] {
        let input = [
            value,
            Value::from_i64(3),
            Value::from_i64(5),
            Value::from_i64(-7),
        ];
        for (i, v) in input.into_iter().enumerate() {
            s.set_reg(Reg(i as u16), v);
        }
        s.set_pc(header);
        s.global_instruction_count = 1;
        let step = try_execute_live_osr_loop(s, 1000, None).unwrap();
        if let Some(n) = value.try_as_i64() {
            assert_eq!(step, LiveJitStep::OsrNormal, "slot {n} at {header}");
            // Two four-op trips (3 -> 4 -> 5) and the final header.
            // The dispatch charge of one already includes the first test.
            assert_eq!(
                (s.pc(), s.global_instruction_count),
                (loops[0].exit_pcs[0], 9)
            );
            assert_eq!(s.get_reg(Reg(3)).try_as_i64(), Some(n));
        } else {
            assert_eq!(step, LiveJitStep::Skipped);
            assert_eq!((s.pc(), s.global_instruction_count), (header, 1));
            for (i, v) in input.into_iter().enumerate() {
                assert_eq!(s.get_reg(Reg(i as u16)).bits(), v.bits());
            }
        }
    }
    s.call_stack.pop_frame().unwrap();
    s.registers.pop_frame(base);
}

#[test]
fn cold_children_can_spend_the_last_box_before_the_parent_resumes() {
    use crate::interpreter::dispatch_loop_table_with_entry_depth;
    use crate::value::{MAX_SMALL_INT, boxed_words_fit};

    // Enter the actual Tier-0 suffix of a verified Text -> Text callee at
    // its fuel exit. One last iteration boxes r1 before returning the Text.
    let mut m = VbcModule::new("nested_boxes".into());
    let mut f = FunctionDescriptor::new(m.intern_string("child"));
    f.id = FunctionId(0);
    f.register_count = 4;
    f.params.push(ParamDescriptor {
        type_ref: TypeRef::Concrete(TypeId::TEXT),
        ..Default::default()
    });
    f.return_type = TypeRef::Concrete(TypeId::TEXT);
    let code = [
        I::LoadI { dst: Reg(1), value: MAX_SMALL_INT - NATIVE_FUEL as i64 - 1 },
        I::LoadI { dst: Reg(2), value: 1 },
        I::LoadI { dst: Reg(3), value: MAX_SMALL_INT },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(1), a: Reg(1), b: Reg(2) },
        I::JmpCmp { op: CompareOp::Le, a: Reg(1), b: Reg(3), offset: -1 },
        I::Ret { value: Reg(0) },
    ];
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let child = verify_scalar_region_with_callees(&m, id, &m.typed_facts, false, &mut |_| {
        CalleeResolution::Unavailable
    }).unwrap();
    assert!(child.returns_tagged_value && child.has_backedge);
    let head = &child.instructions[3];
    assert_eq!(head.in_slot_kinds.as_slice(), &[K::TaggedValue, K::Int, K::Int, K::Int]);

    // The parent row and suspended register snapshots are synthetic. The parent may need
    // one new Int word before restoring a tagged write.
    let mut osr = verified();
    let pc = osr.entry_pc;
    osr.written_regs = List::from_iter([1, 2]);
    osr.region.instructions[0].in_slot_kinds[1] = K::Int;
    osr.region.instructions[0].in_slot_kinds[2] = K::TaggedValue;
    let map = OsrResumes::compile(&mut osr, &[pc]).unwrap();
    let mut s = InterpreterState::new(Arc::new(m));
    s.config.jit_policy = JitPolicy::Disabled;
    let base = s.call_stack.push_frame(id, 4, 0, Reg(0)).unwrap();
    assert_eq!(s.registers.try_push_frame(4).unwrap(), base);
    let text = Value::from_small_string("ok").unwrap();
    let bits = text.to_bits() as i64;
    s.registers.set(base, Reg(0), text);
    let before = ValueTableUsage::current_thread();
    let n = before.boxed_i64.entries as u64;
    let m128 = before.boxed_i128.entries as u64;
    let _limit = BoxedIntegerCapacityGuard::with_max_entries(n + 8, m128);
    assert!(boxed_words_fit(4 + 4));
    for i in 0..8 {
        if i == 7 {
            // Taking the parent's upper bound out of circulation would
            // reject the last valid addition, even for an inline parent.
            let _reserve = BoxedIntegerCapacityGuard::with_max_entries(n + 7, m128);
            assert!(Value::try_from_i64(MAX_SMALL_INT + 1).is_err());
        }
        let b = s.call_stack.push_frame(id, 4, 0, Reg(0)).unwrap();
        assert_eq!(s.registers.try_push_frame(4).unwrap(), b);
        s.call_stack.current_mut().unwrap().parameter_convention_checked = true;
        materialize_live_regs(
            &mut s, b, 4, &[bits, MAX_SMALL_INT, 1, MAX_SMALL_INT],
            head.in_slot_kinds.as_slice(), &[],
        ).unwrap();
        s.set_pc(head.pc);
        assert_eq!(dispatch_loop_table_with_entry_depth(&mut s, 1).unwrap().to_bits(), text.to_bits());
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(ValueTableUsage::current_thread().boxed_i64.entries as u64, n + i + 1);
    }
    assert!(!boxed_words_fit(1));
    let wide = [0, MAX_SMALL_INT + 1, bits, 0];
    assert!(matches!(
        map.restore(pc, None, &mut s, base, &wide, &[]),
        Err(InterpreterError::OutOfMemory { requested: 8, available: 0 })
    ));
    map.restore(pc, None, &mut s, base, &[0, MAX_SMALL_INT, bits, 0], &[]).unwrap();
    assert_eq!(s.registers.get(base, Reg(2)).to_bits(), text.to_bits());
    s.call_stack.pop_frame().unwrap();
    s.registers.pop_frame(base);
}
