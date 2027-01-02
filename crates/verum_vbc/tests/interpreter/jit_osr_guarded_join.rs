//! A forward branch separates two read-only loops. Only the taken edge
//! can keep the first validated descriptor through the second loop.
use super::*;
use crate::{
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::{BinaryFloatOp, CompareOp, Instruction as I, UnaryFloatOp, UnaryIntOp},
    interpreter::{InterpreterConfig, InterpreterImage},
    module::{FunctionDescriptor, ParamDescriptor},
    types::{TypeId, TypeRef},
};
const ENTRY: FunctionId = FunctionId(0);
const N: Reg = Reg(0);
const GATE: Reg = Reg(1);
const SUM: Reg = Reg(2);
const CELLS: Reg = Reg(3);
const IDX: Reg = Reg(4);
const VAL: Reg = Reg(5);
const TEMP: Reg = Reg(6);
const COND: Reg = Reg(7);

#[derive(Debug, Clone, Copy)]
enum Case {
    Shared,
    DifferentOwner,
    ColdHead,
    WrittenInteger,
    ReplaceOwner,
    ReuseDrop,
    NoForwardEdge,
    LongArm,
    SideReturn(Reg),
    TailOnly,
    MultipleSides,
    Addressed(Option<bool>),
}

fn image(case: Case) -> (Arc<VbcModule>, List<u32>) {
    let mut m = VbcModule::new("guarded_join".into());
    let mut f = FunctionDescriptor::new(m.intern_string("twice"));
    f.id = ENTRY;
    f.return_type = TypeRef::Concrete(if matches!(case, Case::TailOnly) {
        TypeId::INT
    } else {
        TypeId::FLOAT
    });
    f.register_count = 9;
    for (name, ty) in [
        ("n", TypeId::INT),
        ("gate", TypeId::INT),
        ("sum", TypeId::FLOAT),
        ("cells", TypeId::LIST),
    ] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(ty),
            ..Default::default()
        });
    }
    let mut code = List::from_iter([
        I::NewList {
            dst: Reg(8),
            capacity_hint: 0,
        },
        I::LoadI { dst: IDX, value: 0 },
    ]);
    for second in [false, true] {
        if second {
            code.push(I::LoadI {
                dst: TEMP,
                value: 1,
            });
            code.push(I::CmpI {
                op: CompareOp::Lt,
                dst: COND,
                a: GATE,
                b: TEMP,
            });
            code.push(I::DropTyped {
                src: TEMP,
                type_ref: TypeRef::Concrete(TypeId::INT),
            });
            code.push(if matches!(case, Case::NoForwardEdge) {
                I::Nop
            } else {
                I::JmpNot {
                    cond: COND,
                    offset: if matches!(case, Case::LongArm) { 6 } else { 2 },
                }
            });
            code.push(match case {
                Case::SideReturn(value) => I::Ret { value },
                Case::TailOnly => I::Ret { value: N },
                Case::Addressed(None) => I::Ref {
                    dst: Reg(8),
                    src: N,
                },
                Case::Addressed(Some(mutable)) => I::RefChecked {
                    dst: Reg(8),
                    src: N,
                    mutable,
                },
                _ => I::UnaryF {
                    op: UnaryFloatOp::Neg,
                    dst: SUM,
                    src: SUM,
                },
            });
            if matches!(case, Case::LongArm) {
                code.push(I::TryBegin { handler_offset: 3 });
                code.push(I::TryEnd);
                code.push(I::Jmp { offset: 2 });
                code.push(I::RethrowException);
            }
            code.push(match case {
                Case::MultipleSides => I::JmpIf {
                    cond: COND,
                    offset: 2,
                },
                Case::TailOnly | Case::Addressed(_) => I::LoadI { dst: N, value: 2 },
                Case::ReplaceOwner => I::Mov {
                    dst: CELLS,
                    src: Reg(8),
                },
                Case::ReuseDrop => I::LoadI {
                    dst: TEMP,
                    value: 1,
                },
                _ => I::Nop,
            });
            code.push(I::LoadI { dst: IDX, value: 0 });
        }
        let arr = if second && matches!(case, Case::DifferentOwner) {
            Reg(8)
        } else {
            CELLS
        };
        let extra = if second {
            0
        } else {
            match case {
                Case::ColdHead => 2,
                Case::WrittenInteger => 1,
                _ => 0,
            }
        };
        code.push(I::JmpCmp {
            op: CompareOp::Ge,
            a: IDX,
            b: N,
            offset: 5 + extra,
        });
        if extra == 2 {
            code.push(I::JmpCmp {
                op: CompareOp::Ge,
                a: GATE,
                b: IDX,
                offset: 2,
            });
            code.push(I::DebugPrint { value: IDX });
        } else if extra == 1 {
            code.push(I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: GATE,
                src: GATE,
            });
        }
        code.push(I::GetE {
            dst: VAL,
            arr,
            idx: IDX,
        });
        code.push(I::BinaryF {
            op: BinaryFloatOp::Add,
            dst: SUM,
            a: SUM,
            b: VAL,
        });
        code.push(I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: IDX,
            src: IDX,
        });
        code.push(I::Jmp { offset: -4 - extra });
    }
    code.push(I::Ret {
        value: if matches!(case, Case::TailOnly) {
            N
        } else {
            SUM
        },
    });
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let mut pcs = List::new();
    let mut cursor = 0;
    while cursor < m.bytecode.len() {
        pcs.push(cursor as u32);
        decode_instruction(&m.bytecode, &mut cursor).unwrap();
    }
    (Arc::new(m), pcs)
}

#[test]
fn only_a_stable_shared_view_and_one_private_lifetime_can_cross() {
    for case in [
        Case::Shared,
        Case::DifferentOwner,
        Case::ColdHead,
        Case::WrittenInteger,
        Case::ReplaceOwner,
        Case::ReuseDrop,
        Case::NoForwardEdge,
        Case::SideReturn(SUM),
        Case::MultipleSides,
        Case::Addressed(None),
        Case::Addressed(Some(false)),
        Case::Addressed(Some(true)),
        Case::SideReturn(Reg(9)), // outside this frame, even on the deopt edge
    ] {
        let (m, pc) = image(case);
        let mut pending = None;
        assert!(
            verify::verify_resolved_region(
                &m,
                ENTRY,
                &m.typed_facts,
                true,
                &mut pending,
                &mut |_| CalleeResolution::Unavailable
            )
            .is_err()
        );
        let mut chains = List::new();
        let loops = pending
            .unwrap()
            .verify(&m, &mut chains, &mut |_| CalleeResolution::Unavailable);
        assert_eq!(loops.len(), 2, "{case:?}");
        if matches!(case, Case::MultipleSides | Case::Addressed(_)) {
            assert!(chains.is_empty(), "{case:?}");
        }
        let contract = chains.first().and_then(|joined| {
            verify::guarded_join::Contract::link(joined, loops[0].exit_pcs[0], loops[1].entry_pc)
        });
        assert_eq!(
            contract.is_some(),
            matches!(case, Case::Shared | Case::ColdHead | Case::SideReturn(SUM)),
            "{case:?}"
        );
        if let Some(c) = contract {
            let shift = if matches!(case, Case::ColdHead) { 2 } else { 0 };
            assert_eq!(
                (c.side, c.normal, c.retired),
                (pc[11 + shift], pc[19 + shift], Some(TEMP))
            );
            assert_eq!((c.prefix_steps, c.joined_steps), (4, 7));
            let long = &chains[0];
            assert_eq!(long.region.view_params, loops[0].region.view_params);
            if shift != 0 {
                assert!(long.region.instructions[long.region.pc_to_index[&pc[4]]].deopt_to_tier0);
            }
            assert!(
                long.region.instructions[long.region.pc_to_index[&pc[11 + shift]]].deopt_to_tier0
            );
            assert!(long.live_in_scalars.starts_with(&loops[0].live_in_scalars));
            assert!(
                long.live_in_scalars
                    .contains(&(GATE.0, ScalarSlotKind::Int))
            );
        }
    }
}

#[test]
fn side_exit_keeps_inherited_values_and_normal_exit_restores_tail_writes() {
    let (m, pc) = image(Case::TailOnly);
    let mut pending = None;
    assert!(
        verify::verify_resolved_region(&m, ENTRY, &m.typed_facts, true, &mut pending, &mut |_| {
            CalleeResolution::Unavailable
        },)
        .is_err()
    );
    let mut chains = List::new();
    let loops = pending
        .unwrap()
        .verify(&m, &mut chains, &mut |_| CalleeResolution::Unavailable);
    assert_eq!((loops.len(), chains.len()), (2, 1));
    let mut joined = chains.pop().unwrap();
    assert!(joined.live_in_scalars.contains(&(N.0, ScalarSlotKind::Int)));
    assert!(joined.written_regs.contains(&N.0));
    // Only the side row can keep N in place. A stop on the tail
    // backedge, a fault at GetE and a clean return all need its new value.
    let resume = OsrResumes::compile(&mut joined, &[pc[11], pc[14], pc[15], pc[19]]).unwrap();
    assert!(!resume.at(pc[11]).unwrap().contains(&OsrWrite::Int(N)));
    for i in [14, 15, 19] {
        assert!(resume.at(pc[i]).unwrap().contains(&OsrWrite::Int(N)), "{i}");
    }

    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        for limit in [0, 128] {
            let mut vm = InterpreterImage::from_linked(Arc::clone(&m))
                .unwrap()
                .instantiate(InterpreterConfig {
                    jit_policy: policy,
                    max_instructions: limit,
                    timeout_ms: 0,
                    count_instructions: false,
                    cbgr_enabled: true,
                    ..Default::default()
                })
                .unwrap();
            let cells = vm.alloc_list(&[Value::from_f64(3.0); 2]).unwrap();
            for (gate, expected) in [(0, 1), (1, 2), (0, 1)] {
                let result = vm
                    .execute_function_with_args(
                        ENTRY,
                        &[
                            Value::from_i64(1),
                            Value::from_i64(gate),
                            Value::from_f64(2.5),
                            cells,
                        ],
                    )
                    .unwrap();
                assert_eq!(result.try_as_i64(), Some(expected));
            }
            if policy == JitPolicy::AllowNative && host_supports_native_jit() {
                assert_eq!(vm.state.baseline_jit().unwrap().joined_osr_exits(), 1);
            }
            // The head stays in bounds. Only the tail advances to index 1.
            let short = vm.alloc_list(&[Value::from_f64(3.0)]).unwrap();
            let fault = vm.execute_function_with_args(
                ENTRY,
                &[
                    Value::from_i64(1),
                    Value::from_i64(1),
                    Value::from_f64(2.5),
                    short,
                ],
            );
            assert!(matches!(
                fault,
                Err(InterpreterError::IndexOutOfBounds {
                    index: 1,
                    length: 1
                })
            ));
        }
    }
}

#[test]
fn both_paths_match_tier_zero_and_keep_exact_cutoffs() {
    let (m, _) = image(Case::Shared);
    for gate in [0, 1] {
        for limit in [16, 17, 18, 19, 20, 21, 22, 64, 128] {
            let run = |jit_policy| {
                let mut vm = InterpreterImage::from_linked(Arc::clone(&m))
                    .unwrap()
                    .instantiate(InterpreterConfig {
                        jit_policy,
                        max_instructions: limit,
                        timeout_ms: 0,
                        count_instructions: false,
                        ..Default::default()
                    })
                    .unwrap();
                let cells = vm.alloc_list(&[Value::from_f64(3.0)]).unwrap();
                let result = vm.execute_function_with_args(
                    ENTRY,
                    &[
                        Value::from_i64(1),
                        Value::from_i64(gate),
                        Value::from_f64(2.5),
                        cells,
                    ],
                );
                let value = match result {
                    Ok(v) => Ok(v.try_as_f64().unwrap()),
                    Err(InterpreterError::InstructionLimitExceeded { count, limit }) => {
                        Err((count, limit))
                    }
                    other => panic!("{other:?}"),
                };
                if limit == 128 {
                    assert_eq!(value, Ok(if gate == 0 { -2.5 } else { 8.5 }));
                    if jit_policy == JitPolicy::AllowNative && host_supports_native_jit() {
                        assert_eq!(
                            vm.state.baseline_jit().unwrap().joined_osr_exits(),
                            u64::from(gate == 1)
                        );
                    }
                }
                (
                    value,
                    vm.state.global_instruction_count,
                    vm.state.call_stack.current().map(|f| f.pc),
                )
            };
            assert_eq!(
                run(JitPolicy::AllowNative),
                run(JitPolicy::Disabled),
                "gate={gate}, limit={limit}"
            );
        }
    }
}

#[test]
fn recheck_extra_input_owner_and_work_before_crossing_each_time() {
    if !host_supports_native_jit() {
        return;
    }
    let (m, pc) = image(Case::Shared);
    for limit in [0, 128] {
        let mut vm = InterpreterImage::from_linked(Arc::clone(&m))
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                max_instructions: limit,
                timeout_ms: 0,
                count_instructions: false,
                ..Default::default()
            })
            .unwrap();
        let first = vm.alloc_list(&[Value::from_f64(3.0)]).unwrap();
        let second = vm.alloc_list(&[Value::from_f64(4.0)]).unwrap();
        let args = [
            Value::from_i64(1),
            Value::from_i64(1),
            Value::from_f64(2.5),
            first,
        ];
        assert_eq!(
            vm.execute_function_with_args(ENTRY, &args)
                .unwrap()
                .try_as_f64(),
            Some(8.5)
        );
        let s = &mut vm.state;
        assert_eq!(s.registers.top(), 0);
        s.call_stack.push_frame(ENTRY, 9, 0, Reg(0)).unwrap();
        s.registers.push_frame(9);
        s.call_stack.current_mut().unwrap().parameter_convention_checked = true;
        let mut check = |gate, work, cells, budget, expected_pc: usize, sum: f64, steps: u64| {
            s.config.max_instructions = budget;
            s.config.typed_copy_limits.max_work = work;
            s.global_instruction_count = 1;
            s.set_pc(pc[2]);
            s.set_reg(N, args[0]);
            s.set_reg(SUM, args[2]);
            s.set_reg(CELLS, cells);
            s.set_reg(GATE, gate);
            s.set_reg(IDX, Value::from_i64(0));
            s.set_reg(TEMP, Value::from_i64(41));
            let before = s.registers.get_generation(u32::from(TEMP.0));
            let joined = s.baseline_jit().unwrap().joined_osr_exits();
            #[cfg(feature = "dispatch_samples")]
            let physical = s.baseline_jit().unwrap().native_window_returns();
            let step = try_execute_live_osr_loop(s, budget, None).unwrap();
            #[cfg(feature = "dispatch_samples")]
            {
                // The original head, a side exit and the entire chain all
                // cross the outer ABI exactly once.
                let after = s.baseline_jit().unwrap().native_window_returns();
                assert_eq!(after.osr - physical.osr, 1);
                assert_eq!(after.total() - physical.total(), 1);
            }
            assert_eq!(
                step,
                if matches!(expected_pc, 7 | 19) {
                    LiveJitStep::OsrNormal
                } else {
                    LiveJitStep::Deopted
                }
            );
            assert_eq!(s.call_stack.current().unwrap().pc, pc[expected_pc]);
            assert_eq!(s.get_reg(SUM).try_as_f64(), Some(sum));
            assert_eq!(s.global_instruction_count, steps);
            assert_eq!(
                s.baseline_jit().unwrap().joined_osr_exits(),
                joined + u64::from(expected_pc == 19)
            );
            let crossed = matches!(expected_pc, 11 | 14 | 19);
            assert_eq!(
                s.registers.get_generation(u32::from(TEMP.0)),
                before + u32::from(crossed)
            );
            assert_eq!(s.get_reg(TEMP).is_unit(), crossed);
        };
        let full = if limit == 0 { 10 } else { 18 };
        let short = if limit == 0 { 2 } else { 6 };
        check(args[1], 1, first, limit, 19, 8.5, full);
        check(Value::unit(), 1, first, limit, 7, 5.5, short);
        check(args[1], 0, first, limit, 7, 5.5, short);
        check(
            Value::from_i64(0),
            1,
            first,
            limit,
            11,
            5.5,
            if limit == 0 { 6 } else { 10 },
        );
        if limit != 0 {
            // At 17 only the short entry fits. Reserving 18 admits the
            // pair with zero backedge fuel. The next multiple reaches
            // the second backedge after exactly one retirement.
            check(args[1], 1, first, 17, 7, 5.5, 6);
            check(args[1], 1, first, 18, 2, 5.5, 5);
            check(args[1], 1, first, 35, 2, 5.5, 5);
            check(args[1], 1, first, 36, 14, 8.5, 17);
            check(Value::from_i64(0), 1, first, 36, 11, 5.5, 10);
            check(args[1], 1, first, 54, 19, 8.5, 18);
        }
        check(args[1], 1, second, limit, 19, 10.5, full);
    }
}

#[test]
fn skipped_handler_keeps_its_original_pc_only_in_the_vm() {
    let (m, pc) = image(Case::LongArm);
    let mut pending = None;
    assert!(
        verify::verify_resolved_region(&m, ENTRY, &m.typed_facts, true, &mut pending, &mut |_| {
            CalleeResolution::Unavailable
        },)
        .is_err()
    );
    let mut chains = List::new();
    let loops = pending
        .unwrap()
        .verify(&m, &mut chains, &mut |_| CalleeResolution::Unavailable);
    assert_eq!((loops.len(), chains.len()), (2, 1));
    let joined = &chains[0];
    let code = &joined.region;
    let side = code.pc_to_index[&pc[11]];
    assert_eq!(code.instructions.len(), 18);
    assert!(code.instructions[side].deopt_to_tier0);
    assert_eq!(code.instructions[side + 1].pc, pc[16]);
    for address in &pc.as_slice()[12..16] {
        assert!(!code.pc_to_index.contains_key(address));
    }
    for (i, item) in code.instructions.iter().enumerate() {
        assert_eq!(code.pc_to_index[&item.pc], i);
        if let Some((t, addr, back)) = item.branch_target {
            assert_eq!(code.instructions[t].pc, addr);
            assert_eq!(back, t <= i);
        }
    }
    let c = verify::guarded_join::Contract::link(joined, pc[7], pc[18]).unwrap();
    assert_eq!((c.side, c.normal, c.joined_steps), (pc[11], pc[23], 7));
}

#[test]
fn fuel_is_shared_between_backedges_and_written_back_at_the_side_exit() {
    if !host_supports_native_jit() {
        return;
    }
    let (m, pc) = image(Case::Shared);
    let mut cache = JitCache::new(&m, 1);
    for metered in [false, true] {
        cache.select_metering(metered);
        assert!(cache.get_or_compile(&m, ENTRY).is_none());
        let first = cache.get_or_compile_osr_loop(&m, ENTRY, pc[2]).unwrap();
        let pair = first.chain.as_deref().unwrap();
        assert_eq!((first.max_segment_steps, pair.max_segment_steps), (6, 18));
        let mut value = Value::from_f64(3.0).bits();
        let views = [JitArrayView {
            data: &mut value,
            len: 1,
        }];
        for (gate, fuel, status, target, left, steps) in [
            (1, 0, STATUS_FUEL_EXHAUSTED, 2, 0, 5),
            (1, 1, STATUS_FUEL_EXHAUSTED, 14, 0, 17),
            (0, 5, STATUS_DEOPT_TO_TIER0, 11, 4, 10),
            (1, 5, STATUS_DEOPT_TO_TIER0, 19, 3, 18),
        ] {
            let mut storage = EMPTY_WINDOW;
            let buf = register_window(&mut storage, pair.window_words).unwrap();
            buf[usize::from(N.0)] = 1;
            buf[usize::from(GATE.0)] = gate;
            buf[usize::from(SUM.0)] = 2.5f64.to_bits() as i64;
            let mut retired = 0;
            let out = run_native_window(
                pair.entry_ptr,
                buf,
                NativeViews::Fixed(&views),
                fuel,
                &mut retired,
            )
            .unwrap();
            assert_eq!(
                (out.status, out.vbc_pc, out.remaining_fuel),
                (status, pc[target], left)
            );
            assert_eq!(retired, if metered { steps } else { 0 });
        }
    }
}

#[test]
fn guarded_views_validate_the_entire_head_and_recheck_each_loan() {
    use crate::interpreter::dispatch_table::handlers::jit_views::{
        GuardedViews, resolve_guarded_views, resolve_live_view_table,
    };

    let mut vm = InterpreterImage::from_linked(image(Case::Shared).0)
        .unwrap()
        .instantiate(InterpreterConfig {
            cbgr_enabled: true,
            ..Default::default()
        })
        .unwrap();
    let first = vm.alloc_list(&[Value::from_f64(3.0)]).unwrap();
    let second = vm.alloc_list(&[Value::from_f64(5.0); 2]).unwrap();
    let s = &mut vm.state;
    let base = s.call_stack.push_frame(ENTRY, 9, 0, Reg(0)).unwrap();
    assert_eq!(s.registers.push_frame(9), base);
    let params = [0u8, 1].map(|view_idx| VerifiedArrayViewParam {
        param_idx: 3 + u16::from(view_idx),
        view_idx,
        kind: verify::ViewKind::DynamicArray {
            elem: verify::ArrayElemKind::Float,
        },
        writable: false,
    });
    let mut actual = [JitArrayView::default(); 2];
    let check = |s: &InterpreterState, out: &mut [JitArrayView], expected| {
        let mut ordinary = [JitArrayView::default(); 2];
        let valid = resolve_live_view_table(s, base, &params, &mut ordinary);
        assert_eq!(resolve_guarded_views(s, base, &params, out), expected);
        assert_eq!(valid, expected != GuardedViews::Rejected);
        if valid {
            for (a, b) in ordinary.iter().zip(out) {
                assert_eq!((a.data, a.len), (b.data, b.len));
            }
        }
    };
    s.set_reg(Reg(3), first);
    s.set_reg(Reg(4), second);
    check(s, &mut actual, GuardedViews::Joined);
    assert_eq!((actual[0].len, actual[1].len), (1, 2));

    // Losing the join on the first register must not skip the CBGR
    // generation guard of the second. No stale table can be reused.
    s.set_reg(Reg(7), first);
    s.set_reg(Reg(8), second);
    let loan = |s: &InterpreterState, r: u32| {
        Value::cbgr_regref(base + r, s.registers.get_generation(base + r), false)
    };
    s.set_reg(Reg(3), loan(s, 7));
    s.set_reg(Reg(4), loan(s, 8));
    check(s, &mut actual, GuardedViews::HeadOnly);
    s.registers.bump_generation(base + 8);
    check(s, &mut actual, GuardedViews::Rejected);
    s.set_reg(Reg(8), first);
    s.set_reg(Reg(4), loan(s, 8));
    check(s, &mut actual, GuardedViews::HeadOnly);
    s.set_reg(Reg(3), second);
    s.set_reg(Reg(4), first);
    check(s, &mut actual, GuardedViews::Joined);
    assert_eq!((actual[0].len, actual[1].len), (2, 1));
    assert_eq!(
        resolve_guarded_views(s, base, &params, &mut actual[..1]),
        GuardedViews::Rejected
    );
}

#[test]
fn guarded_side_exit_revalidates_the_new_owner_at_the_tail() {
    if !host_supports_native_jit() {
        return;
    }
    let (m, pc) = image(Case::Shared);
    for budget in [0, 128] {
        let mut vm = InterpreterImage::from_linked(m.clone())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                max_instructions: budget,
                timeout_ms: 0,
                count_instructions: false,
                cbgr_enabled: true,
                ..Default::default()
            })
            .unwrap();
        let first = vm.alloc_list(&[Value::from_f64(3.0)]).unwrap();
        let second = vm.alloc_list(&[Value::from_f64(7.0)]).unwrap();
        let args = [
            Value::from_i64(1),
            Value::from_i64(0),
            Value::from_f64(2.5),
            first,
        ];
        vm.execute_function_with_args(ENTRY, &args).unwrap();
        let s = &mut vm.state;
        let base = s.call_stack.push_frame(ENTRY, 9, 0, Reg(0)).unwrap();
        assert_eq!(s.registers.push_frame(9), base);
        s.call_stack.current_mut().unwrap().parameter_convention_checked = true;
        s.set_pc(pc[2]);
        s.set_reg(N, args[0]);
        s.set_reg(SUM, args[2]);
        s.set_reg(IDX, Value::from_i64(0));
        s.global_instruction_count = 1;
        let joined = s.baseline_jit().unwrap().joined_osr_exits();
        let at = |s: &mut InterpreterState, index: usize| {
            assert_eq!(s.pc(), pc[index]);
            try_execute_live_osr_loop(s, budget, None).unwrap()
        };
        // A valid loan is sufficient for the short head only. It must
        // fall through before the private drop, even on the taken path.
        s.set_reg(Reg(8), first);
        let loan = Value::cbgr_regref(base + 8, s.registers.get_generation(base + 8), false);
        s.set_reg(CELLS, loan);
        s.set_reg(GATE, Value::from_i64(1));
        let old = s.registers.get_generation(base + u32::from(TEMP.0));
        assert!(matches!(at(s, 2), LiveJitStep::OsrNormal));
        assert_eq!(s.call_stack.current().unwrap().pc, pc[7]);
        assert_eq!(s.get_reg(SUM).try_as_f64(), Some(5.5));
        assert_eq!(s.global_instruction_count, if budget == 0 { 2 } else { 6 });
        assert_eq!(s.registers.get_generation(base + u32::from(TEMP.0)), old);

        s.set_pc(pc[2]);
        s.set_reg(SUM, args[2]);
        s.set_reg(GATE, args[1]);
        s.set_reg(CELLS, first);
        s.set_reg(IDX, Value::from_i64(0));
        s.global_instruction_count = 1;
        assert!(matches!(at(s, 2), LiveJitStep::Deopted));
        assert_eq!(s.call_stack.current().unwrap().pc, pc[11]);
        assert_eq!(
            s.registers.get_generation(base + u32::from(TEMP.0)),
            old + 1
        );
        assert_eq!(s.get_reg(SUM).try_as_f64(), Some(5.5));
        let head = if budget == 0 { 6 } else { 10 };
        assert_eq!(s.global_instruction_count, head);

        // Model the three interpreted operations on the side arm, then
        // dispatch a fresh tail entry through a different register owner.
        s.set_reg(SUM, Value::from_f64(-5.5));
        s.set_reg(IDX, Value::from_i64(0));
        s.set_reg(Reg(8), second);
        let generation = s.registers.get_generation(base + 8);
        s.set_reg(CELLS, Value::cbgr_regref(base + 8, generation, false));
        s.registers.bump_generation(base + 8);
        s.set_pc(pc[14]);
        s.global_instruction_count = head + 4;
        assert!(matches!(at(s, 14), LiveJitStep::Skipped));
        assert_eq!(s.call_stack.current().unwrap().pc, pc[14]);
        assert_eq!(s.global_instruction_count, head + 4);
        assert_eq!(s.get_reg(SUM).try_as_f64(), Some(-5.5));

        s.set_reg(CELLS, second);
        assert!(matches!(at(s, 14), LiveJitStep::OsrNormal));
        assert_eq!(s.call_stack.current().unwrap().pc, pc[19]);
        assert_eq!(s.get_reg(SUM).try_as_f64(), Some(1.5));
        assert_eq!(
            s.global_instruction_count,
            head + 3 + if budget == 0 { 2 } else { 6 }
        );
        assert_eq!(s.baseline_jit().unwrap().joined_osr_exits(), joined);
    }
}
