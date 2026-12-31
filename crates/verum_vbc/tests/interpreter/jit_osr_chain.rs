//! Native-only OSR aggregation must not remove any original entry or exit.
use super::*;
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{CompareOp, Instruction as I, UnaryIntOp},
    interpreter::{InterpreterConfig, InterpreterImage},
    module::{FunctionDescriptor, ParamDescriptor},
    types::{TypeId, TypeRef},
};

const ENTRY: FunctionId = FunctionId(0);
const LIMIT: Reg = Reg(0);
const ACC: Reg = Reg(1);
const INDEX: Reg = Reg(2);

#[derive(Clone, Copy, Debug)]
enum Case {
    Straight,
    Alternate,
    Handler,
    Barrier,
    GapAccess,
    GapBranch,
    AddressTaken,
    AddressedLimit,
    AddressedBridge,
    IndependentBorrow,
    MethodReceiver,
    ContextReceiver,
    MoveView,
    InvalidHandler,
    LaterView,
    WrongType,
    ExtraInput,
    ArrayFault(usize),
    MoreViews { call: bool },
    Repeated,
}

fn image(case: Case) -> Arc<VbcModule> {
    let mut m = VbcModule::new("osr_chain".into());
    let mut f = FunctionDescriptor::new(m.intern_string("three_loops"));
    f.id = ENTRY;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.register_count = 7;
    for name in ["limit", "seed"] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    }
    let extended = matches!(case, Case::MoreViews { .. } | Case::Repeated);
    let calls = matches!(case, Case::MoreViews { call: true } | Case::Repeated);
    if extended || matches!(case, Case::ArrayFault(_) | Case::LaterView | Case::MoveView) {
        for name in ["index", "scratch", "value", "cells"] {
            f.params.push(ParamDescriptor {
                name: m.intern_string(name),
                type_ref: TypeRef::Concrete(if name == "cells" {
                    TypeId::LIST
                } else {
                    TypeId::INT
                }),
                ..Default::default()
            });
        }
    }
    if extended {
        f.register_count = 8;
        f.params.push(ParamDescriptor {
            name: m.intern_string("later"),
            type_ref: TypeRef::Concrete(TypeId::LIST),
            ..Default::default()
        });
    }
    let mut code = List::from_iter([
        I::NewList {
            dst: if extended { Reg(7) } else { Reg(6) },
            capacity_hint: 0,
        },
        I::LoadI {
            dst: INDEX,
            value: 0,
        },
        I::LoadI {
            dst: Reg(3),
            value: 2,
        },
        I::Nop,
    ]);
    for phase in 0..3 {
        if phase > 0 {
            if matches!(case, Case::AddressedBridge) {
                code.push(I::LoadI {
                    dst: Reg(3),
                    value: 7,
                });
            }
            if matches!(case, Case::MoveView) {
                code.push(I::Mov {
                    dst: Reg(4),
                    src: Reg(5),
                });
            }
            if matches!(case, Case::GapAccess) {
                code.push(I::GetE {
                    dst: Reg(4),
                    arr: Reg(6),
                    idx: INDEX,
                });
            }
            if matches!(case, Case::GapBranch) {
                code.push(I::Jmp { offset: 1 });
            }
            if matches!(case, Case::Barrier) {
                code.push(I::NewList {
                    dst: Reg(4),
                    capacity_hint: 0,
                });
            }
            if matches!(case, Case::ArrayFault(which) if phase == which) {
                code.push(I::LoadI {
                    dst: LIMIT,
                    value: 2,
                });
            }
            code.push(match case {
                Case::WrongType if phase == 1 => I::LoadF {
                    dst: INDEX,
                    value: 1.0,
                },
                Case::ExtraInput if phase == 1 => I::UnaryI {
                    op: UnaryIntOp::Inc,
                    dst: INDEX,
                    src: Reg(3),
                },
                _ => I::LoadI {
                    dst: INDEX,
                    value: 0,
                },
            });
        }
        if phase == 1 {
            let offset = code.len() as i32 - 3;
            code[3] = match case {
                Case::AddressTaken => I::Ref {
                    dst: Reg(4),
                    src: ACC,
                },
                Case::AddressedLimit => I::Ref {
                    dst: Reg(4),
                    src: LIMIT,
                },
                Case::AddressedBridge | Case::IndependentBorrow => I::Ref {
                    dst: Reg(4),
                    src: Reg(3),
                },
                Case::MethodReceiver => I::CallM {
                    dst: Reg(4),
                    receiver: ACC,
                    method_id: m.intern_string("observe").0,
                    args: crate::instruction::RegRange::new(Reg(0), 0),
                },
                Case::ContextReceiver => I::CallContextMethod {
                    dst: Reg(4),
                    receiver: ACC,
                    ctx_type: m.intern_string("Observer").0,
                    member: 0,
                    args: crate::instruction::RegRange::new(Reg(0), 0),
                },
                Case::Alternate => I::JmpCmp {
                    op: CompareOp::Lt,
                    a: LIMIT,
                    b: ACC,
                    offset,
                },
                Case::Handler => I::TryBegin {
                    handler_offset: offset,
                },
                _ => I::Nop,
            };
        }
        let array = extended
            || matches!(case, Case::ArrayFault(_) | Case::MoveView)
            || (phase > 0 && matches!(case, Case::LaterView));
        let repeated = phase == 0 && matches!(case, Case::Repeated);
        let body = if repeated {
            9
        } else if array {
            6
        } else {
            4
        };
        code.push(I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: LIMIT,
            offset: body,
        });
        if array {
            let arr = if extended && phase > 0 { Reg(6) } else { Reg(5) };
            let call = calls && phase == 0;
            let src = if call { Reg(3) } else { Reg(4) };
            code.push(I::GetE {
                dst: src,
                arr,
                idx: INDEX,
            });
            code.push(if call {
                I::Call {
                    dst: Reg(4),
                    func_id: 1,
                    args: crate::instruction::RegRange::new(src, 1),
                }
            } else {
                I::UnaryI {
                    op: UnaryIntOp::Inc,
                    dst: Reg(4),
                    src,
                }
            });
            if repeated {
                // Skip only the middle site. A native backedge survives its refusal.
                code.push(I::JmpCmp {
                    op: CompareOp::Ne,
                    a: src,
                    b: INDEX,
                    offset: 2,
                });
                for (input, dst) in [(src, Reg(4)), (Reg(4), src)] {
                    code.push(I::Call {
                        dst,
                        func_id: 1,
                        args: crate::instruction::RegRange::new(input, 1),
                    });
                }
            }
            code.push(I::SetE {
                arr,
                idx: INDEX,
                value: Reg(4),
            });
        } else {
            code.push(I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: ACC,
                src: ACC,
            });
        }
        code.push(I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: INDEX,
            src: INDEX,
        });
        code.push(I::Jmp { offset: 1 - body });
    }
    if matches!(case, Case::IndependentBorrow) {
        // The borrowed value is still observable after the joined loops.
        code.push(I::Deref {
            dst: Reg(5),
            ref_reg: Reg(4),
        });
        code.push(I::BinaryI {
            op: crate::instruction::BinaryIntOp::Add,
            dst: ACC,
            a: ACC,
            b: Reg(5),
        });
    }
    code.push(I::Ret { value: ACC });
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    if matches!(case, Case::InvalidHandler) {
        // Append a real, decodable handler with a target beyond this function.
        // The displacement is already in bytes. Do not give it to fixup.
        crate::bytecode::encode_instruction(
            &I::TryBegin {
                handler_offset: 1024,
            },
            &mut m.bytecode,
        );
        f.bytecode_length = m.bytecode.len() as u32;
    }
    m.add_function(f);
    m.header.function_table_count = 1;
    if calls {
        let mut child = FunctionDescriptor::new(m.intern_string("increment"));
        child.id = FunctionId(1);
        child.register_count = 2;
        child.params.push(ParamDescriptor {
            name: m.intern_string("input"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        child.return_type = TypeRef::Concrete(TypeId::INT);
        child.bytecode_offset = m.bytecode.len() as u32;
        child.bytecode_length = encode_instructions_with_fixup(
            &[
                I::UnaryI {
                    op: UnaryIntOp::Inc,
                    dst: Reg(1),
                    src: Reg(0),
                },
                I::Ret { value: Reg(1) },
            ],
            &mut m.bytecode,
        ) as u32;
        m.add_function(child);
        m.header.function_table_count = 2;
    }
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    Arc::new(m)
}

#[test]
fn unavailable_middle_call_keeps_its_own_cold_pc_and_the_next_link() {
    if !host_supports_native_jit() {
        return;
    }
    let m = image(Case::Repeated);
    let mut cursor = 0;
    let mut pcs = List::new();
    while cursor < m.get_function(ENTRY).unwrap().bytecode_length as usize {
        let pc = cursor as u32;
        if let I::Call { func_id: 1, .. } =
            crate::bytecode::decode_instruction(&m.bytecode, &mut cursor).unwrap()
        {
            pcs.push(pc);
        }
    }
    assert_eq!(pcs.len(), 3);
    for cold in [false, true] {
        let mut cache = JitCache::new(&m, 2);
        let mut seen = 0;
        let parts = verify::verify_osr_loop_regions_with_callees(
            &m,
            ENTRY,
            &m.typed_facts,
            &mut |id| {
                assert_eq!(id, FunctionId(1));
                seen += 1;
                if cold && seen == 2 {
                    CalleeResolution::Unavailable
                } else {
                    cache.compile_callee(&m, id, 1)
                }
            },
        );
        assert_eq!(seen, 3, "resolution must run separately at every site");
        assert_eq!(parts.len(), 3);
        let osr = &parts[0];
        let region = &osr.region;
        for (i, pc) in pcs.iter().enumerate() {
            let op = &region.instructions[region.pc_to_index[pc]];
            assert_eq!(op.pc, *pc);
            assert_eq!(op.deopt_to_tier0, cold && i == 1);
            assert_eq!(op.native_callee.is_none(), cold && i == 1);
        }
        let first = &region.instructions[region.pc_to_index[&pcs[0]]];
        let last = &region.instructions[region.pc_to_index[&pcs[2]]];
        assert!(std::ptr::eq(
            first.native_callee.as_deref().unwrap(),
            last.native_callee.as_deref().unwrap(),
        ));
        if cold {
            let code = emit_host_region(region, false).unwrap();
            let map = OsrResumes::compile(&mut osr.clone(), &code.deopt_pcs).unwrap();
            let writes = map.at(pcs[1]).expect("missing cold Call resume");
            assert!(writes.contains(&OsrWrite::Int(INDEX)));
            assert!(writes.contains(&OsrWrite::Int(Reg(3))));
        }
    }
}

#[test]
fn only_a_closed_reverified_graph_can_have_a_chain() {
    for case in [
        Case::Straight,
        Case::Alternate,
        Case::Handler,
        Case::Barrier,
        Case::GapBranch,
        Case::GapAccess,
        Case::AddressTaken,
        Case::AddressedLimit,
        Case::AddressedBridge,
        Case::IndependentBorrow,
        Case::MethodReceiver,
        Case::ContextReceiver,
        Case::MoveView,
        Case::InvalidHandler,
        Case::LaterView,
        Case::WrongType,
        Case::ExtraInput,
    ] {
        let m = image(case);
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
        let singles = pending
            .unwrap()
            .verify(&m, &mut chains, &mut |_| CalleeResolution::Unavailable);
        let public = verify::verify_osr_loop_regions(&m, ENTRY, &m.typed_facts);
        assert_eq!(public.len(), 3, "{case:?}");
        assert!(
            public
                .iter()
                .map(|l| l.entry_pc)
                .eq(singles.iter().map(|l| l.entry_pc))
        );
        assert_eq!(
            chains.len(),
            usize::from(matches!(case, Case::Straight | Case::IndependentBorrow)),
            "{case:?}"
        );
        if let Some(chain) = chains.first() {
            assert_eq!(chain.entry_pc, singles[0].entry_pc);
            assert_eq!(chain.exit_pcs, singles[2].exit_pcs);
            assert_eq!(
                chain
                    .region
                    .instructions
                    .iter()
                    .filter(|op| op.deopt_to_tier0)
                    .count(),
                1
            );
        }
    }
}

#[test]
fn three_loops_share_one_live_native_exit_across_repeated_calls() {
    check_three_loops(Case::Straight, 0);
}

#[test]
fn a_borrow_live_across_the_chain_does_not_split_unrelated_loops() {
    check_three_loops(Case::IndependentBorrow, 2);
}

fn check_three_loops(case: Case, after: i64) {
    for jit_policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = InterpreterImage::from_linked(image(case))
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy,
                timeout_ms: 0,
                max_instructions: 0,
                count_instructions: false,
                ..Default::default()
            })
            .unwrap();
        for (n, seed) in [(4, -7), (0, 91), (1, 3), (17, 0)] {
            let before = vm.state.baseline_jit().map(JitCache::live_frame_exits);
            let result = vm
                .execute_function_with_args(ENTRY, &[n, seed].map(Value::from_i64))
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(seed + 3 * n + after));
            if host_supports_native_jit() && jit_policy == JitPolicy::AllowNative && n > 1 {
                let after = vm.state.baseline_jit().unwrap().live_frame_exits();
                assert_eq!(after.returned, before.unwrap().returned + 1);
            }
        }
    }
}

#[test]
fn each_backedge_retains_its_own_fuel_resume_pc_and_live_state() {
    if !host_supports_native_jit() {
        return;
    }
    let m = image(Case::Straight);
    let loops = verify::verify_osr_loop_regions(&m, ENTRY, &m.typed_facts);
    let mut cache = JitCache::new(&m, 1);
    for metered in [false, true] {
        cache.select_metering(metered);
        assert!(cache.get_or_compile(&m, ENTRY).is_none());
        let first = cache
            .get_or_compile_osr_loop(&m, ENTRY, loops[0].entry_pc)
            .unwrap();
        assert_eq!(first.exit_pcs, loops[0].exit_pcs);
        let chain = first.chain.as_deref().unwrap();
        let bound = chain.max_segment_steps;
        assert!(bound > first.max_segment_steps);
        assert!(std::ptr::eq(
            first.for_budget(Some(bound - 1), 0, |p| chain_views_disjoint(p, &[])),
            first
        ));
        assert!(std::ptr::eq(first.for_budget(Some(bound), 0, |p| chain_views_disjoint(p, &[])), chain));
        let edge = u64::MAX - bound * (NATIVE_FUEL + 1);
        assert!(std::ptr::eq(first.for_budget(None, edge, |p| chain_views_disjoint(p, &[])), first));
        assert!(std::ptr::eq(first.for_budget(None, edge - 1, |p| chain_views_disjoint(p, &[])), chain));
        let run = |fuel, retired: &mut u64| {
            execute_native_entry(
                chain.entry_ptr,
                3,
                chain.register_count,
                &[2, 11, 0],
                &[],
                fuel,
                retired,
            )
            .unwrap()
        };
        for (phase, single) in loops.iter().enumerate() {
            let mut retired = 0;
            let NativeExit::FuelExhausted { vbc_pc, regs } = run(2 * phase as u64, &mut retired)
            else {
                panic!("missing fuel stop")
            };
            assert_eq!(vbc_pc, single.entry_pc);
            assert_eq!((regs[1], regs[2]), (12 + 2 * phase as i64, 1));
            if metered {
                assert_eq!(retired, 4 + 10 * phase as u64);
            }
        }
        let mut retired = 0;
        let NativeExit::DeoptToTier0 { vbc_pc, regs, .. } = run(6, &mut retired) else {
            panic!("missing clean exit")
        };
        assert_eq!(vbc_pc, loops[2].exit_pcs[0]);
        assert_eq!(regs[1], 17);
        if metered {
            assert_eq!(retired, 29);
        }
        for single in &loops {
            assert!(cache.may_have_osr_at(&m, ENTRY, single.entry_pc));
        }
    }
}

#[test]
fn a_later_bound_failure_preserves_earlier_writes_once() {
    if !host_supports_native_jit() {
        return;
    }
    for phase in [1, 2] {
        let m = image(Case::ArrayFault(phase));
        let loops = verify::verify_osr_loop_regions(&m, ENTRY, &m.typed_facts);
        assert_eq!(loops.len(), 3);
        let mut cache = JitCache::new(&m, 1);
        assert!(cache.get_or_compile(&m, ENTRY).is_none());
        let first = cache
            .get_or_compile_osr_loop(&m, ENTRY, loops[0].entry_pc)
            .unwrap();
        assert_eq!(first.exit_pcs, loops[0].exit_pcs);
        let chain = first.chain.as_deref().unwrap();
        assert_eq!(chain.exit_pcs, loops[2].exit_pcs);
        assert_eq!(chain.view_params.len(), 1);
        let mut slot = Value::from_i64(10).bits();
        let views = [JitArrayView {
            data: &mut slot,
            len: 1,
        }];
        let NativeExit::DeoptToTier0 { vbc_pc, regs, .. } = execute_native_entry(
            chain.entry_ptr,
            3,
            chain.register_count,
            &[1, 0, 0],
            &views,
            99,
            &mut 0,
        )
        .unwrap() else {
            panic!("missing guard")
        };
        assert_eq!(vbc_pc, loops[phase].region.instructions[1].pc);
        assert_eq!(regs[2], 1);
        assert_eq!(slot, Value::from_i64(11 + phase as i64).bits());
    }
}

#[test]
fn partial_aliases_require_the_standalone_path_if_writable() {
    let mut params = [0u8, 1].map(|view_idx| VerifiedArrayViewParam {
        param_idx: u16::from(view_idx),
        view_idx,
        kind: verify::ViewKind::DynamicArray {
            elem: verify::ArrayElemKind::Int,
        },
        writable: false,
    });
    let mut slots = [0u64; 3];
    let data = slots.as_mut_ptr();
    let mut views = [
        JitArrayView { data, len: 2 },
        JitArrayView {
            data: data.wrapping_add(1),
            len: 1,
        },
    ];
    assert!(chain_views_disjoint(&params, &views));
    params[0].writable = true;
    assert!(!chain_views_disjoint(&params, &views));
    views[1].data = data.wrapping_add(2);
    assert!(chain_views_disjoint(&params, &views));
    views[1].len = u64::MAX;
    assert!(!chain_views_disjoint(&params, &views));
    assert!(!chain_views_disjoint(&params, &views[..1]));
    params[1].view_idx = 7;
    assert!(!chain_views_disjoint(&params, &views));
}

#[test]
fn exact_empty_and_store_cutoffs_match_tier_zero() {
    let check = |n: i64, limit: u64, initial: u64| {
        let run = |jit_policy| {
            let mut vm = InterpreterImage::from_linked(image(Case::ArrayFault(usize::MAX)))
                .unwrap()
                .instantiate(InterpreterConfig {
                    jit_policy,
                    timeout_ms: 0,
                    max_instructions: limit,
                    count_instructions: false,
                    ..Default::default()
                })
                .unwrap();
            let cells = vm.alloc_list(&[Value::from_i64(10)]).unwrap();
            let mut args = [n, 73, 0, 0, 0, 0].map(Value::from_i64);
            args[5] = cells;
            vm.state.global_instruction_count = initial;
            let result = vm.execute_function_with_args(ENTRY, &args);
            let outcome = match result {
                Ok(v) => Ok(v.try_as_i64().unwrap()),
                Err(InterpreterError::InstructionLimitExceeded { count, limit }) => {
                    Err((count, limit))
                }
                other => panic!("unexpected outcome {other:?}"),
            };
            if host_supports_native_jit() && jit_policy == JitPolicy::AllowNative && limit >= 27 {
                // The chain fits with zero fuel. Its first taken backedge
                // must return to dispatch, so fallback alone cannot pass.
                assert!(
                    vm.state
                        .baseline_jit()
                        .unwrap()
                        .live_frame_exits()
                        .deoptimized
                        > 0
                );
            }
            let pc = vm.state.call_stack.current().map(|frame| frame.pc);
            let saved = vm.state.list_elements(cells).unwrap()[0]
                .try_as_i64()
                .unwrap();
            (outcome, vm.state.global_instruction_count, pc, saved)
        };
        let oracle = run(JitPolicy::Disabled);
        assert_eq!(
            run(JitPolicy::AllowNative),
            oracle,
            "n={n} limit={limit} initial={initial}"
        );
        oracle
    };
    // Four setup instructions, three loops (6*n+1 each), two resets and Ret.
    for (n, cost) in [(0, 10u64), (1, 28)] {
        for budget in [cost - 1, cost, cost + 1] {
            let (outcome, count, _, value) = check(n, budget, 0);
            assert_eq!(count, cost);
            assert_eq!(
                outcome,
                if budget < cost {
                    Err((cost, budget))
                } else {
                    Ok(73)
                }
            );
            assert_eq!(value, 10 + 3 * n);
        }
    }
    // The first SetE is step 8. Compare finite cutoffs and checked_add
    // overflow with unlimited configuration before and after that store.
    for budget in [7, 8, 9] {
        let (outcome, count, pc, saved) = check(1, budget, 0);
        assert_eq!(outcome, Err((budget + 1, budget)));
        assert_eq!(count, budget + 1);
        assert!(pc.is_some());
        assert_eq!(saved, if budget == 7 { 10 } else { 11 });
        let (outcome, count, stopped, cells) = check(1, 0, u64::MAX - budget);
        assert_eq!(outcome, Err((u64::MAX, u64::MAX)));
        assert_eq!(count, u64::MAX);
        assert_eq!((stopped, cells), (pc, saved));
    }
}

#[test]
fn emission_failures_cannot_replace_original_entries() {
    let m = image(Case::Straight);
    let mut pending = None;
    let _ =
        verify::verify_resolved_region(&m, ENTRY, &m.typed_facts, true, &mut pending, &mut |_| {
            CalleeResolution::Unavailable
        });
    let mut chains = List::new();
    let singles = pending
        .unwrap()
        .verify(&m, &mut chains, &mut |_| CalleeResolution::Unavailable);
    assert_eq!((singles.len(), chains.len()), (3, 1));
    let mut attempts = 0;
    let failed = CompiledOsrLoop::install_group(singles.clone(), chains.clone(), |_| {
        attempts += 1;
        None
    });
    assert!(failed.is_empty());
    assert_eq!(attempts, 3);
    if !host_supports_native_jit() {
        return;
    }
    for reject in 0..=3 {
        let mut arena = ExecCodeArena::new();
        let mut attempts = 0;
        let entries = CompiledOsrLoop::install_group(singles.clone(), chains.clone(), |osr| {
            attempts += 1;
            if attempts - 1 == reject {
                return None;
            }
            JitCache::emit_osr_loop(&mut arena, osr, false, &m, &[])
        });
        assert_eq!(attempts, if reject == 3 { 4 } else { 3 });
        assert_eq!(entries.len(), if reject == 3 { 3 } else { 2 });
        for (i, osr) in singles.iter().enumerate() {
            let entry = entries.iter().find(|l| l.entry_pc == osr.entry_pc);
            if i == reject {
                assert!(entry.is_none());
            } else {
                let short = entry.unwrap();
                assert!(short.chain.is_none());
                assert_eq!(short.exit_pcs, osr.exit_pcs);
                assert_eq!(short.live_in_scalars, osr.live_in_scalars);
            }
        }
    }
}

#[test]
fn scalar_head_and_later_view_recheck_aliases_on_every_entry() {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = InterpreterImage::from_linked(image(Case::MoreViews { call: true }))
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy: policy,
                timeout_ms: 0,
                max_instructions: 0,
                count_instructions: false,
                ..Default::default()
            })
            .unwrap();
        let left = vm.alloc_list(&[Value::from_i64(10); 3]).unwrap();
        let right = vm.alloc_list(&[Value::from_i64(20); 3]).unwrap();
        for (alias, expected_left, expected_right) in [(false, 11, 22), (true, 14, 22), (false, 15, 24)] {
            let mut args = [3, 7, 0, 0, 0, 0, 0].map(Value::from_i64);
            args[5] = left;
            args[6] = if alias { left } else { right };
            let before = vm.state.baseline_jit().map(JitCache::live_frame_exits);
            let result = vm.execute_function_with_args(ENTRY, &args).unwrap();
            assert_eq!(result.try_as_i64(), Some(7));
            for (cells, value) in [(left, expected_left), (right, expected_right)] {
                let elements = vm.state.list_elements(cells).unwrap();
                assert_eq!(elements.len(), 3);
                assert!(elements.iter().all(|v| v.try_as_i64() == Some(value)));
            }
            if host_supports_native_jit() && policy == JitPolicy::AllowNative {
                let after = vm.state.baseline_jit().unwrap().live_frame_exits();
                let before = before.unwrap();
                assert_eq!(after.returned - before.returned, if alias { 3 } else { 1 });
                assert_eq!(after.deoptimized, before.deoptimized);
            }
        }
    }
}

#[test]
fn a_wide_native_child_uses_its_own_window_inside_a_compact_chain() {
    if !host_supports_native_jit() {
        return;
    }
    let mut module = (*image(Case::MoreViews { call: true })).clone();
    for id in [ENTRY, FunctionId(1)] {
        module.get_function_mut(id).unwrap().register_count = verify::MAX_JIT_REGISTERS;
    }
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let mut vm = InterpreterImage::from_linked(Arc::new(module))
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            timeout_ms: 0,
            max_instructions: 0,
            count_instructions: false,
            ..Default::default()
        })
        .unwrap();
    let left = vm.alloc_list(&[Value::from_i64(10); 3]).unwrap();
    let right = vm.alloc_list(&[Value::from_i64(20); 3]).unwrap();
    let mut args = [3, 7, 0, 0, 0, 0, 0].map(Value::from_i64);
    args[5] = left;
    args[6] = right;
    for i in 1..=2 {
        let before = vm.state.baseline_jit().unwrap().live_frame_exits();
        let result = vm.execute_function_with_args(ENTRY, &args).unwrap();
        assert_eq!(result.try_as_i64(), Some(7));
        for (cells, value) in [(left, 10 + i), (right, 20 + 2 * i)] {
            let elements = vm.state.list_elements(cells).unwrap();
            assert_eq!(elements.len(), 3);
            assert!(elements.iter().all(|v| v.try_as_i64() == Some(value)));
        }
        let cache = vm.state.baseline_jit().unwrap();
        let JitSlot::Compiled(child) = &cache.slots[1] else {
            panic!("expected a native child");
        };
        assert!(child.fast_entry_ptr().is_none());
        let JitSlot::Loops(group) = cache.slots[ENTRY.0 as usize] else {
            panic!("expected an installed OSR group");
        };
        let head = &cache.loop_groups[group][0];
        let chain = head.chain.as_deref().unwrap();
        assert_eq!(chain.register_count, verify::MAX_JIT_REGISTERS);
        assert_eq!(chain.nested_registers, u32::from(verify::MAX_JIT_REGISTERS));
        assert_eq!((head.window_words, chain.window_words), (6, 7));
        assert_eq!(cache.live_frame_exits().returned - before.returned, 1);
        assert_eq!(cache.live_frame_exits().deoptimized, before.deoptimized);
    }
}

#[test]
fn missing_tail_keeps_original_entry_and_metering_cannot_reuse_native_child() {
    if !host_supports_native_jit() {
        return;
    }
    // Both images have the same prefix up to the first loop header.
    let scalar = image(Case::MoreViews { call: false });
    let pc = verify::verify_osr_loop_regions(&scalar, ENTRY, &scalar.typed_facts)[0].entry_pc;
    let m = image(Case::MoreViews { call: true });
    let mut cache = JitCache::new(&m, 2);
    for metered in [false, true, false] {
        cache.select_metering(metered);
        assert!(cache.get_or_compile(&m, ENTRY).is_none());
        let entry = cache.get_or_compile_osr_loop(&m, ENTRY, pc);
        if metered {
            // Unavailable child blocks every path to the first backedge.
            assert!(entry.is_none());
            continue;
        }
        let first = entry.unwrap();
        let chain = first.chain.as_deref().unwrap();
        assert_eq!((first.view_params.len(), chain.view_params.len()), (1, 2));
        assert!(first.nested_frames > 0);
        assert_eq!(first.nested_frames, chain.nested_frames);
        // Only the head contains a native call. Joining a call-free
        // successor cannot increase the register demand of that call.
        assert_eq!((first.nested_registers, chain.nested_registers), (2, 2));
        let mut slots = [0_u64; 2];
        let views = slots.each_mut().map(|slot| JitArrayView { data: slot, len: 1 });
        assert!(std::ptr::eq(first.for_budget(None, 0, |p| chain_views_disjoint(p, &views[..1])), first));
        assert!(std::ptr::eq(first.for_budget(None, 0, |p| chain_views_disjoint(p, &views)), chain));
        let JitSlot::Loops(group) = cache.slots[ENTRY.0 as usize] else {
            panic!("expected independent OSR entries");
        };
        let entries = &cache.loop_groups[group];
        assert!(entries.len() > 1);
        assert!(entries.iter().skip(1).all(|e| e.nested_registers == 0));
    }
}

#[test]
fn osr_chain_rechecks_descriptor_as_backing_in_both_view_orders() {
    use crate::interpreter::dispatch_table::handlers::jit_views::{
        chain_owners_disjoint, resolve_live_view_table,
    };

    let mut vm = InterpreterImage::from_linked(image(Case::MoreViews { call: false }))
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let a = vm.alloc_list(&[Value::from_i64(17); 2]).unwrap();
    let separate = vm.alloc_list(&[Value::from_i64(23); 2]).unwrap();
    // B's two Int cells are A's length and capacity. Both individual views
    // resolve and their element ranges are disjoint. A store through B would
    // invalidate A's descriptor before the next use of A in the chain.
    let fields = [Value::from_i64(2), Value::from_i64(2), a];
    let b = vm
        .state
        .heap
        .alloc_with_init(TypeId::LIST, std::mem::size_of_val(&fields), |bytes| {
            for (word, value) in bytes
                .chunks_exact_mut(std::mem::size_of::<Value>())
                .zip(fields)
            {
                word.copy_from_slice(&value.to_bits().to_ne_bytes());
            }
        })
        .unwrap();
    let overlap = Value::from_ptr(b.as_ptr());
    let descriptor = a
        .as_ptr::<u8>()
        .wrapping_add(verum_common::layout::OBJECT_HEADER_SIZE as usize)
        .cast::<u64>();
    let state = &mut vm.state;
    state.call_stack.push_frame(ENTRY, 8, 0, Reg(0)).unwrap();
    state.registers.push_frame(8);
    let base = state.call_stack.push_frame(ENTRY, 8, 0, Reg(0)).unwrap();
    assert_eq!(state.registers.push_frame(8), base);
    assert_ne!(base, 0);

    // Change the registration order independently of the physical registers.
    // Re-enter the same frame with disjoint, overlapping, then disjoint owners.
    for registers in [[5u16, 6], [6, 5]] {
        for a_slot in [0usize, 1] {
            let b_slot = 1 - a_slot;
            for a_write in [false, true] {
                for b_write in [false, true] {
                    let params = [0u8, 1].map(|view_idx| VerifiedArrayViewParam {
                        param_idx: registers[usize::from(view_idx)],
                        view_idx,
                        kind: verify::ViewKind::DynamicArray {
                            elem: verify::ArrayElemKind::Int,
                        },
                        writable: if usize::from(view_idx) == a_slot {
                            a_write
                        } else {
                            b_write
                        },
                    });
                    state.registers.set(base, Reg(registers[a_slot]), a);
                    let mut views = [JitArrayView::default(); 2];
                    for (peer, conflict) in [(separate, false), (overlap, true), (separate, false)]
                    {
                        state.registers.set(base, Reg(registers[b_slot]), peer);
                        assert!(resolve_live_view_table(state, base, &params, &mut views));
                        assert_eq!(views.map(|v| v.len), [2, 2]);
                        assert_eq!(views[b_slot].data == descriptor, conflict);
                        assert!(chain_views_disjoint(&params, &views));
                        assert_eq!(
                            chain_owners_disjoint(state, base, &params, &views),
                            !(conflict && b_write),
                            "registers={registers:?} A={a_slot} write=({a_write},{b_write}) overlap={conflict}"
                        );
                    }
                }
            }
        }
    }
}
