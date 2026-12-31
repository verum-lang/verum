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
    MoveView,
    InvalidHandler,
    LaterView,
    WrongType,
    ExtraInput,
    ArrayFault(usize),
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
    if matches!(case, Case::ArrayFault(_) | Case::LaterView | Case::MoveView) {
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
    let mut code = List::from_iter([
        I::NewList {
            dst: Reg(6),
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
        let array = matches!(case, Case::ArrayFault(_) | Case::MoveView)
            || (phase > 0 && matches!(case, Case::LaterView));
        let body = if array { 6 } else { 4 };
        code.push(I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: LIMIT,
            offset: body,
        });
        if array {
            code.push(I::GetE {
                dst: Reg(4),
                arr: Reg(5),
                idx: INDEX,
            });
            code.push(I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(4),
                src: Reg(4),
            });
            code.push(I::SetE {
                arr: Reg(5),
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
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    Arc::new(m)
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
            usize::from(matches!(case, Case::Straight)),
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
    for jit_policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = InterpreterImage::from_linked(image(Case::Straight))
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
            assert_eq!(result.try_as_i64(), Some(seed + 3 * n));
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
            first.for_budget(Some(bound - 1), 0, &[]),
            first
        ));
        assert!(std::ptr::eq(first.for_budget(Some(bound), 0, &[]), chain));
        let edge = u64::MAX - bound * (NATIVE_FUEL + 1);
        assert!(std::ptr::eq(first.for_budget(None, edge, &[]), first));
        assert!(std::ptr::eq(first.for_budget(None, edge - 1, &[]), chain));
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
            JitCache::emit_osr_loop(&mut arena, osr, false, 0)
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
