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
    LaterCall,
    TwoCalls,
    Fill(usize),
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
    let call_phases: &[usize] = match case {
        Case::MoreViews { call: true } | Case::Repeated => &[0],
        Case::LaterCall => &[1],
        Case::TwoCalls | Case::Fill(_) => &[0, 1],
        _ => &[],
    };
    let extended = !call_phases.is_empty() || matches!(case, Case::MoreViews { .. });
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
            10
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
            let child = call_phases.iter().position(|&p| p == phase);
            let src = if child.is_some() { Reg(3) } else { Reg(4) };
            code.push(I::GetE {
                dst: src,
                arr,
                idx: INDEX,
            });
            code.push(if let Some(index) = child {
                I::Call {
                    dst: Reg(4),
                    func_id: index as u32 + 1,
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
                // Bypass two sites. If the second call exits cold, the third
                // was resolved but cannot execute. The fourth is still live.
                code.push(I::JmpCmp {
                    op: CompareOp::Ne,
                    a: src,
                    b: INDEX,
                    offset: 3,
                });
                for (input, dst) in [(src, Reg(4)), (src, Reg(4)), (Reg(4), src)] {
                    code.push(I::Call {
                        dst,
                        func_id: 1,
                        args: crate::instruction::RegRange::new(input, 1),
                    });
                }
            }
            code.push(if matches!(case, Case::Fill(which) if which == phase) {
                I::MemExtended {
                    sub_op: crate::instruction::MemSubOpcode::ListFill.to_byte(),
                    operands: [arr.0 as u8, 4, LIMIT.0 as u8].into(),
                }
            } else {
                I::SetE {
                    arr,
                    idx: INDEX,
                    value: Reg(4),
                }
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
    for index in 0..call_phases.len() {
        use crate::instruction::BinaryIntOp;

        let id = index as u32 + 1;
        // The second child uses a wider guest frame. Its runtime divisor
        // can fault after the first phase has already written through a view.
        let wide = index == 1;
        let name = if wide { "quotient" } else { "increment" };
        let mut child = FunctionDescriptor::new(m.intern_string(name));
        child.id = FunctionId(id);
        child.register_count = if wide { verify::MAX_JIT_REGISTERS } else { 2 };
        child.params.push(ParamDescriptor {
            name: m.intern_string("input"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        child.return_type = TypeRef::Concrete(TypeId::INT);
        child.bytecode_offset = m.bytecode.len() as u32;
        let mut ops = List::new();
        if wide {
            ops.push(I::LoadI { dst: Reg(1), value: 7 });
            for op in [BinaryIntOp::Sub, BinaryIntOp::Div] {
                ops.push(I::BinaryI { op, dst: Reg(1), a: Reg(0), b: Reg(1) });
            }
        } else {
            ops.push(I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(1),
                src: Reg(0),
            });
        }
        ops.push(I::Ret { value: Reg(1) });
        child.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
        m.add_function(child);
        m.header.function_table_count = id + 1;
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
    assert_eq!(pcs.len(), 4);
    for cold in [false, true] {
        let mut cache = JitCache::new(&m, 2);
        assert!(cache.get_or_compile(&m, ENTRY).is_none());
        let JitSlot::CheckLoops(candidate) = cache.slots[0] else {
            panic!("expected pending loops");
        };
        let mut chains = List::new();
        let mut seen = 0;
        let parts = candidate.verify(&m, &mut chains, &mut |id| {
            assert_eq!(id, FunctionId(1));
            seen += 1;
            if cold && seen == 2 {
                CalleeResolution::Unavailable
            } else {
                cache.compile_callee(&m, id, 1)
            }
        });
        assert_eq!(seen, pcs.len(), "only the original PCs require resolution");
        assert_eq!(parts.len(), 3);
        let osr = &parts[0];
        let region = &osr.region;
        for (i, pc) in pcs.iter().enumerate() {
            let op = &region.instructions[region.pc_to_index[pc]];
            assert_eq!(op.pc, *pc);
            assert_eq!(op.deopt_to_tier0, cold && matches!(i, 1 | 2));
            assert_eq!(op.native_callee.is_none(), cold && matches!(i, 1 | 2));
        }
        let first = &region.instructions[region.pc_to_index[&pcs[0]]];
        let last = &region.instructions[region.pc_to_index[&pcs[3]]];
        assert!(std::ptr::eq(
            first.native_callee.as_deref().unwrap(),
            last.native_callee.as_deref().unwrap(),
        ));
        let joined = chains.iter().find(|joined| joined.entry_pc == osr.entry_pc);
        if cold {
            assert!(joined.is_none());
            let code = emit_host_region(region, false).unwrap();
            let map = OsrResumes::compile(&mut osr.clone(), &code.deopt_pcs).unwrap();
            let writes = map.at(pcs[1]).expect("missing cold Call resume");
            assert!(writes.contains(&OsrWrite::Int(INDEX)));
            assert!(writes.contains(&OsrWrite::Int(Reg(3))));
        } else {
            let chain = &joined.expect("join with calls in the head").region;
            for pc in &pcs {
                let old = &region.instructions[region.pc_to_index[pc]];
                let new = &chain.instructions[chain.pc_to_index[pc]];
                assert_eq!((new.pc, new.next_pc), (*pc, old.next_pc));
                assert!(std::ptr::eq(
                    old.native_callee.as_deref().unwrap(),
                    new.native_callee.as_deref().unwrap(),
                ));
            }
            assert!(segment_bounds(chain, &m, &cache.slots).is_some());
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
fn a_probed_loop_ordinal_never_authorizes_a_different_pc_or_a_revoked_group() {
    if !host_supports_native_jit() {
        return;
    }
    let m = image(Case::Straight);
    let loops = verify::verify_osr_loop_regions(&m, ENTRY, &m.typed_facts);
    let mut cache = JitCache::new(&m, 1);
    cache.select_metering(false);
    assert!(cache.get_or_compile(&m, ENTRY).is_none());
    let pc = loops[1].entry_pc;
    let pending = cache.osr_site(&m, ENTRY, pc).unwrap();
    assert!(matches!(pending, OsrSite::Prepare));
    cache.prepare_osr_site(&m, ENTRY, pending);
    let site = cache.osr_site(&m, ENTRY, pc).unwrap();
    assert!(matches!(site, OsrSite::Installed(_)));
    let entry = cache.installed_osr_loop(ENTRY, pc, site).unwrap();
    assert_eq!(entry.entry_pc, pc);
    assert!(cache.installed_osr_loop(ENTRY, loops[0].entry_pc, site).is_none());
    assert!(cache.installed_osr_loop(ENTRY, pc + 64, site).is_none());
    assert!(cache.installed_osr_loop(ENTRY, pc, OsrSite::Installed(usize::MAX)).is_none());
    assert!(cache.osr_site(&image(Case::Straight), ENTRY, pc).is_none());
    cache.select_metering(true);
    assert!(cache.installed_osr_loop(ENTRY, pc, site).is_none());
    assert!(cache.osr_site(&m, ENTRY, pc).is_none());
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
        assert_eq!(first.exits.pcs(), loops[0].exit_pcs.as_slice());
        let chain = first.chain.as_deref().unwrap();
        let bound = chain.max_segment_steps;
        assert!(bound > first.max_segment_steps);
        let empty = |c: &CompiledOsrLoop| chain_views_disjoint(c.view_params.as_slice(), &[]);
        assert!(std::ptr::eq(
            first.for_budget(Some(bound - 1), 0, empty),
            first
        ));
        assert!(std::ptr::eq(first.for_budget(Some(bound), 0, empty), chain));
        let edge = u64::MAX - bound * (NATIVE_FUEL + 1);
        assert!(std::ptr::eq(first.for_budget(None, edge, empty), first));
        assert!(std::ptr::eq(first.for_budget(None, edge - 1, empty), chain));
        let run = |fuel, retired: &mut u64| {
            execute_native_entry(
                chain.entry_ptr,
                3,
                chain.frame_reg_count,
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
            // Even a matching summary bit is insufficient. Test both probes
            // before and after changing the image's metering mode.
            let miss = single.entry_pc + 64 * 1024;
            assert!(!cache.may_have_osr_at(&m, ENTRY, miss));
            assert!(cache.get_or_compile_osr_loop(&m, ENTRY, miss).is_none());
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
        assert_eq!(first.exits.pcs(), loops[0].exit_pcs.as_slice());
        let chain = first.chain.as_deref().unwrap();
        assert_eq!(chain.exits.pcs(), loops[2].exit_pcs.as_slice());
        assert_eq!(chain.view_params.len(), 1);
        let mut slot = Value::from_i64(10).bits();
        let views = [JitArrayView {
            data: &mut slot,
            len: 1,
        }];
        let NativeExit::DeoptToTier0 { vbc_pc, regs, .. } = execute_native_entry(
            chain.entry_ptr,
            3,
            chain.frame_reg_count,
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
fn bounded_chain_ranges_match_exact_pairs_in_any_slot_order() {
    fn oracle(params: &[VerifiedArrayViewParam], views: &[JitArrayView]) -> bool {
        let extent = |v: &JitArrayView| {
            let start = v.data.addr();
            let bytes = usize::try_from(v.len).ok()?.checked_mul(size_of::<u64>())?;
            Some(start..start.checked_add(bytes)?)
        };
        for (i, p) in params.iter().enumerate() {
            for (j, q) in params[..i].iter().enumerate() {
                if !p.writable && !q.writable {
                    continue;
                }
                let (Some(a), Some(b)) = (extent(&views[i]), extent(&views[j])) else {
                    return false;
                };
                if a.start.max(b.start) < a.end.min(b.end) {
                    return false;
                }
            }
        }
        true
    }

    let mut words = [0_u64; MAX_JIT_VIEWS * 4];
    let base = words.as_mut_ptr();
    let mut params = std::array::from_fn::<_, MAX_JIT_VIEWS, _>(|i| VerifiedArrayViewParam {
        param_idx: i as u16,
        view_idx: i as u8,
        kind: verify::ViewKind::DynamicArray { elem: verify::ArrayElemKind::Int },
        writable: i % 3 == 0,
    });
    let mut views = std::array::from_fn::<_, MAX_JIT_VIEWS, _>(|i| JitArrayView {
        data: base.wrapping_add(4 * i),
        len: 3,
    });
    for _ in 0..2 {
        for shift in 0..MAX_JIT_VIEWS {
            // Ascending, descending and wrapped ranges with gaps. Move a
            // single view into an earlier range or let it straddle a gap.
            views.rotate_left(shift);
            assert!(chain_views_disjoint(&params, &views));
            for i in 0..MAX_JIT_VIEWS {
                let saved = views[i];
                let peer = views[(i + 3) % MAX_JIT_VIEWS];
                for len in [0, 1, 3, u64::MAX] {
                    for offset in [0, 1, 3] {
                        views[i] = JitArrayView { data: peer.data.wrapping_add(offset), len };
                        for write in [false, true] {
                            params[i].writable = write;
                            assert_eq!(
                                chain_views_disjoint(&params, &views),
                                oracle(&params, &views),
                                "slot={i} shift={shift} len={len} offset={offset} write={write}",
                            );
                        }
                        params[i].writable = i % 3 == 0;
                    }
                }
                views[i] = saved;
            }
            views.rotate_right(shift);
        }
        views.reverse();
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
    let mut arena = ExecCodeArena::new();
    let failed =
        JitCache::install_osr_group_with(&mut arena, singles.clone(), chains.clone(), |_| {
            attempts += 1;
            None
        });
    assert!(failed.is_empty());
    assert_eq!(attempts, 3);
    if !host_supports_native_jit() {
        return;
    }
    // A rejected combined publication retires the whole span. Its
    // independently reissued singles keep their original exit contracts.
    let mut retry = ExecCodeArena::new();
    retry.reject_next_install = true;
    let restored = JitCache::install_osr_group(
        &mut retry, singles.clone(), chains.clone(), false, &m, &[],
    );
    assert_eq!(restored.len(), singles.len());
    assert!(!retry.reject_next_install);
    for (entry, original) in restored.iter().zip(&singles) {
        assert!(entry.chain.is_none());
        assert_eq!(entry.entry_pc, original.entry_pc);
        assert_eq!(entry.exits.pcs(), original.exit_pcs.as_slice());
        assert_eq!(entry.live_in_scalars, original.live_in_scalars);
    }
    for reject in 0..=3 {
        let mut arena = ExecCodeArena::new();
        let mut attempts = 0;
        let entries =
            JitCache::install_osr_group_with(&mut arena, singles.clone(), chains.clone(), |osr| {
                attempts += 1;
                if attempts - 1 == reject {
                    return None;
                }
                JitCache::prepare_osr_loop(osr, false, &m, &[])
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
                assert_eq!(short.exits.pcs(), osr.exit_pcs.as_slice());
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
fn a_later_call_checks_guest_room_without_disabling_the_head() {
    if !host_supports_native_jit() {
        return;
    }
    let m = image(Case::LaterCall);
    for max_stack_depth in [1, 2] {
        for jit_policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
            let mut vm = InterpreterImage::from_linked(m.clone())
                .unwrap()
                .instantiate(InterpreterConfig {
                    jit_policy,
                    max_stack_depth,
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
            let result = vm.execute_function_with_args(ENTRY, &args);
            let fits = max_stack_depth == 2;
            if fits {
                assert_eq!(result.unwrap().try_as_i64(), Some(7));
            } else {
                assert!(matches!(
                    result,
                    Err(InterpreterError::StackOverflow { depth: 1, max_depth: 1 })
                ));
            }
            // The caller finishes the first loop even on refusal. The
            // second loop calls before its first store to the other list.
            for (cells, value) in [(left, 11), (right, if fits { 22 } else { 20 })] {
                let elements = vm.state.list_elements(cells).unwrap();
                assert_eq!(elements.len(), 3);
                assert!(elements.iter().all(|v| v.try_as_i64() == Some(value)));
            }
            if jit_policy == JitPolicy::Disabled {
                continue;
            }
            let cache = vm.state.baseline_jit().unwrap();
            assert_eq!(cache.live_frame_exits().returned, 1);
            assert_eq!(cache.joined_osr_exits(), if fits { 2 } else { 0 });
            let JitSlot::Loops(group) = cache.slots[ENTRY.0 as usize] else {
                panic!("expected independent OSR entries");
            };
            let entries = &cache.loop_groups[group].entries;
            assert_eq!(entries.len(), 3);
            let head = &entries[0];
            let chain = head.chain.as_deref().unwrap();
            let need = |e: &CompiledOsrLoop| (e.nested_frames, e.nested_registers);
            assert_eq!(need(head), (0, 0));
            assert_eq!(need(&entries[1]), (1, 2));
            assert_eq!(need(&entries[2]), (0, 0));
            assert_eq!(need(chain), (1, 2));
            assert!(head.fits_guest_room(0, 0));
            // Exercise the slot limit independently of depth without
            // allocating an almost full VM register file.
            for (frames, slots, expected) in [(0, 2, head), (1, 1, head), (1, 2, chain)] {
                let selected = head.for_budget(None, 0, |c| c.fits_guest_room(frames, slots));
                assert!(std::ptr::eq(selected, expected));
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
        let head = &cache.loop_groups[group].entries[0];
        let chain = head.chain.as_deref().unwrap();
        assert_eq!(chain.frame_reg_count, verify::MAX_JIT_REGISTERS);
        assert_eq!(chain.nested_registers, u32::from(verify::MAX_JIT_REGISTERS));
        assert_eq!((head.window_words, chain.window_words), (6, 7));
        assert_eq!(cache.live_frame_exits().returned - before.returned, 1);
        assert_eq!(cache.live_frame_exits().deoptimized, before.deoptimized);
    }
}

#[test]
fn joining_reuses_the_inline_leaf_at_its_original_call_pc() {
    for (case, phase) in [(Case::MoreViews { call: true }, 0), (Case::LaterCall, 1)] {
        let m = image(case);
        let mut pending = None;
        assert!(verify::verify_resolved_region(
            &m,
            ENTRY,
            &m.typed_facts,
            true,
            &mut pending,
            &mut |_| CalleeResolution::Unavailable,
        )
        .is_err());
        let mut chains = List::new();
        let mut resolutions = 0;
        let singles = pending.unwrap().verify(&m, &mut chains, &mut |id| {
            assert_eq!(id, FunctionId(1));
            resolutions += 1;
            let leaf = verify::classify_inline_leaf(&m, id, &m.typed_facts).unwrap();
            CalleeResolution::InlineLeaf(leaf)
        });
        assert_eq!((singles.len(), chains.len(), resolutions), (3, 1, 1));
        let chain = &mut chains[0];
        assert_eq!(chain.entry_pc, singles[0].entry_pc);
        assert_eq!(chain.exit_pcs, singles[2].exit_pcs);
        let old = singles[phase]
            .region
            .instructions
            .iter()
            .find(|item| item.inline_leaf.is_some())
            .unwrap();
        let region = &mut chain.region;
        let joined = &region.instructions[region.pc_to_index[&old.pc]];
        assert_eq!((joined.pc, joined.next_pc), (old.pc, old.next_pc));
        assert_eq!(joined.instr, old.instr);
        assert!(!joined.deopt_to_tier0 && joined.native_callee.is_none());
        assert!(std::ptr::eq(
            joined.inline_leaf.as_deref().unwrap(),
            old.inline_leaf.as_deref().unwrap(),
        ));
        assert!(verify::expand_inline_leaves(region));
        assert_eq!((region.frame_reg_count, region.register_count), (8, 10));
        assert_eq!((region.inlined_max_frames, region.inlined_max_registers), (1, 2));
        assert_eq!(osr_window_words(chain), Some(10));
    }
}

#[test]
fn joining_reuses_only_the_calls_admitted_at_each_original_pc() {
    if !host_supports_native_jit() {
        return;
    }
    let m = image(Case::TwoCalls);
    let mut cursor = 0;
    let mut pcs = List::new();
    while cursor < m.get_function(ENTRY).unwrap().bytecode_length as usize {
        let pc = cursor as u32;
        if let I::Call { func_id, .. } =
            crate::bytecode::decode_instruction(&m.bytecode, &mut cursor).unwrap()
        {
            pcs.push((pc, cursor as u32, func_id));
        }
    }
    assert_eq!(pcs.len(), 2);
    for verified in [2, 3] {
        let mut cache = JitCache::new(&m, verified);
        assert!(cache.get_or_compile(&m, ENTRY).is_none());
        let JitSlot::CheckLoops(candidate) = cache.slots[ENTRY.0 as usize] else {
            panic!("expected pending loops");
        };
        let mut calls = List::new();
        let mut chains = List::new();
        let singles = candidate.verify(&m, &mut chains, &mut |id| {
            calls.push(id);
            cache.compile_callee(&m, id, 1)
        });
        assert_eq!(calls.as_slice(), &[FunctionId(1), FunctionId(2)]);
        if verified == 2 {
            // Child 2 is outside the admitted prefix. Preserve the two
            // independent loops, without joining across the missing call.
            assert_eq!(singles.len(), 2);
            let kept = singles.iter()
                .flat_map(|part| part.region.instructions.iter())
                .filter(|op| op.native_callee.is_some())
                .map(|op| (op.pc, op.next_pc))
                .collect::<List<_>>();
            assert_eq!(kept.as_slice(), &[(pcs[0].0, pcs[0].1)]);
            assert!(chains.is_empty());
            continue;
        }
        assert_eq!((singles.len(), chains.len()), (3, 1));
        let chain = &chains[0].region;
        for (single, &(pc, next, id)) in singles.as_slice()[..2].iter().zip(&pcs) {
            let call = single
                .region
                .instructions
                .iter()
                .find(|op| op.native_callee.is_some())
                .unwrap();
            assert_eq!((call.pc, call.next_pc), (pc, next));
            assert!(matches!(call.instr, I::Call { func_id, .. } if func_id == id));
            let joined = &chain.instructions[chain.pc_to_index[&pc]];
            assert_eq!((joined.pc, joined.next_pc), (pc, next));
            assert_eq!(joined.instr, call.instr);
            assert!(std::ptr::eq(
                joined.native_callee.as_deref().unwrap(),
                call.native_callee.as_deref().unwrap(),
            ));
        }
        assert!(segment_bounds(chain, &m, &cache.slots).is_some());
    }
}

#[test]
fn a_resizing_bridge_splits_a_chain_without_losing_its_two_resumes() {
    if !host_supports_native_jit() {
        return;
    }
    // In phases 0 and 1 the fill consumes a native child's result. Phase 2
    // is a control with a bridge but no child. Keep adjacent pure calls.
    for (phase, span) in [(0, Some((1, 2))), (1, None), (2, Some((0, 1)))] {
        let m = image(Case::Fill(phase));
        let mut cache = JitCache::new(&m, 3);
        assert!(cache.get_or_compile(&m, ENTRY).is_none());
        let JitSlot::CheckLoops(candidate) = cache.slots[0] else {
            panic!("expected pending loops");
        };
        let mut calls = List::new();
        let mut chains = List::new();
        let singles = candidate.verify(&m, &mut chains, &mut |id| {
            calls.push(id);
            cache.compile_callee(&m, id, 1)
        });
        assert_eq!(calls.as_slice(), &[FunctionId(1), FunctionId(2)]);
        assert_eq!(singles.len(), 3, "phase {phase}");
        for (i, osr) in singles.iter().enumerate() {
            assert_eq!(osr.region.has_runtime_ops, i == phase);
            assert_eq!(osr.region.has_calls, i < 2);
        }
        assert_eq!(chains.len(), usize::from(span.is_some()), "phase {phase}");
        if let Some((begin, end)) = span {
            assert_eq!(chains[0].entry_pc, singles[begin].entry_pc);
            assert_eq!(chains[0].exit_pcs, singles[end].exit_pcs);
            assert!(chains[0].region.has_calls);
            assert!(!chains[0].region.has_runtime_ops);
        }

        let osr = &singles[phase];
        let region = &osr.region;
        let fill = region.instructions.iter()
            .find(|item| matches!(item.instr, I::MemExtended { .. }))
            .unwrap();
        assert!(!fill.deopt_to_tier0);
        assert!(fill.native_callee.is_none());
        // Metered dispatch resolves native children in guest frames.
        // Exercise both modes on the call-free fill.
        let modes: &[bool] = if region.has_calls { &[false] } else { &[false, true] };
        for &metered in modes {
            for emitted in [
                aarch64::emit_region(region, metered).unwrap(),
                x86_64::emit_region_for_abi(region, metered, X86CallingConv::SysV),
                x86_64::emit_region_for_abi(region, metered, X86CallingConv::Win64),
            ] {
                let map = OsrResumes::compile(&mut osr.clone(), &emitted.deopt_pcs).unwrap();
                let before = map.at(fill.pc).unwrap();
                let after = map.at(fill.next_pc).unwrap();
                assert!(before.contains(&OsrWrite::Int(INDEX)));
                assert!(after.contains(&OsrWrite::Int(INDEX)));
                // Replaying before a fill needs its value. After the effect
                // r4 is overwritten before its next use, even on the backedge.
                assert!(before.contains(&OsrWrite::Int(Reg(4))));
                assert!(!after.contains(&OsrWrite::Int(Reg(4))));
            }
        }
    }
}

#[test]
fn scalar_call_fault_replays_at_call_without_repeating_the_store() {
    use crate::instruction::{BinaryIntOp, RegRange};

    const CHILD: FunctionId = FunctionId(1);
    const CELLS: Reg = Reg(3);
    const SAVED: Reg = Reg(4);
    const INPUT: Reg = Reg(5);
    const FLOOR: Reg = Reg(6);
    const OFFSET: Reg = Reg(7);
    const RESULT: Reg = Reg(8);

    // Advance the induction variable before the three-argument call. A
    // store on each side distinguishes the original Call from the loop
    // header and the successful successor. Repeating the first increment
    // would remove the division fault, and skipping it would leave a 7.
    let ops = [
        I::NewList {
            dst: Reg(9),
            capacity_hint: 0,
        },
        I::LoadI {
            dst: INDEX,
            value: 0,
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: LIMIT,
            offset: 11,
        },
        I::Mov {
            dst: SAVED,
            src: INDEX,
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: INDEX,
            src: INDEX,
        },
        I::GetE {
            dst: INPUT,
            arr: CELLS,
            idx: SAVED,
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: INPUT,
            src: INPUT,
        },
        I::SetE {
            arr: CELLS,
            idx: SAVED,
            value: INPUT,
        },
        I::LoadI {
            dst: FLOOR,
            value: 8,
        },
        I::LoadI {
            dst: OFFSET,
            value: 2,
        },
        I::Call {
            dst: RESULT,
            func_id: CHILD.0,
            args: RegRange::new(INPUT, 3),
        },
        I::SetE {
            arr: CELLS,
            idx: SAVED,
            value: RESULT,
        },
        I::Jmp { offset: -10 },
        I::Ret { value: ACC },
    ];
    let leaf = [
        I::BinaryI {
            op: BinaryIntOp::Sub,
            dst: Reg(3),
            a: Reg(0),
            b: Reg(1),
        },
        I::BinaryI {
            op: BinaryIntOp::Div,
            dst: Reg(3),
            a: Reg(0),
            b: Reg(3),
        },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(3),
            a: Reg(3),
            b: Reg(2),
        },
        I::Ret { value: Reg(3) },
    ];
    let mut module = VbcModule::new("scalar_call_replay".into());
    for (id, name, width, count, body) in [
        (ENTRY, "caller", 10, 4, ops.as_slice()),
        (CHILD, "quotient", 4, 3, leaf.as_slice()),
    ] {
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.id = id;
        f.register_count = width;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        for (i, name) in ["n", "seed", "index", "cells"]
            .into_iter()
            .take(count)
            .enumerate()
        {
            f.params.push(ParamDescriptor {
                name: module.intern_string(name),
                type_ref: TypeRef::Concrete(if i == 3 { TypeId::LIST } else { TypeId::INT }),
                ..Default::default()
            });
        }
        f.bytecode_offset = module.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(body, &mut module.bytecode) as u32;
        assert_eq!(module.add_function(f), id);
    }
    module.finalize_header();
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let fact = module.typed_facts.get(CHILD).unwrap();
    assert!(fact.pure_no_alloc && fact.may_throw);
    let mut next = 0;
    let (header, call, after) = {
        let mut header = None;
        loop {
            let pc = next as u32;
            match crate::bytecode::decode_instruction(&module.bytecode, &mut next).unwrap() {
                I::JmpCmp { .. } => header = Some(pc),
                I::Call { .. } => break (header.unwrap(), pc, next as u32),
                _ => {}
            }
        }
    };
    let m = Arc::new(module);
    // Two setup operations, one full iteration including four leaf steps,
    // then eight operations through the loads before the second Call.
    let before_call = 2 + (11 + 4) + 8;
    let run = |jit_policy, limit: u64| {
        let mut vm = InterpreterImage::from_linked(m.clone())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy,
                max_stack_depth: 2,
                timeout_ms: 0,
                max_instructions: limit,
                count_instructions: false,
                ..Default::default()
            })
            .unwrap();
        let cells = vm.alloc_list(&[9, 7, 5].map(Value::from_i64)).unwrap();
        let result = vm.execute_function_with_args(
            ENTRY,
            &[
                Value::from_i64(3),
                Value::from_i64(73),
                Value::from_i64(0),
                cells,
            ],
        );
        let top = vm.state.call_stack.current().unwrap();
        if limit == 0 {
            assert!(matches!(result, Err(InterpreterError::DivisionByZero)));
            assert_eq!(top.function, CHILD);
        } else {
            assert!(
                matches!(result, Err(InterpreterError::InstructionLimitExceeded {
                count, limit: cap
            }) if cap == limit && count == limit + 1)
            );
            assert_eq!(vm.state.global_instruction_count, limit + 1);
            assert_eq!(
                top.function,
                if limit > before_call { CHILD } else { ENTRY }
            );
            if limit == before_call {
                assert_eq!(top.pc, call);
            }
        }
        if top.function == CHILD {
            let arg = |r| vm.state.registers.get(top.reg_base, Reg(r)).try_as_i64();
            assert_eq!([arg(0), arg(1), arg(2)], [Some(8), Some(8), Some(2)]);
            let caller = vm.state.call_stack.parent().unwrap();
            assert_eq!(caller.pc, after);
            assert_eq!(
                vm.state.registers.get(caller.reg_base, INDEX).try_as_i64(),
                Some(2)
            );
            assert_eq!(
                vm.state.registers.get(caller.reg_base, SAVED).try_as_i64(),
                Some(1)
            );
        }
        let saved = vm
            .state
            .list_elements(cells)
            .unwrap()
            .into_iter()
            .map(|v| v.try_as_i64().unwrap())
            .collect::<List<_>>();
        let second = if limit == before_call - 3 { 7 } else { 8 };
        assert_eq!(saved.as_slice(), &[7, second, 5]);
        if host_supports_native_jit() && jit_policy == JitPolicy::AllowNative && limit == 0 {
            let cache = vm.state.baseline_jit().unwrap();
            let JitSlot::Loops(group) = cache.slots[ENTRY.0 as usize] else {
                panic!("expected an executable OSR head");
            };
            let head = cache.loop_groups[group].entries
                .iter()
                .find(|e| e.entry_pc == header)
                .unwrap();
            assert_eq!((head.nested_frames, head.nested_registers), (1, 4));
            assert_eq!(
                head.resumes.at(call).unwrap(),
                &[
                    OsrWrite::Int(INDEX),
                    OsrWrite::Int(SAVED),
                    OsrWrite::Int(INPUT),
                    OsrWrite::Int(FLOOR),
                    OsrWrite::Int(OFFSET),
                ]
            );
            assert!(cache.live_frame_exits().deoptimized > 0);
            #[cfg(feature = "dispatch_samples")]
            assert_eq!(
                cache
                    .osr_samples()
                    .rows()
                    .filter(|row| {
                        row.function_id == ENTRY && row.entry_pc == header && row.exit_pc == call
                    })
                    .map(|row| row.exits.deoptimized)
                    .sum::<u64>(),
                1
            );
        }
        vm.state.call_stack.stack_trace()
    };
    for limit in [
        0,
        before_call - 3,
        before_call - 2,
        before_call,
        before_call + 1,
        before_call + 2,
    ] {
        let expected = run(JitPolicy::Disabled, limit);
        assert_eq!(
            run(JitPolicy::AllowNative, limit),
            expected,
            "limit={limit}"
        );
    }
}

#[test]
fn two_children_preserve_the_first_store_and_stop_inside_the_wide_call() {
    let m = image(Case::TwoCalls);
    let quotient = m.typed_facts.get(FunctionId(2)).unwrap();
    assert!(quotient.pure_no_alloc && quotient.may_throw);
    let mut next = 0;
    let call_pc = loop {
        let pc = next as u32;
        if let I::Call { func_id: 2, .. } =
            crate::bytecode::decode_instruction(&m.bytecode, &mut next).unwrap()
        {
            break pc;
        }
    };
    // Setup, three iterations of phase 0 (including two steps in child 1),
    // its exit test, reset and the first test/GetE in phase 1.
    let before_call = 4 + 3 * (6 + 2) + 1 + 1 + 2;
    let full = 4 + 3 * (6 + 2 + 6 + 4 + 6) + 3 + 2 + 1;
    let run = |jit_policy, limit: u64, trap| {
        let mut vm = InterpreterImage::from_linked(m.clone())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy,
                max_stack_depth: 2,
                timeout_ms: 0,
                max_instructions: limit,
                count_instructions: false,
                ..Default::default()
            })
            .unwrap();
        let mut args = [3, 73, 0, 0, 0, 0, 0].map(Value::from_i64);
        args[5] = vm.alloc_list(&[10, 20, 30, 40].map(Value::from_i64)).unwrap();
        let right = if trap { [9, 7, 9] } else { [9; 3] };
        args[6] = vm.alloc_list(&right.map(Value::from_i64)).unwrap();
        let result = vm.execute_function_with_args(ENTRY, &args);
        let stopped = if limit != 0 && limit < full {
            assert!(matches!(result, Err(InterpreterError::InstructionLimitExceeded {
                count, limit: reported
            }) if reported == limit && count == limit + 1));
            assert_eq!(vm.state.global_instruction_count, limit + 1);
            let frame = vm.state.call_stack.current().unwrap();
            // Call, LoadI, Sub, Div and Ret. A partial budget must leave
            // the wide child on the guest stack until its Ret executes.
            let inside = limit > before_call && limit <= before_call + 4;
            assert_eq!(frame.function, if inside { FunctionId(2) } else { ENTRY });
            if inside {
                let reg = |r| vm.state.registers.get(frame.reg_base, Reg(r)).try_as_i64();
                assert_eq!(reg(0), Some(9));
                if limit >= before_call + 2 {
                    assert_eq!(reg(1), Some([7, 2, 4][(limit - before_call - 2) as usize]));
                }
            }
            if limit == before_call {
                assert_eq!(frame.pc, call_pc);
            } else if limit == before_call + 1 {
                assert_eq!(frame.pc, 0);
            } else if limit == before_call + 5 {
                assert_eq!(frame.pc, next as u32);
            }
            Some(frame.pc)
        } else {
            if trap {
                assert!(matches!(result, Err(InterpreterError::DivisionByZero)));
            } else {
                assert_eq!(result.unwrap().try_as_i64(), Some(73));
                if limit != 0 {
                    assert_eq!(vm.state.global_instruction_count, full);
                }
            }
            None
        };
        let saved = |v| vm.state.list_elements(v).unwrap().into_iter()
            .map(|x| x.try_as_i64().unwrap()).collect::<List<_>>();
        assert_eq!(saved(args[5]).as_slice(), &[11, 21, 31, 40]);
        let expected = if trap {
            [4, 7, 9]
        } else if limit == 0 || limit >= full - 1 {
            [5; 3]
        } else if limit == before_call + 6 {
            [4, 9, 9]
        } else {
            [9; 3]
        };
        assert_eq!(saved(args[6]).as_slice(), &expected);
        if host_supports_native_jit() && jit_policy == JitPolicy::AllowNative {
            let cache = vm.state.baseline_jit().unwrap();
            assert_eq!(cache.joined_osr_exits(), if limit == 0 && !trap { 2 } else { 0 });
            if trap {
                assert!(cache.live_frame_exits().deoptimized > 0);
                check_wide_call_resume(cache, call_pc);
            }
        }
        stopped
    };
    let check = |limit, trap| {
        let expected = run(JitPolicy::Disabled, limit, trap);
        assert_eq!(run(JitPolicy::AllowNative, limit, trap), expected, "limit={limit}");
    };
    check(0, true);
    check(0, false);
    for limit in before_call..=before_call + 6 {
        check(limit, false);
    }
    check(full - 1, false);
    check(full, false);
}

fn check_wide_call_resume(cache: &JitCache, call_pc: u32) {
    let JitSlot::Loops(group) = cache.slots[ENTRY.0 as usize] else {
        panic!("expected native loops");
    };
    let entries = &cache.loop_groups[group].entries;
    let head = &entries[0];
    let chain = head.chain.as_deref().unwrap();
    let width = usize::from(verify::MAX_JIT_REGISTERS);
    assert_eq!((head.nested_frames, head.nested_registers), (1, 2));
    assert_eq!((chain.nested_frames, chain.nested_registers as usize), (1, width));
    // One pass over each retained instruction, including the synthetic
    // exit and the two callee bodies. Sequential frames only need peak room.
    assert_eq!((head.max_segment_steps, chain.max_segment_steps), (9, 27));
    assert!(entries[2].admit_calls(&mut None, || panic!("call-free entry")));
    assert_eq!(
        chain.resumes.at(call_pc).unwrap(),
        &[OsrWrite::Int(INDEX), OsrWrite::Int(Reg(3))]
    );
    for (frames, slots, expected) in [
        (0, width, None),
        (1, 1, None),
        (1, 2, Some(head)),
        (1, width - 1, Some(head)),
        (1, width, Some(chain)),
    ] {
        let mut room = None;
        let mut reads = 0;
        let mut admit = |e: &CompiledOsrLoop| {
            e.admit_calls(&mut room, || {
                reads += 1;
                (frames, slots)
            })
        };
        let chosen = admit(head).then(|| head.for_budget(None, 0, admit));
        assert_eq!(reads, 1);
        assert_eq!(chosen.map(|e| e.entry_ptr), expected.map(|e| e.entry_ptr));
        let Some(entry) = chosen else { continue };
        let pack = |x| Value::from_i64(x).bits();
        let mut left = [10, 20, 30, 40].map(pack);
        let mut right = [9, 7, 9].map(pack);
        let views = [
            JitArrayView { data: left.as_mut_ptr(), len: 4 },
            JitArrayView { data: right.as_mut_ptr(), len: 3 },
        ];
        // The first child expands into scratch above the eight guest slots.
        let mut storage = EMPTY_WINDOW;
        let regs = register_window(&mut storage, entry.window_words).unwrap();
        regs[..4].copy_from_slice(&[3, 73, 0, 2]);
        assert!(!entry.has_runtime_ops);
        let exit = run_native_window(
            entry.entry_ptr,
            regs,
            NativeViews::Fixed(&views[..entry.view_params.len()]),
            9,
            &mut 0,
        ).unwrap();
        assert_eq!(exit.status, STATUS_DEOPT_TO_TIER0);
        assert_eq!(left, [11, 21, 31, 40].map(pack));
        if slots < width {
            assert_eq!((exit.vbc_pc, exit.remaining_fuel), (head.exits.pcs()[0], 6));
            assert_eq!(right, [9, 7, 9].map(pack));
        } else {
            assert_eq!((exit.vbc_pc, exit.remaining_fuel), (call_pc, 5));
            assert_eq!((regs[2], regs[3]), (1, 7));
            assert_eq!(right, [4, 7, 9].map(pack));
        }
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
        let select = |table: &[JitArrayView]| {
            first.for_budget(None, 0, |c| chain_views_disjoint(c.view_params.as_slice(), table))
        };
        assert!(std::ptr::eq(select(&views[..1]), first));
        assert!(std::ptr::eq(select(&views), chain));
        let JitSlot::Loops(group) = cache.slots[ENTRY.0 as usize] else {
            panic!("expected independent OSR entries");
        };
        let entries = &cache.loop_groups[group].entries;
        assert!(entries.len() > 1);
        assert!(entries.iter().skip(1).all(|e| e.nested_registers == 0));
    }
}

#[test]
fn osr_chain_rechecks_descriptor_as_backing_in_both_view_orders() {
    use crate::interpreter::dispatch_table::handlers::jit_views::{
        resolve_chain_owners, resolve_live_view_table,
    };

    let mut vm = InterpreterImage::from_linked(image(Case::MoreViews { call: false }))
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let a = vm.alloc_list(&[Value::from_i64(17); 2]).unwrap();
    let separate = vm.alloc_list(&[Value::from_i64(23); 2]).unwrap();
    let guard = vm.alloc_list(&[Value::from_i64(37); 2]).unwrap();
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

    state.registers.set(base, Reg(7), guard);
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
                            resolve_chain_owners(state, base, &params, params.len(), &mut views),
                            !(conflict && b_write),
                            "registers={registers:?} A={a_slot} write=({a_write},{b_write}) overlap={conflict}"
                        );
                        // An unrelated slot can precede, follow, or separate the
                        // two aliases. Resolve the prefix once, then check that
                        // a failed attempt never changes a valid head slot.
                        let extra = VerifiedArrayViewParam {
                            param_idx: 7,
                            view_idx: 2,
                            writable: true,
                            ..params[0]
                        };
                        for n in 0..3 {
                            let mut wide = [params[0], params[1], extra];
                            wide.rotate_left(n);
                            for (i, p) in wide.iter_mut().enumerate() {
                                p.view_idx = i as u8;
                            }
                            let mut table = [JitArrayView::default(); 3];
                            assert!(resolve_live_view_table(state, base, &wide[..1], &mut table));
                            let first = table[0];
                            assert_eq!(
                                resolve_chain_owners(state, base, &wide, 1, &mut table),
                                !(conflict && b_write)
                            );
                            let addr = guard.as_ptr::<u8>().addr();
                            assert!(state.cbgr_mutable_ptrs.insert(addr));
                            assert!(!resolve_chain_owners(state, base, &wide, 1, &mut table));
                            assert!(state.cbgr_mutable_ptrs.remove(&addr));
                            wide[1].view_idx = 0;
                            assert!(!resolve_chain_owners(state, base, &wide, 1, &mut table));
                            assert_eq!((table[0].data, table[0].len), (first.data, first.len));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn cold_literal_reenters_at_load_before_concat_but_keeps_a_supported_reader() {
    use crate::instruction::{BinaryIntOp, TextSubOpcode};
    use crate::module::Constant;

    const TEXT: &str = "text on the rare edge";
    let literal = Reg(5);
    let joined = Reg(6);
    let drop_text = |src| I::DropTyped { src, type_ref: TypeRef::Concrete(TypeId::TEXT) };
    for cold in [true, false] {
        let mut m = VbcModule::new("literal_exit".into());
        let mut f = FunctionDescriptor::new(m.intern_string("count"));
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
        let empty = m.intern_string("");
        let empty = m.add_constant(Constant::String(empty)).0;
        let text = m.intern_string(TEXT);
        let text = m.add_constant(Constant::String(text)).0;
        let mut operands = Default::default();
        crate::encoding::encode_reg(Reg(4), &mut operands);
        crate::encoding::encode_reg(if cold { joined } else { literal }, &mut operands);
        let code = [
            // Start in Tier 0 without allocating a heap literal in the prologue.
            I::LoadK { dst: literal, const_id: empty },
            I::LoadSmallI { dst: INDEX, value: 0 },
            I::CmpI { op: CompareOp::Lt, dst: Reg(3), a: INDEX, b: LIMIT }, // 2
            I::JmpNot { cond: Reg(3), offset: 13 },                         // -> 16
            I::UnaryI { op: UnaryIntOp::Inc, dst: ACC, src: ACC },
            I::LoadSmallI { dst: Reg(4), value: 3 },
            I::CmpI { op: CompareOp::Eq, dst: Reg(3), a: INDEX, b: Reg(4) },
            I::JmpNot { cond: Reg(3), offset: 7 },     // -> 14
            I::LoadK { dst: literal, const_id: text }, // 8
            if cold { I::Concat { dst: joined, a: literal, b: literal } } else { I::Nop },
            I::TextExtended { sub_op: TextSubOpcode::ByteLen as u8, operands },
            I::BinaryI { op: BinaryIntOp::Add, dst: ACC, a: ACC, b: Reg(4) },
            if cold { drop_text(joined) } else { I::Nop },
            drop_text(literal),
            I::UnaryI { op: UnaryIntOp::Inc, dst: INDEX, src: INDEX }, // 14
            I::Jmp { offset: -13 },
            I::Ret { value: ACC },
        ];
        f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
        m.add_function(f);
        m.finalize_header();
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        let loops = verify::verify_osr_loop_regions(&m, ENTRY, &m.typed_facts);
        assert_eq!(loops.len(), 1);
        let osr = &loops[0];
        let region = &osr.region;
        let mut cursor = 0;
        for _ in 0..8 {
            crate::bytecode::decode_instruction(&m.bytecode, &mut cursor).unwrap();
        }
        let pc = cursor as u32;
        let load = &region.instructions[region.pc_to_index[&pc]];
        assert!(matches!(load.instr, I::LoadK { const_id, .. } if const_id == text));
        assert_eq!(load.deopt_to_tier0, cold);
        assert_eq!(region.has_runtime_ops, !cold);
        if cold {
            assert!(!osr.written_regs.contains(&literal.0));
            for metered in [false, true] {
                for emitted in [
                    aarch64::emit_region(region, metered).unwrap(),
                    x86_64::emit_region_for_abi(region, metered, X86CallingConv::SysV),
                    x86_64::emit_region_for_abi(region, metered, X86CallingConv::Win64),
                ] {
                    let map = OsrResumes::compile(&mut osr.clone(), &emitted.deopt_pcs).unwrap();
                    let writes = map.at(pc).expect("resume before heap literal");
                    assert!(writes.contains(&OsrWrite::Int(ACC)));
                    assert!(writes.contains(&OsrWrite::Int(INDEX)));
                    assert!(!writes.contains(&OsrWrite::TaggedValue(literal)));
                }
            }
        }

        if !host_supports_native_jit() {
            continue;
        }
        let image = Arc::new(m);
        let run = |jit_policy| {
            let mut vm = InterpreterImage::from_linked(image.clone())
                .unwrap()
                .instantiate(InterpreterConfig {
                    jit_policy,
                    timeout_ms: 0,
                    max_instructions: 100_000,
                    count_instructions: false,
                    ..Default::default()
                })
                .unwrap();
            let mut records = List::new();
            for (n, seed) in [(3, -5), (8, 11), (8, -9), (3, 23)] {
                let before = vm
                    .state
                    .baseline_jit()
                    .map(|cache| (cache.live_frame_exits(), cache.runtime_bridge_stats()));
                let frees = vm.state.heap.stats().total_frees;
                let count = vm.state.global_instruction_count;
                let result =
                    vm.execute_function_with_args(ENTRY, &[n, seed].map(Value::from_i64)).unwrap();
                let hit = n > 3;
                let len = if hit { TEXT.len() as i64 * if cold { 2 } else { 1 } } else { 0 };
                assert_eq!(result.try_as_i64(), Some(seed + n + len));
                let released = vm.state.heap.stats().total_frees - frees;
                assert_eq!(released, u64::from(hit && cold));
                if jit_policy == JitPolicy::AllowNative {
                    let cache = vm.state.baseline_jit().unwrap();
                    let (prior, bridge) = before.unwrap();
                    let exits = cache.live_frame_exits();
                    assert!(exits.returned > prior.returned);
                    if cold && hit {
                        assert!(exits.deoptimized > prior.deoptimized);
                    }
                    let calls = cache.runtime_bridge_stats();
                    assert_eq!(
                        calls.native_continuations > bridge.native_continuations,
                        hit && !cold
                    );
                    assert_eq!(calls.runtime_calls, calls.native_continuations);
                    assert_eq!((calls.reentries, calls.errors), (0, 0));
                }
                records.push((
                    vm.state.global_instruction_count - count,
                    vm.state.heap.object_count(),
                    vm.state.heap.allocated(),
                    released,
                ));
            }
            assert_eq!(records[1], records[2], "only cached literals may survive");
            records
        };
        assert_eq!(run(JitPolicy::Disabled), run(JitPolicy::AllowNative));
    }
}

// The same view register names two different owners. The VM can prove the
// counted fill at NewList, but the second owner does not exist at OSR entry.
#[test]
fn counted_construction_splits_chains_and_rebinds_the_view_at_the_exact_pc() {
    const CELLS: Reg = Reg(1);
    const SEED: Reg = Reg(3);
    const TEMP: Reg = Reg(4);
    const FRESH: Reg = Reg(5);

    let build = |handler: bool| {
        let mut m = VbcModule::new("constructor_gap".into());
        let mut f = FunctionDescriptor::new(m.intern_string("replace"));
        f.id = ENTRY;
        f.register_count = 6;
        f.return_type = TypeRef::Concrete(TypeId::LIST);
        for (name, id) in [("limit", TypeId::INT), ("cells", TypeId::LIST)] {
            f.params.push(ParamDescriptor {
                name: m.intern_string(name),
                type_ref: TypeRef::Concrete(id),
                ..Default::default()
            });
        }
        let inc = |r: Reg| I::UnaryI { op: UnaryIntOp::Inc, dst: r, src: r };
        let mut code = List::from_iter([I::Nop]);
        for phase in 0..4 {
            if phase == 2 {
                code.extend([
                    I::NewList { dst: FRESH, capacity_hint: 0 },
                    I::LoadI { dst: TEMP, value: 73 },
                    I::Mov { dst: SEED, src: TEMP },
                    I::LoadI { dst: INDEX, value: 0 },
                    I::CmpI { op: CompareOp::Lt, dst: TEMP, a: INDEX, b: LIMIT },
                    I::JmpNot { cond: TEMP, offset: 5 },
                    I::CloneTyped { dst: TEMP, src: SEED, type_ref: TypeRef::Concrete(TypeId::INT) },
                    I::ListPush { list: FRESH, val: TEMP },
                    inc(INDEX),
                    I::Jmp { offset: -5 },
                    I::DropTyped { src: SEED, type_ref: TypeRef::Concrete(TypeId::INT) },
                    I::Mov { dst: CELLS, src: FRESH },
                ]);
            }
            code.push(I::LoadI { dst: INDEX, value: 0 });
            if handler && phase == 3 {
                code[0] = I::TryBegin { handler_offset: code.len() as i32 };
            }
            code.extend([
                I::JmpCmp { op: CompareOp::Ge, a: INDEX, b: LIMIT, offset: 6 },
                I::GetE { dst: TEMP, arr: CELLS, idx: INDEX },
                inc(TEMP),
                I::SetE { arr: CELLS, idx: INDEX, value: TEMP },
                inc(INDEX),
                I::Jmp { offset: -5 },
            ]);
        }
        if handler {
            code.push(I::TryEnd);
        }
        code.push(I::Ret { value: CELLS });
        f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
        m.add_function(f);
        m.header.function_table_count = 1;
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        Arc::new(m)
    };

    let module = build(false);
    let mut cursor = 0;
    let mut pc = List::new();
    while cursor < module.bytecode.len() {
        pc.push(cursor as u32);
        crate::bytecode::decode_instruction(&module.bytecode, &mut cursor).unwrap();
    }
    // One setup op, two seven-op loops, a twelve-op fill, then an index reset.
    let new = 1 + 2 * 7;
    let tail = new + 12 + 1;
    for handler in [false, true] {
        let m = if handler { build(true) } else { module.clone() };
        let mut pending = None;
        assert!(verify::verify_resolved_region(
            &m, ENTRY, &m.typed_facts, true, &mut pending, &mut |_| CalleeResolution::Unavailable,
        ).is_err());
        let mut chains = List::new();
        let loops = pending.unwrap().verify(&m, &mut chains, &mut |_| CalleeResolution::Unavailable);
        assert_eq!(loops.len(), 4);
        assert_eq!(chains.len(), if handler { 1 } else { 2 });
        for (chain, pair) in chains.iter().zip(loops.chunks_exact(2)) {
            assert_eq!(chain.entry_pc, pair[0].entry_pc);
            assert_eq!(chain.exit_pcs, pair[1].exit_pcs);
        }
        if !handler {
            assert_eq!(chains[0].exit_pcs.as_slice(), &[pc[new]]);
            assert_eq!(chains[1].entry_pc, pc[tail]);
        }
    }

    let machine = |jit_policy, max_instructions| {
        InterpreterImage::from_linked(module.clone()).unwrap().instantiate(InterpreterConfig {
            jit_policy,
            max_instructions,
            count_instructions: false,
            timeout_ms: 0,
            ..Default::default()
        }).unwrap()
    };
    let check = |state: &crate::interpreter::InterpreterState, cells: Value, len: usize, value: i64| {
        let values = state.list_elements(cells).unwrap();
        assert_eq!(values.len(), len);
        assert!(values.iter().all(|v| v.try_as_i64() == Some(value)));
    };
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut vm = machine(policy, 0);
        let mut prior = None;
        for (n, skipped) in [(17, 1), (33, 2)] {
            let old = vm.alloc_list(&[Value::from_i64(9); 33][..n]).unwrap();
            let before = vm.state.baseline_jit().map(JitCache::joined_osr_exits);
            let elided = vm.state.heap.stats().elided_allocs;
            let fresh = vm.execute_function_with_args(ENTRY, &[Value::from_i64(n as i64), old]).unwrap();
            if policy == JitPolicy::Disabled {
                // The first push alone could skip at most one fewer backing.
                assert_eq!(vm.state.heap.stats().elided_allocs - elided, skipped);
            }
            check(&vm.state, old, n, 11);
            check(&vm.state, fresh, n, 75);
            if let Some((saved, len)) = prior {
                check(&vm.state, saved, len, 75);
            }
            prior = Some((fresh, n));
            if policy == JitPolicy::AllowNative && host_supports_native_jit() {
                assert_eq!(vm.state.baseline_jit().unwrap().joined_osr_exits(), before.unwrap() + 2);
            }
        }

        // End the budget before and after the first and last push, retirement,
        // rebinding and the first store through the new view. All PCs are unpaid.
        const N: usize = 17;
        let gap = 1 + 2 * (6 * N + 2);
        let last = gap + 7 + 6 * (N - 1);
        let resumed = gap + 9 + 6 * N;
        for (paid, at, len, written) in [
            (gap, new, None, 0),
            (gap + 1, new + 1, Some(0), 0),
            (gap + 7, new + 7, Some(0), 0),
            (gap + 8, new + 8, Some(1), 0),
            (last, new + 7, Some(N - 1), 0),
            (last + 1, new + 8, Some(N), 0),
            (resumed - 3, new + 10, Some(N), 0),
            (resumed - 2, new + 11, Some(N), 0),
            (resumed - 1, new + 12, Some(N), 0),
            (resumed, tail, Some(N), 0),
            (resumed + 3, tail + 3, Some(N), 0),
            (resumed + 4, tail + 4, Some(N), 1),
        ] {
            let mut vm = machine(policy, paid as u64);
            let old = vm.alloc_list(&[Value::from_i64(9); N]).unwrap();
            let result = vm.execute_function_with_args(ENTRY, &[Value::from_i64(N as i64), old]);
            assert!(matches!(result, Err(InterpreterError::InstructionLimitExceeded { count, limit })
                if limit == paid as u64 && count == limit + 1));
            assert_eq!(vm.state.call_stack.current().unwrap().pc, pc[at], "{policy:?} {paid}");
            assert_eq!(vm.state.global_instruction_count, paid as u64 + 1);
            check(&vm.state, old, N, 11);
            let cells = vm.state.get_reg(CELLS);
            if paid < resumed - 1 {
                assert_eq!(cells.to_bits(), old.to_bits());
            }
            if let Some(len) = len {
                let fresh = vm.state.get_reg(FRESH);
                if paid >= resumed - 1 {
                    assert_eq!(cells.to_bits(), fresh.to_bits());
                }
                let values = vm.state.list_elements(fresh).unwrap();
                assert_eq!(values.len(), len);
                for (i, value) in values.iter().enumerate() {
                    assert_eq!(value.try_as_i64(), Some(if i < written { 74 } else { 73 }));
                }
            }
        }
    }
}

#[test]
fn two_fresh_receivers_resume_between_stores_after_an_osr_exit() {
    use crate::interpreter::dispatch_loop_table;
    const INPUT: Reg = Reg(1);
    const T: Reg = Reg(3);
    const BUILD: Reg = Reg(4);
    const A: Reg = Reg(5);
    const B: Reg = Reg(6);

    let mut m = VbcModule::new("two_receivers".into());
    let mut f = FunctionDescriptor::new(m.intern_string("split"));
    f.id = ENTRY;
    f.register_count = 7;
    f.return_type = TypeRef::Concrete(TypeId::LIST);
    for (name, id) in [("limit", TypeId::INT), ("input", TypeId::LIST)] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(id),
            ..Default::default()
        });
    }
    let inc = |r| I::UnaryI {
        op: UnaryIntOp::Inc,
        dst: r,
        src: r,
    };
    let mut code = List::from_iter([
        I::LoadI {
            dst: INDEX,
            value: 0,
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: LIMIT,
            offset: 6,
        },
        I::GetE {
            dst: T,
            arr: INPUT,
            idx: INDEX,
        },
        inc(T),
        I::SetE {
            arr: INPUT,
            idx: INDEX,
            value: T,
        },
        inc(INDEX),
        I::Jmp { offset: -5 },
    ]);
    // Reuse the builder register. Both published owners must survive.
    for (dst, value) in [(A, 71), (B, 87)] {
        code.extend([
            I::NewList {
                dst: BUILD,
                capacity_hint: 2,
            },
            I::LoadI { dst: T, value },
            I::ListPush {
                list: BUILD,
                val: T,
            },
            I::ListPush {
                list: BUILD,
                val: T,
            },
            I::DropTyped {
                src: T,
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
            I::Mov { dst, src: BUILD },
        ]);
    }
    code.extend([
        I::LoadI {
            dst: INDEX,
            value: 0,
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: INDEX,
            b: LIMIT,
            offset: 8,
        },
        I::GetE {
            dst: T,
            arr: INPUT,
            idx: INDEX,
        },
        inc(T),
        I::SetE {
            arr: A,
            idx: INDEX,
            value: T,
        },
        inc(T),
        I::SetE {
            arr: B,
            idx: INDEX,
            value: T,
        },
        inc(INDEX),
        I::Jmp { offset: -7 },
        I::NewList {
            dst: T,
            capacity_hint: 2,
        },
        I::ListPush { list: T, val: A },
        I::ListPush { list: T, val: B },
        I::Ret { value: T },
    ]);
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let mut cursor = 0;
    let mut pc = List::new();
    while cursor < m.bytecode.len() {
        pc.push(cursor as u32);
        crate::bytecode::decode_instruction(&m.bytecode, &mut cursor).unwrap();
    }
    let mut pending = None;
    assert!(
        verify::verify_resolved_region(&m, ENTRY, &m.typed_facts, true, &mut pending, &mut |_| {
            CalleeResolution::Unavailable
        },)
        .is_err()
    );
    let loops = pending
        .unwrap()
        .verify(&m, &mut List::new(), &mut |_| CalleeResolution::Unavailable);
    assert_eq!(loops.len(), 2);
    for (lp, start, stop, expected) in [
        (&loops[0], 1, 7, &[(INPUT, true)][..]),
        (
            &loops[1],
            20,
            28,
            &[(INPUT, false), (A, true), (B, true)][..],
        ),
    ] {
        assert_eq!(lp.entry_pc, pc[start]);
        assert_eq!(lp.exit_pcs.as_slice(), &[pc[stop]]);
        let views = List::from_iter(
            lp.region
                .view_params
                .iter()
                .map(|v| (Reg(v.param_idx), v.writable)),
        );
        assert_eq!(views.as_slice(), expected);
    }

    let module = Arc::new(m);
    let run = |jit_policy| {
        let mut vm = InterpreterImage::from_linked(module.clone())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy,
                max_instructions: 0,
                count_instructions: false,
                timeout_ms: 0,
                ..Default::default()
            })
            .unwrap();
        let two = Value::from_i64(2);
        let old = vm.alloc_list(&[1, 2].map(Value::from_i64)).unwrap();
        let prior = vm.execute_function_with_args(ENTRY, &[two, old]).unwrap();
        if host_supports_native_jit() && jit_policy == JitPolicy::AllowNative {
            assert_eq!(
                vm.state.baseline_jit().unwrap().live_frame_exits().returned,
                2
            );
        }
        let input = vm.alloc_list(&[3, 19].map(Value::from_i64)).unwrap();
        let base = vm.state.global_instruction_count;
        let mut observations = List::new();
        let mut owners = None;
        let values = |vm: &Interpreter, list| {
            let cells = vm.state.list_elements(list).unwrap();
            assert_eq!(cells.len(), 2);
            [0, 1].map(|i| cells[i].try_as_i64().unwrap())
        };
        // 1 + 2*6 + 1 head steps, two six-op constructions, one reset.
        // On each stop the dispatch counter includes one unpaid attempt.
        let mut first = None;
        let stops = [
            (20, 13, [71, 71], [71, 71]), // before NewList replaces BUILD
            (21, 14, [71, 71], [87, 87]), // before B's seed, length zero
            (23, 16, [71, 71], [87, 87]), // before B's second push
            (25, 18, [71, 71], [87, 87]), // before publishing B
            (27, 20, [71, 71], [87, 87]), // tail header
            (30, 23, [71, 71], [87, 87]), // before A[0]
            (31, 24, [5, 71], [87, 87]),
            (32, 25, [5, 71], [87, 87]), // before B[0]
            (33, 26, [5, 71], [6, 87]),
            (40, 25, [5, 21], [6, 87]), // before B[1]
        ];
        for (i, (paid, at, a, b)) in stops.into_iter().enumerate() {
            let limit = base + paid + i as u64;
            vm.state.config.max_instructions = limit;
            let result = if i == 0 {
                vm.execute_function_with_args(ENTRY, &[two, input])
            } else {
                dispatch_loop_table(&mut vm.state)
            };
            assert!(
                matches!(result, Err(InterpreterError::InstructionLimitExceeded { count, limit: cap })
                if cap == limit && count == limit + 1)
            );
            let s = &vm.state;
            assert_eq!(s.global_instruction_count, limit + 1);
            assert_eq!(s.call_stack.depth(), 1);
            let frame = s.call_stack.current().unwrap();
            assert_eq!((frame.function, frame.pc), (ENTRY, pc[at]));
            assert_eq!(s.get_reg(INPUT).to_bits(), input.to_bits());
            assert_eq!(values(&vm, input), [4, 20]);
            assert_eq!(values(&vm, s.get_reg(A)), a);
            let backing = s.list_elements(s.get_reg(BUILD)).unwrap();
            let len = match paid {
                21 => 0,
                23 => 1,
                _ => 2,
            };
            assert_eq!(backing.len(), len);
            for (cell, &expected) in backing.iter().zip(&b[..len]) {
                assert_eq!(cell.try_as_i64(), Some(expected));
            }
            let live = [A, BUILD].map(|r| s.get_reg(r).to_bits());
            assert_eq!(*first.get_or_insert(live[0]), live[0]);
            if paid == 20 {
                assert_eq!(live[0], live[1]);
            } else {
                assert_ne!(live[0], live[1]);
                assert_eq!(*owners.get_or_insert(live), live);
            }
            assert_eq!(s.get_reg(B).to_bits() == live[1], paid > 25);
            let versions = [INPUT, BUILD, A, B].map(|r| {
                s.registers
                    .get_generation_epoch(frame.reg_base + u32::from(r.0))
            });
            observations.push((
                versions,
                s.heap.stats().total_allocs,
                s.heap.stats().total_frees,
            ));
        }
        // Two eight-step trips, final branch and four return ops.
        let end = base + 27 + 2 * 8 + 1 + 4 + stops.len() as u64;
        vm.state.config.max_instructions = end;
        let pair = dispatch_loop_table(&mut vm.state).unwrap();
        assert_eq!(vm.state.global_instruction_count, end);
        assert!(vm.state.call_stack.is_empty());
        for (out, a, b) in [(prior, [3, 4], [4, 5]), (pair, [5, 21], [6, 22])] {
            let entries = vm.state.list_elements(out).unwrap();
            assert_eq!(entries.len(), 2);
            let ids = [0, 1].map(|i| entries[i].to_bits());
            assert_eq!(Some(ids) == owners, out.to_bits() == pair.to_bits());
            assert_eq!(values(&vm, entries[0]), a);
            assert_eq!(values(&vm, entries[1]), b);
        }
        assert_eq!(values(&vm, old), [2, 3]);
        assert_eq!(values(&vm, input), [4, 20]);
        observations
    };
    assert_eq!(run(JitPolicy::Disabled), run(JitPolicy::AllowNative));

    // Warm both windows in the same metering mode. Stop a fresh execution
    // after the two constructions, before the first tail instruction.
    if !host_supports_native_jit() {
        return;
    }
    let mut vm = InterpreterImage::from_linked(module)
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            max_instructions: 256,
            count_instructions: false,
            timeout_ms: 0,
            cancel_flag: None,
            cbgr_enabled: true,
            ..Default::default()
        })
        .unwrap();
    let two = Value::from_i64(2);
    let old = vm.alloc_list(&[1, 2].map(Value::from_i64)).unwrap();
    let first = vm.execute_function_with_args(ENTRY, &[two, old]).unwrap();
    let prior = vm.state.list_elements(first).unwrap();
    let input = vm.alloc_list(&[3, 19].map(Value::from_i64)).unwrap();
    let base = vm.state.global_instruction_count;
    vm.state.config.max_instructions = base + 27;
    assert!(matches!(
        vm.execute_function_with_args(ENTRY, &[two, input]),
        Err(InterpreterError::InstructionLimitExceeded { count, limit })
            if count == base + 28 && limit == base + 27
    ));
    let s = &mut vm.state;
    assert_eq!((s.call_stack.depth(), s.pc()), (1, pc[20]));
    let cache = s.baseline_jit().unwrap();
    assert!(cache.may_have_osr_at(&s.module, ENTRY, pc[20]));
    let exits = cache.live_frame_exits();
    #[cfg(feature = "dispatch_samples")]
    let returns = cache.native_window_returns();
    let [a, b] = [A, B].map(|r| s.get_reg(r));
    assert_ne!(a.bits(), b.bits());
    assert_eq!(s.get_reg(BUILD).bits(), b.bits());
    for owner in &prior {
        assert_ne!(a.bits(), owner.bits());
        assert_ne!(b.bits(), owner.bits());
    }
    let values = |s: &InterpreterState, list| {
        let cells = s.list_elements(list).unwrap();
        assert_eq!(cells.len(), 2);
        [0, 1].map(|i| cells[i].try_as_i64().unwrap())
    };
    let snapshot = |s: &InterpreterState| {
        [LIMIT, INPUT, INDEX, T, BUILD, A, B].map(|r| {
            let slot = s.reg_base() + u32::from(r.0);
            (s.get_reg(r).bits(), s.registers.get_generation_epoch(slot))
        })
    };
    // Probe refusal only. The failed dispatch attempt remains counted.
    // The public dispatcher must charge a new attempt on the actual resume.
    let reject = |s: &mut InterpreterState, limit| {
        s.config.max_instructions = limit;
        let before = snapshot(s);
        assert_eq!(try_execute_live_osr_loop(s, limit, None).unwrap(), LiveJitStep::Skipped);
        assert_eq!(snapshot(s), before);
        assert_eq!((s.pc(), s.global_instruction_count), (pc[20], base + 28));
        assert_eq!(values(s, input), [4, 20]);
        assert_eq!(values(s, a), [71, 71]);
        assert_eq!(values(s, b), [87, 87]);
        let cache = s.baseline_jit().unwrap();
        assert_eq!(cache.live_frame_exits(), exits);
        #[cfg(feature = "dispatch_samples")]
        assert_eq!(cache.native_window_returns(), returns);
    };
    reject(s, base + 28); // a single charged instruction cannot fund the segment
    let full = base + 256;
    s.call_stack.current_mut().unwrap().parameter_convention_checked = false;
    reject(s, full);
    s.call_stack.current_mut().unwrap().parameter_convention_checked = true;
    s.call_stack
        .set_generic_witnesses(Box::new([TypeRef::Concrete(TypeId::INT)]));
    reject(s, full);
    s.call_stack.clear_current_generic_witnesses();
    // Neither the enclosing operation's operand window nor a pending
    // call witness belongs to this live OSR header. Decline without
    // consuming either obligation or charging a second attempt.
    s.call_stack.current_mut().unwrap().operand_end = pc[21];
    reject(s, full);
    assert_eq!(s.call_stack.current().unwrap().operand_end, pc[21]);
    s.call_stack.current_mut().unwrap().operand_end = u32::MAX;
    s.pending_call_witness = Some([TypeRef::Concrete(TypeId::INT)].into());
    reject(s, full);
    assert_eq!(
        s.pending_call_witness.as_deref().unwrap(),
        [TypeRef::Concrete(TypeId::INT)]
    );
    s.pending_call_witness = None;
    let extra = s.registers.push_frame(1);
    reject(s, full);
    s.registers.pop_frame(extra);

    // Both loans still name the very same second allocation. One lacks
    // write authority, the other has a stale generation. Neither permits
    // even the earlier store through the correctly bound first view.
    let slot = s.reg_base() + u32::from(BUILD.0);
    let generation = s.registers.get_generation(slot);
    for loan in [
        Value::cbgr_regref(slot, generation, false),
        Value::cbgr_regref(slot, generation.wrapping_sub(1), true),
    ] {
        s.set_reg(B, loan);
        reject(s, full);
    }
    s.set_reg(B, b);
    let pair = dispatch_loop_table(s).unwrap();
    assert_eq!(s.global_instruction_count, base + 28 + 17 + 4);
    assert_eq!(s.call_stack.depth(), 0);
    let cache = s.baseline_jit().unwrap();
    assert_eq!(cache.live_frame_exits().returned, exits.returned + 1);
    assert_eq!(cache.live_frame_exits().deoptimized, exits.deoptimized);
    #[cfg(feature = "dispatch_samples")]
    assert_eq!(cache.native_window_returns().osr, returns.osr + 1);
    let live = s.list_elements(pair).unwrap();
    assert_eq!(live.len(), 2);
    assert_eq!([live[0].bits(), live[1].bits()], [a.bits(), b.bits()]);
    assert_eq!(values(s, a), [5, 21]);
    assert_eq!(values(s, b), [6, 22]);
    assert_eq!(values(s, prior[0]), [3, 4]);
    assert_eq!(values(s, prior[1]), [4, 5]);
}
