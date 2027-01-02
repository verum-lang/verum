//! Whole-body admission cannot decide OSR, frame validation or retry policy.
use super::*;
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{CompareOp, Instruction as I, UnaryIntOp},
    module::FunctionDescriptor,
    types::{TypeId, TypeRef},
};

const ENTRY: FunctionId = FunctionId(0);

fn image(has_loop: bool) -> Arc<VbcModule> {
    let mut m = VbcModule::new("body_admission".into());
    let mut f = FunctionDescriptor::new(m.intern_string("count"));
    f.id = ENTRY;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.register_count = 3;
    let mut code = List::from_iter([
        I::NewList {
            dst: Reg(2),
            capacity_hint: 0,
        },
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::LoadI {
            dst: Reg(1),
            value: 4,
        },
    ]);
    if has_loop {
        code.extend([
            I::JmpCmp {
                op: CompareOp::Ge,
                a: Reg(0),
                b: Reg(1),
                offset: 3,
            },
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(0),
                src: Reg(0),
            },
            I::Jmp { offset: -2 },
        ]);
    }
    code.push(I::Ret { value: Reg(0) });
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    Arc::new(m)
}

fn unmetered(m: &Arc<VbcModule>) -> InterpreterState {
    let mut state = InterpreterState::new(m.clone());
    state.config.max_instructions = 0;
    state.config.timeout_ms = 0;
    state.config.cancel_flag = None;
    state
}

#[test]
fn only_same_image_and_mode_can_decline_both_entry_attempts() {
    for has_loop in [false, true] {
        let m = image(has_loop);
        let copy = Arc::new((*m).clone());
        let state = unmetered(&m);
        let mut cache = JitCache::new(&m, 1);
        for metered in [false, true, false] {
            cache.select_metering(metered);
            assert!(!cache.declined_body(&m, ENTRY, metered));
            assert!(cache.get_or_compile(&m, ENTRY).is_none());
            assert!(cache.declined_body(&m, ENTRY, metered));
            assert!(cache.may_have_osr_at(&m, ENTRY, 0));
            assert_eq!(cache.skip_direct_entry(&state, ENTRY), !metered);
            assert!(!cache.declined_body(&m, ENTRY, !metered));
            assert!(!cache.declined_body(&copy, ENTRY, metered));
            assert!(!cache.declined_body(&m, FunctionId(1), metered));
            #[cfg(feature = "portable_loops")]
            assert!(!cache.declined_function(&m, ENTRY));

            let loops = verify::verify_osr_loop_regions(&m, ENTRY, &m.typed_facts);
            assert_eq!(loops.len(), usize::from(has_loop));
            let head = loops.first().map_or(0, |l| l.entry_pc);
            let entered = cache.get_or_compile_osr_loop(&m, ENTRY, head).is_some();
            if host_supports_native_jit() {
                assert_eq!(entered, has_loop);
            }
            assert_eq!(cache.may_have_osr_at(&m, ENTRY, head), entered);
            assert!(cache.declined_body(&m, ENTRY, metered));
            #[cfg(feature = "portable_loops")]
            assert_eq!(cache.declined_function(&m, ENTRY), !entered);
        }
    }
}

#[test]
fn direct_entry_respects_live_poll_limits_before_an_uncached_call() {
    let m = image(false);
    let mut state = unmetered(&m);
    let cache = JitCache::new(&m, 1);
    assert!(!cache.skip_direct_entry(&state, ENTRY));
    state.config.max_instructions = 1;
    assert!(cache.skip_direct_entry(&state, ENTRY));
    state.config.max_instructions = 0;
    state.config.timeout_ms = 1;
    assert!(cache.skip_direct_entry(&state, ENTRY));
    state.config.timeout_ms = 0;
    state.config.cancel_flag = Some(Arc::new(std::sync::atomic::AtomicBool::new(false)));
    assert!(cache.skip_direct_entry(&state, ENTRY));
    state.config.cancel_flag = None;
    state.global_instruction_count = u64::MAX - NATIVE_FUEL;
    assert!(cache.skip_direct_entry(&state, ENTRY));
    state.global_instruction_count -= 1;
    assert!(!cache.skip_direct_entry(&state, ENTRY));
}

mod implicit_exits {
    use super::*;
    use crate::{
        instruction::BinaryIntOp,
        module::ParamDescriptor,
        types::{CbgrTier, Mutability},
    };
    use backend::{
        compute_branch_pred_counts, compute_region_liveness, compute_store_elision_plan,
    };

    const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

    fn image(first: TypeRef, code: &[I]) -> VbcModule {
        let mut m = VbcModule::new("implicit_exits".into());
        let mut f = FunctionDescriptor::new(m.intern_string("checked_overwrite"));
        f.id = ENTRY;
        f.return_type = INT;
        f.register_count = 5;
        for type_ref in [first, INT] {
            f.params.push(ParamDescriptor {
                type_ref,
                ..Default::default()
            });
        }
        f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
        m.add_function(f);
        m.header.function_table_count = 1;
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        m
    }

    #[test]
    fn division_fault_observes_the_previous_definition_and_unrelated_scalars() {
        for op in [BinaryIntOp::Div, BinaryIntOp::Mod] {
            for replace in [false, true] {
                let m = image(
                    INT,
                    &[
                        I::LoadI {
                            dst: Reg(2),
                            value: 91,
                        },
                        I::LoadF {
                            dst: Reg(3),
                            value: -0.0,
                        },
                        I::LoadTrue { dst: Reg(4) },
                        if replace {
                            I::LoadI {
                                dst: Reg(2),
                                value: 92,
                            }
                        } else {
                            I::Nop
                        },
                        I::Nop,
                        I::BinaryI {
                            op,
                            dst: Reg(2),
                            a: Reg(0),
                            b: Reg(1),
                        },
                        I::Ret { value: Reg(2) },
                    ],
                );
                let region = verify::verify_scalar_region(&m, ENTRY, &m.typed_facts).unwrap();
                let live = compute_region_liveness(&region);
                let plan = compute_store_elision_plan(
                    &region,
                    &compute_branch_pred_counts(&region),
                    &live,
                );
                if host_supports_native_jit() {
                    let code = CompiledScalarRegion::compile(
                        JitPolicy::AllowNative,
                        &m,
                        ENTRY,
                        &m.typed_facts,
                    )
                    .unwrap();
                    let NativeExit::DivisionByZero { vbc_pc, regs } =
                        code.execute(&[50, 0], 100).unwrap()
                    else {
                        panic!("expected a zero divisor exit");
                    };
                    assert_eq!(vbc_pc, region.instructions[5].pc);
                    assert_eq!(
                        regs.as_slice(),
                        &[50, 0, if replace { 92 } else { 91 }, i64::MIN, 1]
                    );
                    assert_eq!(
                        code.execute(&[50, 7], 100).unwrap(),
                        NativeExit::Returned {
                            value: if op == BinaryIntOp::Div { 7 } else { 1 },
                            remaining_fuel: 100,
                        }
                    );
                }
                assert_eq!(plan.needs_mem_store[0], !replace);
                assert!(plan.needs_mem_store[1] && plan.needs_mem_store[2]);
                if replace {
                    assert!(plan.needs_mem_store[3]);
                }
            }
        }
    }

    #[test]
    fn element_guard_preserves_the_old_float_before_an_integer_load() {
        let list = TypeRef::Reference {
            inner: Box::new(TypeRef::Instantiated {
                base: TypeId::LIST,
                args: vec![INT],
            }),
            mutability: Mutability::Immutable,
            tier: CbgrTier::Tier0,
        };
        let m = image(
            list,
            &[
                I::LoadF {
                    dst: Reg(2),
                    value: -1.25,
                },
                I::Nop,
                I::GetE {
                    dst: Reg(2),
                    arr: Reg(0),
                    idx: Reg(1),
                },
                I::Ret { value: Reg(2) },
            ],
        );
        let region = verify::verify_scalar_region(&m, ENTRY, &m.typed_facts).unwrap();
        let guard = &region.instructions[2];
        assert_eq!(guard.in_slot_kinds[2], ScalarSlotKind::Float);
        if host_supports_native_jit() {
            let code =
                CompiledScalarRegion::compile(JitPolicy::AllowNative, &m, ENTRY, &m.typed_facts)
                    .unwrap();
            let mut element = Value::from_i64(42).bits();
            let views = [JitArrayView {
                data: &mut element,
                len: 1,
            }];
            let NativeExit::DeoptToTier0 {
                vbc_pc,
                regs,
                remaining_fuel,
            } = code.execute_with_views(&[0, 1], &views, 100).unwrap()
            else {
                panic!("expected bounds failure");
            };
            assert_eq!(vbc_pc, guard.pc);
            assert_eq!(remaining_fuel, 100);
            assert_eq!(regs[2], (-1.25f64).to_bits() as i64);
            assert_eq!(
                code.execute_with_views(&[0, 0], &views, 100).unwrap(),
                NativeExit::Returned {
                    value: 42,
                    remaining_fuel: 100,
                }
            );
        }
        assert!(compute_region_liveness(&region).is_live_in(2, 2));
    }

    #[test]
    fn recoverable_pcs_keep_first_stub_order_across_distinct_exit_kinds() {
        let m = image(
            INT,
            &[
                I::LoadI {
                    dst: Reg(2),
                    value: 0,
                },
                I::Nop,
                I::BinaryI {
                    op: BinaryIntOp::Div,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                I::BinaryI {
                    op: BinaryIntOp::Mod,
                    dst: Reg(2),
                    a: Reg(2),
                    b: Reg(1),
                },
                I::UnaryI {
                    op: UnaryIntOp::Inc,
                    dst: Reg(0),
                    src: Reg(0),
                },
                I::JmpCmp {
                    op: CompareOp::Lt,
                    a: Reg(0),
                    b: Reg(1),
                    offset: -4,
                },
                I::JmpCmp {
                    op: CompareOp::Eq,
                    a: Reg(0),
                    b: Reg(1),
                    offset: -4,
                },
                I::Ret { value: Reg(2) },
            ],
        );
        let region = verify::verify_scalar_region(&m, ENTRY, &m.typed_facts).unwrap();
        let pc = |idx: usize| region.instructions[idx].pc;
        // Div and Mod guards, then two fuel exits to the Nop and the same Div.
        // Sorting changes the first three entries. Adjacent dedup leaves four.
        assert_eq!(region.instructions[5].branch_target, Some((1, pc(1), true)));
        assert_eq!(region.instructions[6].branch_target, Some((2, pc(2), true)));
        let expected = [pc(2), pc(3), pc(1)];
        for metered in [false, true] {
            let arm = aarch64::emit_region(&region, metered).unwrap();
            assert_eq!(arm.deopt_pcs.as_slice(), expected);
            for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
                let x86 = x86_64::emit_region_for_abi(&region, metered, abi);
                assert_eq!(x86.deopt_pcs.as_slice(), expected);
            }
        }
    }

    #[test]
    fn fuel_exit_observes_the_target_before_its_first_overwrite() {
        let m = image(
            INT,
            &[
                I::LoadI {
                    dst: Reg(2),
                    value: 91,
                },
                I::LoadI {
                    dst: Reg(2),
                    value: 92,
                },
                I::UnaryI {
                    op: UnaryIntOp::Inc,
                    dst: Reg(0),
                    src: Reg(0),
                },
                I::JmpCmp {
                    op: CompareOp::Lt,
                    a: Reg(0),
                    b: Reg(1),
                    offset: -2,
                },
                I::Ret { value: Reg(0) },
            ],
        );
        let region = verify::verify_scalar_region(&m, ENTRY, &m.typed_facts).unwrap();
        assert_eq!(
            region.instructions[3].branch_target,
            Some((1, region.instructions[1].pc, true))
        );
        if host_supports_native_jit() {
            let code =
                CompiledScalarRegion::compile(JitPolicy::AllowNative, &m, ENTRY, &m.typed_facts)
                    .unwrap();
            let NativeExit::FuelExhausted { vbc_pc, regs } = code.execute(&[0, 3], 0).unwrap()
            else {
                panic!("expected a fuel exit on the first taken backedge");
            };
            assert_eq!(vbc_pc, region.instructions[1].pc);
            assert_eq!(&regs.as_slice()[..3], &[1, 3, 92]);
        }
        assert!(compute_region_liveness(&region).is_live_in(1, 2));
    }

    #[test]
    fn loop_local_written_only_after_entry_is_not_an_input_to_its_own_header() {
        let m = image(
            INT,
            &[
                I::Nop,
                I::LoadI { dst: Reg(2), value: 92 },
                I::UnaryI {
                    op: UnaryIntOp::Inc,
                    dst: Reg(0),
                    src: Reg(0),
                },
                I::JmpCmp {
                    op: CompareOp::Lt,
                    a: Reg(0),
                    b: Reg(1),
                    offset: -2,
                },
                I::Ret { value: Reg(2) },
            ],
        );
        let region = verify::verify_scalar_region(&m, ENTRY, &m.typed_facts).unwrap();
        assert_eq!(region.instructions[1].in_slot_kinds[2], ScalarSlotKind::Dead);
        assert_eq!(region.instructions[4].in_slot_kinds[2], ScalarSlotKind::Int);
        assert!(!compute_region_liveness(&region).is_live_in(1, 2));
    }
}

// Both code caches outlive the verifier IR. Repeated guards at one PC
// must preserve the first transfer, and unrelated rows must stay put.
#[test]
fn emitted_deopt_rows_move_once_and_retain_their_original_values() {
    let m = image(true);
    let mut osr = verify::verify_osr_loop_regions(&m, ENTRY, &m.typed_facts)
        .pop()
        .unwrap();
    let region = &mut osr.region;
    let mut pcs = aarch64::emit_region(region, true).unwrap().deopt_pcs;
    assert!(pcs.contains(&osr.entry_pc));
    assert!(pcs.contains(&osr.exit_pcs[0]));
    let ptr = region.instructions[0].in_slot_kinds.as_slice().as_ptr();
    let old = region.instructions.clone();
    pcs.push(osr.entry_pc);
    let maps = take_deopt_rows(region, &pcs);
    assert_eq!(maps.len(), 2);
    assert_eq!(maps[&osr.entry_pc].as_slice().as_ptr(), ptr);
    for (before, after) in old.iter().zip(&region.instructions) {
        if pcs.contains(&before.pc) {
            assert_eq!(maps[&before.pc], before.in_slot_kinds);
            assert!(after.in_slot_kinds.is_empty());
        } else {
            assert_eq!(before.in_slot_kinds, after.in_slot_kinds);
        }
    }
}

#[test]
fn external_inline_leaf_preserves_the_sign_of_zero() {
    use crate::instruction::RegRange;
    use verum_common::Shared;
    if !host_supports_native_jit() {
        return;
    }
    let mut m = VbcModule::new("signed_zero".into());
    let mut add = |name: &str, ops: &[I]| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = 1;
        f.return_type = TypeRef::Concrete(TypeId::FLOAT);
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(ops, &mut m.bytecode) as u32;
        m.add_function(f)
    };
    // Nop keeps this outside the two-instruction constant getter profile.
    let leaf = add(
        "child",
        &[
            I::Nop,
            I::LoadF {
                dst: Reg(0),
                value: -0.0,
            },
            I::Ret { value: Reg(0) },
        ],
    );
    let caller = add(
        "caller",
        &[
            I::Call {
                dst: Reg(0),
                func_id: leaf.0,
                args: RegRange::new(Reg(0), 0),
            },
            I::Ret { value: Reg(0) },
        ],
    );
    m.header.function_table_count = 2;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let compile = |body: Shared<verify::InlineLeafBody>| {
        CompiledScalarRegion::compile_with_callees(
            JitPolicy::AllowNative,
            &m,
            caller,
            &m.typed_facts,
            false,
            &mut |id| {
                assert_eq!(id, leaf);
                CalleeResolution::InlineLeaf(body.clone())
            },
        )
    };
    let body = verify::classify_inline_leaf(&m, leaf, &m.typed_facts).unwrap();
    let code = compile(body.clone()).unwrap();
    assert_eq!(code.region().inlined_max_frames, 1);
    assert_eq!(
        code.execute(&[], 100).unwrap(),
        NativeExit::Returned {
            value: (-0.0_f64).to_bits() as i64,
            remaining_fuel: 100
        }
    );

    // Numeric float equality would accept this different instruction.
    let mut changed = (*body).clone();
    changed.instructions[1].instr = I::LoadF {
        dst: Reg(0),
        value: 0.0,
    };
    assert!(matches!(
        compile(Shared::new(changed)),
        Err(JitCompileError::Rejected(
            JitRejectReason::UnsupportedInstruction { pc: 0, .. }
        ))
    ));
}

#[test]
fn sequential_inline_leaves_share_scratch_while_the_first_result_is_live() {
    use crate::{
        instruction::{BinaryIntOp, RegRange},
        interpreter::{InterpreterConfig, InterpreterImage},
        module::ParamDescriptor,
    };
    let mut m = VbcModule::new("inline_window".into());
    let mut add = |name: &str, width, body: &[I]| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = width;
        f.params.push(ParamDescriptor {
            name: m.intern_string("x"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(body, &mut m.bytecode) as u32;
        m.add_function(f)
    };
    // The predicate becomes an integer on the subtraction arm. Swap
    // its slot with the bound on the next call, then grow by one slot.
    let trim = |pivot, delta, bias, gate, bound, out| {
        [
            I::LoadI { dst: bound, value: pivot },
            I::CmpI { op: CompareOp::Gt, dst: gate, a: Reg(0), b: bound },
            I::JmpNot { cond: gate, offset: 4 },
            I::LoadI { dst: gate, value: delta },
            I::BinaryI { op: BinaryIntOp::Sub, dst: out, a: Reg(0), b: gate },
            I::Ret { value: out },
            I::LoadI { dst: bound, value: bias },
            I::BinaryI { op: BinaryIntOp::Add, dst: out, a: Reg(0), b: bound },
            I::Ret { value: out },
        ]
    };
    let first = add("first", 3, &trim(256, 1, 1, Reg(2), Reg(1), Reg(1)));
    let second = add("second", 4, &trim(315, 4, 6, Reg(1), Reg(2), Reg(3)));
    let caller = add(
        "combine",
        3,
        &[
            I::Call { dst: Reg(1), func_id: first.0, args: RegRange::new(Reg(0), 1) },
            I::Call { dst: Reg(2), func_id: second.0, args: RegRange::new(Reg(1), 1) },
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(0), a: Reg(1), b: Reg(2) },
            I::Ret { value: Reg(0) },
        ],
    );
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let region = verify_scalar_region_with_callees(&m, caller, &m.typed_facts, false, &mut |id| {
        CalleeResolution::InlineLeaf(verify::classify_inline_leaf(&m, id, &m.typed_facts).unwrap())
    })
    .unwrap();
    assert_eq!((region.frame_reg_count, region.register_count), (3, 7));
    assert_eq!((region.inlined_max_frames, region.inlined_max_registers), (1, 4));
    let kinds = region
        .instructions
        .iter()
        .filter_map(|op| {
            let r = match op.instr {
                I::JmpNot { cond, .. } => cond,
                I::BinaryI { op: BinaryIntOp::Sub, b, .. } => b,
                _ => return None,
            };
            Some((r, op.in_slot_kinds[usize::from(r.0)]))
        })
        .collect::<List<_>>();
    use ScalarSlotKind::{Bool, Int};
    assert_eq!(kinds.as_slice(), &[(Reg(5), Bool), (Reg(5), Int), (Reg(4), Bool), (Reg(4), Int)]);

    let module = Arc::new(m);
    for jit_policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        if jit_policy == JitPolicy::AllowNative && !host_supports_native_jit() {
            continue;
        }
        let mut vm = InterpreterImage::from_linked(module.clone())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy,
                max_instructions: 0,
                timeout_ms: 0,
                count_instructions: false,
                ..Default::default()
            })
            .unwrap();
        // Each threshold and the immediately following input. The second
        // predicate sees 315 and 316 on the final two executions.
        for (x, expected) in [(256, 520), (257, 518), (316, 636), (317, 628)] {
            let got = vm.execute_function_with_args(caller, &[Value::from_i64(x)]).unwrap();
            assert_eq!(got.try_as_i64(), Some(expected));
        }
        if jit_policy == JitPolicy::AllowNative {
            let cache = vm.state.baseline_jit().unwrap();
            let JitSlot::Compiled(entry) = &cache.slots[caller.0 as usize] else {
                panic!("expected a native caller");
            };
            assert_eq!(entry.register_count(), 7);
            assert_eq!(cache.live_frame_exits().returned, 4);
            for id in [first, second] {
                assert!(matches!(cache.slots[id.0 as usize], JitSlot::Unseen));
            }
        }
    }
}

#[test]
fn direct_entry_reserves_the_peak_of_all_elided_guest_windows() {
    use crate::instruction::{BinaryIntOp, RegRange};
    if !host_supports_native_jit() {
        return;
    }
    // Nop excludes constant folding. Crossing the leaf register limit then
    // forces a native link, while the wide two-instruction getter still folds.
    for (leaf_width, folded, inlined) in [
        (3, false, true),
        (verify::MAX_INLINE_LEAF_REGS + 1, false, false),
        (u16::MAX, true, false),
    ] {
        let mut module = VbcModule::new("register_peak".into());
        let mut add = |name: &str, width, ops: &[I]| {
            let mut f = FunctionDescriptor::new(module.intern_string(name));
            f.id = FunctionId(module.functions.len() as u32);
            f.register_count = width;
            f.return_type = TypeRef::Concrete(TypeId::INT);
            f.bytecode_offset = module.bytecode.len() as u32;
            f.bytecode_length = encode_instructions_with_fixup(ops, &mut module.bytecode) as u32;
            module.add_function(f)
        };
        let body = [
            I::Nop,
            I::LoadI { dst: Reg(0), value: 37 },
            I::Ret { value: Reg(0) },
        ];
        let leaf = add("child", leaf_width, &body[usize::from(folded)..]);
        let call = |target: FunctionId, dst| I::Call {
            dst,
            func_id: target.0,
            args: RegRange::new(Reg(0), 0),
        };
        let inner = add("inner", 5, &[call(leaf, Reg(1)), I::Ret { value: Reg(1) }]);
        let outer = add(
            "outer",
            6,
            &[
                call(inner, Reg(2)),
                call(inner, Reg(3)),
                I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(2), b: Reg(3) },
                I::Ret { value: Reg(4) },
            ],
        );
        module.header.function_table_count = 3;
        module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
        let m = Arc::new(module);
        let mut cache = JitCache::new(&m, 3);
        // Precompile the child at depth zero. Reuse must retain its peak.
        let child = cache.get_or_compile(&m, inner).unwrap();
        assert_eq!(child.nested_registers, u32::from(leaf_width));
        assert_eq!(child.frame_reg_count, 5);
        assert_eq!(child.register_count, 5 + if inlined { leaf_width } else { 0 });
        // Only an image-pinned resolver can supply an expanded native window.
        let mut region = verify::verify_resolved_region(
            &m,
            outer,
            &m.typed_facts,
            false,
            &mut None,
            &mut |id| cache.compile_callee(&m, id, 1),
        )
        .unwrap();
        let bounds = segment_bounds(&region, &m, &cache.slots).unwrap();
        assert_eq!(bounds.registers, 5 + u32::from(leaf_width));
        assert!(std::ptr::eq(
            region.instructions[0].native_callee.as_deref().unwrap(),
            region.instructions[1].native_callee.as_deref().unwrap(),
        ));
        // Only the second use of the same code address disagrees with
        // the installed descriptor. Reject it before emission.
        let site = &mut region.instructions[1].native_callee;
        let mut link = *site.as_deref().unwrap();
        link.callee_reg_count -= 1;
        *site = Some(verum_common::Shared::new(link));
        assert!(segment_bounds(&region, &m, &cache.slots).is_none());

        let mut state = unmetered(&m);
        state.config.jit_policy = JitPolicy::AllowNative;
        state.baseline_jit = Some(Box::new(cache));
        state.call_stack.push_frame(outer, 6, 0, Reg(0)).unwrap();
        let base = state.registers.push_frame(6);
        state.call_stack.current_mut().unwrap().parameter_convention_checked = true;
        state.set_reg(Reg(2), Value::from_i64(-9));
        let run = |s: &mut InterpreterState, room| {
            try_execute_direct_call(
                s, base, outer, None, RegRange::new(Reg(0), 0), Reg(2), 9, room,
            )
            .unwrap()
        };
        // Pass the same remaining capacity as the dispatcher would near
        // MAX_SIZE without allocating a 16-million-slot register file.
        let peak = 6 + 5 + usize::from(leaf_width);
        assert!(!run(&mut state, peak - 1));
        assert_eq!(state.get_reg(Reg(2)).try_as_i64(), Some(-9));
        assert_eq!(state.baseline_jit().unwrap().live_frame_exits(), LiveFrameExits::default());
        let cache = state.baseline_jit().unwrap();
        let JitSlot::Compiled(entry) = &cache.slots[outer.0 as usize] else {
            panic!("outer body must have a linked native call");
        };
        assert_eq!(entry.nested_frames, 2);
        assert_eq!(entry.nested_registers as usize, peak - 6);
        let slot = &cache.slots[leaf.0 as usize];
        if folded || inlined {
            assert!(matches!(slot, JitSlot::Unseen));
        } else {
            assert!(matches!(slot, JitSlot::Compiled(_)));
        }
        // The second sibling reuses the first one's slots.
        assert!(run(&mut state, peak));
        assert_eq!(state.get_reg(Reg(2)).try_as_i64(), Some(74));
        assert_eq!(state.call_stack.depth(), 1);
        assert_eq!(state.baseline_jit().unwrap().live_frame_exits().returned, 1);
    }
}

#[cfg(feature = "dispatch_samples")]
#[test]
fn admission_profile_separates_failed_bodies_osr_and_live_probes() {
    let m = image(false);
    let state = unmetered(&m);
    let copy = Arc::new((*m).clone());
    let mut cache = JitCache::new(&m, 1);
    assert!(cache.get_or_compile(&copy, ENTRY).is_none());
    assert_eq!(cache.osr_samples().admissions().count(), 0);
    for metered in [false, true] {
        cache.select_metering(metered);
        for _ in 0..3 {
            assert!(cache.get_or_compile(&m, ENTRY).is_none());
            assert_eq!(cache.skip_direct_entry(&state, ENTRY), !metered);
            assert!(cache.get_or_compile_osr_loop(&m, ENTRY, 0).is_none());
        }
        let row = |depth| {
            cache
                .osr_samples()
                .admissions()
                .find(|r| {
                    r.function_id == ENTRY && r.depth == depth && r.metered == metered
                        && !r.outcome.starts_with("scan_")
                })
                .unwrap()
        };
        let refusal = row(Some(0));
        assert_eq!(refusal.outcome, "not_pure_no_alloc");
        assert_eq!(refusal.attempts, 1);
        assert_eq!(refusal.pc, None);
        let scan = row(None);
        assert_eq!(scan.outcome, "osr_no_verified_loop");
        assert_eq!(scan.attempts, 1);
    }
    let samples = cache.osr_samples();
    assert_eq!(samples.admissions().count(), 6);
    assert_eq!(
        samples.admissions().filter(|r| {
            r.outcome == "scan_no_backedge" && r.header_pc.is_none()
                && r.pc.is_none() && r.attempts == 1
        }).count(),
        2
    );
    assert_eq!(samples.admission_losses(), 0);
    assert_eq!(samples.rows().count(), 0);
    assert_eq!(cache.live_frame_exits(), LiveFrameExits::default());
}

#[cfg(feature = "dispatch_samples")]
#[test]
fn osr_scan_distinguishes_header_barrier_call_and_reachable_bypass() {
    use crate::{bytecode::decode_instruction, instruction::RegRange};
    for (has_header, bypass, op, expected) in [
        (false, false, I::Nop, "scan_no_header"),
        (true, false, I::DebugPrint { value: Reg(0) }, "scan_unsupported_instruction"),
        (true, false, I::Call {
            dst: Reg(2), func_id: 1, args: RegRange::new(Reg(0), 0),
        }, "scan_unresolved_call"),
        (true, true, I::DebugPrint { value: Reg(0) }, ""),
    ] {
        let mut module = VbcModule::new("scan".into());
        let jump = |offset| I::JmpCmp {
            op: CompareOp::Ge, a: Reg(0), b: Reg(1), offset,
        };
        let body = [
            I::NewList { dst: Reg(2), capacity_hint: 0 },
            I::LoadI { dst: Reg(0), value: 0 },
            I::LoadI { dst: Reg(1), value: 4 },
            if has_header { jump(5) } else { I::Nop },
            if bypass {
                I::JmpCmp { op: CompareOp::Lt, a: Reg(0), b: Reg(1), offset: 2 }
            } else {
                I::Nop
            },
            op,
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
            I::Jmp { offset: -4 },
            I::Ret { value: Reg(0) },
        ];
        // Metered mode permits a getter but cannot link this non-getter.
        let leaf = [
            I::Nop,
            I::LoadI { dst: Reg(0), value: 1 },
            I::Ret { value: Reg(0) },
        ];
        for (name, ops) in [("main", body.as_slice()), ("leaf", leaf.as_slice())] {
            let mut f = FunctionDescriptor::new(module.intern_string(name));
            f.id = FunctionId(module.functions.len() as u32);
            f.register_count = 3;
            f.return_type = TypeRef::Concrete(TypeId::INT);
            f.bytecode_offset = module.bytecode.len() as u32;
            f.bytecode_length = encode_instructions_with_fixup(ops, &mut module.bytecode) as u32;
            module.add_function(f);
        }
        module.header.function_table_count = 2;
        module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
        let m = Arc::new(module);
        let mut off = 0;
        let pcs = body.map(|_| {
            let pc = off as u32;
            decode_instruction(&m.bytecode, &mut off).unwrap();
            pc
        });
        let mut cache = JitCache::new(&m, 2);
        cache.select_metering(true);
        assert!(cache.get_or_compile(&m, ENTRY).is_none());
        for _ in 0..2 {
            let entered = cache.get_or_compile_osr_loop(&m, ENTRY, pcs[3]).is_some();
            assert_eq!(entered, bypass && host_supports_native_jit());
        }
        let mut scans = cache.osr_samples().admissions()
            .filter(|row| row.outcome.starts_with("scan_"));
        if !bypass {
            let row = scans.next().unwrap();
            assert_eq!(row.function_id, ENTRY);
            assert!(row.metered);
            assert_eq!(row.outcome, expected);
            assert_eq!(row.attempts, 1);
            assert_eq!(row.header_pc, has_header.then_some(pcs[3]));
            assert_eq!(row.pc, Some(pcs[if has_header { 5 } else { 3 }]));
        }
        assert_eq!(scans.next(), None);
        assert_eq!(cache.osr_samples().admission_losses(), 0);
    }
}

#[test]
fn tagged_text_input_checks_the_live_value_before_an_identity_return() {
    let mut vm = crate::interpreter::Interpreter::new(image(false));
    let small = Value::from_small_string("abc").unwrap();
    let text = Value::from_ptr(vm.state.heap.alloc_text(b"heap text").unwrap().as_ptr());
    let list = vm.alloc_list(&[small]).unwrap();
    let sentinel = -42;
    for (value, accepted) in [
        (small, true),
        (text, true),
        (list, false),
        (Value::unit(), false),
        (Value::from_i64(42), false),
    ] {
        let mut regs = [MaybeUninit::new(sentinel)];
        let loaded = load_parameters(&vm.state, &mut regs, &[ValueRep::TaggedValue], &[], |_| value);
        assert_eq!(loaded.is_some(), accepted);
        // SAFETY: the initial sentinel is valid even when this argument is rejected.
        let word = unsafe { regs[0].assume_init() };
        assert_eq!(word, if accepted { value.to_bits() as i64 } else { sentinel });
    }
}

#[test]
fn dense_parameters_fully_initialize_the_window_only_after_admission() {
    let state = unmetered(&image(false));
    let mut storage = [MaybeUninit::new(-42); STACK_REG_WINDOW];
    let view = VerifiedArrayViewParam {
        param_idx: 1,
        view_idx: 0,
        kind: verify::ViewKind::List { elem: verify::ArrayElemKind::Int },
        writable: false,
    };
    let reps = [
        ValueRep::UnboxedI64,
        ValueRep::TaggedValue,
        ValueRep::UnboxedF64,
        ValueRep::UnboxedBool,
    ];
    let read = |i| match i {
        0 => Value::from_i64(17),
        2 => Value::from_f64(-0.0),
        3 => Value::from_bool(true),
        _ => panic!("a view uses its separate validated descriptor"),
    };
    let prefix = register_prefix(&mut storage, 3).unwrap();
    assert!(load_parameters(&state, prefix, &reps, &[view], |_| panic!()).is_none());
    let prefix = register_prefix(&mut storage, 7).unwrap();
    assert!(load_parameters(&state, prefix, &reps, &[view], |i| {
        if i == 3 { Value::unit() } else { read(i) }
    }).is_none());
    // Reuse a partially written window. Include negative zero and a view
    // followed by two unboxed scalars, with and without private temporaries.
    for count in [4, 7, verify::MAX_JIT_REGISTERS] {
        let prefix = register_prefix(&mut storage, count).unwrap();
        let loaded = load_parameters(&state, prefix, &reps, &[view], read).unwrap();
        assert_eq!(&loaded[..4], &[17, 0, (-0.0f64).to_bits() as i64, 1]);
        assert!(loaded[4..].iter().all(|&r| r == 0));
        loaded.fill(-42);
    }
    let prefix = register_prefix(&mut storage, 0).unwrap();
    assert_eq!(load_parameters(&state, prefix, &[], &[], |_| panic!()).unwrap(), &[0]);
    assert!(register_prefix(&mut storage, verify::MAX_JIT_REGISTERS + 1).is_err());
}

#[test]
fn failed_publication_keeps_the_previous_native_entry_and_falls_back_once_per_slot() {
    use crate::interpreter::{InterpreterConfig, InterpreterImage};

    if !host_supports_native_jit() {
        return;
    }
    // ENTRY requires an OSR batch. The three other slots are standalone bodies.
    let mut m = (*image(true)).clone();
    let mut add = |name: &str, value| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = 1;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_offset = m.bytecode.len() as u32;
        let code = [I::LoadI { dst: Reg(0), value }, I::Ret { value: Reg(0) }];
        f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
        m.add_function(f)
    };
    let first = add("first", 11);
    let refused = add("refused", 22);
    let last = add("last", 33);
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let mut vm = InterpreterImage::from_linked(Arc::new(m))
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            timeout_ms: 0,
            max_instructions: 0,
            count_instructions: false,
            ..Default::default()
        })
        .unwrap();

    let published = |cache: &JitCache| {
        let JitSlot::Compiled(entry) = &cache.slots[first.0 as usize] else {
            panic!("the original entry must stay installed");
        };
        (entry.entry_ptr(), cache.arena_code_bytes(), cache.arena_mapped_bytes())
    };
    assert_eq!(vm.execute_function(first).unwrap().try_as_i64(), Some(11));
    let original = published(vm.state.baseline_jit().unwrap());
    assert!(original.1 > 0);
    for (id, expected) in [(refused, 22), (ENTRY, 4)] {
        let cache = vm.state.baseline_jit.as_deref_mut().unwrap();
        let before = cache.live_frame_exits();
        cache.arena.reject_next_install = true;
        for _ in 0..2 {
            assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(expected));
            let cache = vm.state.baseline_jit().unwrap();
            assert!(!cache.arena.reject_next_install);
            assert!(matches!(cache.slots[id.0 as usize], JitSlot::Interpreted));
            assert!(cache.loop_groups.is_empty());
            assert_eq!(cache.live_frame_exits(), before);
            assert_eq!(published(cache), original);
        }
        #[cfg(feature = "dispatch_samples")]
        {
            let reason = if id == ENTRY { "osr_install_declined" } else { "arena_failed" };
            let count = vm.state.baseline_jit().unwrap().osr_samples().admissions()
                .filter(|row| row.function_id == id && row.outcome == reason)
                .map(|row| row.attempts)
                .sum::<u64>();
            assert_eq!(count, 1);
        }
        assert_eq!(vm.execute_function(first).unwrap().try_as_i64(), Some(11));
        let cache = vm.state.baseline_jit().unwrap();
        assert_eq!(cache.live_frame_exits().returned, before.returned + 1);
        assert_eq!(published(cache), original);
    }

    // A later installation must still work without reopening the failed span.
    assert_eq!(vm.execute_function(last).unwrap().try_as_i64(), Some(33));
    assert_eq!(vm.execute_function(first).unwrap().try_as_i64(), Some(11));
    let cache = vm.state.baseline_jit().unwrap();
    assert!(matches!(cache.slots[last.0 as usize], JitSlot::Compiled(_)));
    assert_eq!(published(cache).0, original.0);
    assert!(cache.arena_code_bytes() > original.1);
    assert_eq!(cache.live_frame_exits().returned, 5);
}

#[test]
fn live_osr_loop_survives_a_later_publication_failure() {
    use crate::interpreter::{InterpreterConfig, InterpreterImage};

    if !host_supports_native_jit() {
        return;
    }
    let mut vm = InterpreterImage::from_linked(image(true))
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            timeout_ms: 0,
            max_instructions: 0,
            count_instructions: false,
            ..Default::default()
        })
        .unwrap();
    assert_eq!(vm.execute_function(ENTRY).unwrap().try_as_i64(), Some(4));
    let cache = vm.state.baseline_jit.as_mut().unwrap();
    let entry = cache.loop_groups[0].entries[0].entry_ptr;
    let bytes = cache.arena_code_bytes();
    let returned = cache.live_frame_exits().returned;
    assert!(returned > 0);
    cache.arena.reject_next_install = true;
    assert!(cache.arena.allocate(&[0; 16]).is_err());
    assert!(!cache.arena.reject_next_install);
    assert_eq!(vm.execute_function(ENTRY).unwrap().try_as_i64(), Some(4));
    let cache = vm.state.baseline_jit().unwrap();
    assert_eq!(cache.loop_groups[0].entries[0].entry_ptr, entry);
    assert_eq!(cache.arena_code_bytes(), bytes);
    assert_eq!(cache.live_frame_exits().returned, returned + 1);
}

#[test]
fn shared_lowering_is_image_local_and_only_literals_cross_metering() {
    let mut m = VbcModule::new("scalar_site_plan".into());
    let mut add = |name: &str, ops: &[I]| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = 1;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(ops, &mut m.bytecode) as u32;
        m.add_function(f)
    };
    let ops = [
        I::Nop,
        I::LoadI {
            dst: Reg(0),
            value: 42,
        },
        I::Ret { value: Reg(0) },
    ];
    let literal = add("literal", &ops[1..]);
    let leaf = add("leaf", &ops);
    m.header.function_table_count = 2;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let mut normal = verify::ScalarCalls::new(BoundBodies::standalone(&m, &m.typed_facts), false);
    let mut limited = verify::ScalarCalls::new(BoundBodies::standalone(&m, &m.typed_facts), true);
    for cursor in [&mut normal, &mut limited] {
        for _ in 0..2 {
            assert!(matches!(
                cursor.resolve(literal),
                Some(CalleeResolution::ConstGetter {
                    kind: ScalarSlotKind::Int,
                    bits: 42
                })
            ));
        }
    }
    let get_leaf = |calls: &mut verify::ScalarCalls<'_>| match calls.resolve(leaf) {
        Some(CalleeResolution::InlineLeaf(body)) => body,
        other => panic!("unexpected leaf resolution {other:?}"),
    };
    let a = get_leaf(&mut normal);
    let b = get_leaf(&mut normal);
    assert!(std::ptr::eq(&*a, &*b));
    assert_eq!(limited.resolve(leaf), Some(CalleeResolution::Unavailable));
    assert_eq!(normal.resolve(FunctionId(2)), None);
    // Change the same physical declaration with facts from the old body.
    // The next admission must reject even a perfectly valid literal.
    let at = m.functions[literal.0 as usize].bytecode_offset as usize;
    let mut replacement = Default::default();
    encode_instructions_with_fixup(
        &[
            I::LoadI {
                dst: Reg(0),
                value: 43,
            },
            I::Ret { value: Reg(0) },
        ],
        &mut replacement,
    );
    assert_eq!(
        replacement.len(),
        m.functions[literal.0 as usize].bytecode_length as usize
    );
    m.bytecode[at..at + replacement.len()].copy_from_slice(&replacement);
    assert_eq!(
        verify::ScalarCalls::new(BoundBodies::standalone(&m, &m.typed_facts), false)
            .resolve(literal),
        None
    );
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    assert!(matches!(
        verify::ScalarCalls::new(BoundBodies::standalone(&m, &m.typed_facts), true).resolve(literal),
        Some(CalleeResolution::ConstGetter { bits: 43, .. })
    ));
}

#[test]
fn scalar_calls_bind_the_image_and_read_its_own_constant_pool() {
    use crate::{
        interpreter::{InterpreterConfig, InterpreterImage},
        module::Constant,
    };
    let mut module = VbcModule::new("reader_constants".into());
    let key = module.add_constant(Constant::Int(42));
    let mut f = FunctionDescriptor::new(module.intern_string("answer"));
    f.id = ENTRY;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.register_count = 1;
    f.bytecode_length = encode_instructions_with_fixup(
        &[
            I::LoadK {
                dst: Reg(0),
                const_id: key.0,
            },
            I::Ret { value: Reg(0) },
        ],
        &mut module.bytecode,
    ) as u32;
    module.add_function(f);
    module.finalize_header();
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    let instantiate = |m| {
        InterpreterImage::from_linked(Arc::new(m))
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                ..Default::default()
            })
            .unwrap()
    };
    let mut vm = instantiate(module.clone());
    let cache = vm.state.baseline_jit.take().unwrap();
    let bodies = cache.bind_bodies(&vm.state.module).unwrap();
    assert!(bodies.bind(ENTRY).unwrap().admitted());
    let mut calls = verify::ScalarCalls::new(bodies, false);
    assert!(matches!(
        calls.resolve(ENTRY),
        Some(CalleeResolution::ConstGetter { bits: 42, .. })
    ));
    // A pool edit changes the lowering without changing the body digest.
    module.constants[key.0 as usize] = Constant::Int(43);
    module.typed_facts.verify_against(&module).unwrap();
    let other = instantiate(module.clone());
    assert!(cache.bind_bodies(&other.state.module).is_none());
    let second = other
        .state
        .baseline_jit()
        .unwrap()
        .bind_bodies(&other.state.module)
        .unwrap();
    assert!(matches!(
        verify::ScalarCalls::new(second, true).resolve(ENTRY),
        Some(CalleeResolution::ConstGetter { bits: 43, .. })
    ));
    assert!(matches!(
        calls.resolve(ENTRY),
        Some(CalleeResolution::ConstGetter { bits: 42, .. })
    ));
    let _ = Arc::make_mut(&mut vm.state.module);
    assert!(cache.bind_bodies(&vm.state.module).is_none());

    // A public cache and both standalone classifiers recheck supplied
    // evidence, even for the same function ID and a valid instruction stream.
    let mut different_arity = module.clone();
    different_arity.functions[0].params.push(Default::default());
    let different_arity = Arc::new(different_arity);
    let detached = JitCache::new(&different_arity, 1);
    let bound = detached.bind_bodies(&different_arity).unwrap();
    assert_eq!(verify::ScalarCalls::new(bound, false).resolve(ENTRY), None);
    assert!(verify::classify_const_getter(&different_arity, ENTRY, &module.typed_facts).is_none());
    assert!(verify::classify_inline_leaf(&different_arity, ENTRY, &module.typed_facts).is_none());
    let mut bad = module.typed_facts.get(ENTRY).unwrap().clone();
    bad.bytecode_digest[0] ^= 1;
    let mut stale = TypedExecutionFacts::new();
    stale.insert(bad).unwrap();
    assert!(verify::classify_const_getter(&module, ENTRY, &stale).is_none());
    assert!(verify::classify_inline_leaf(&module, ENTRY, &stale).is_none());
    module.typed_facts = stale;
    let stale = Arc::new(module);
    let direct = JitCache::new(&stale, 1);
    let bound = direct.bind_bodies(&stale).unwrap();
    assert!(!bound.bind(ENTRY).unwrap().admitted());
    assert_eq!(verify::ScalarCalls::new(bound, false).resolve(ENTRY), None);
}

#[test]
fn only_the_checked_body_prefix_may_pass_a_root_to_loop_analysis() {
    use crate::interpreter::{InterpreterConfig, InterpreterImage};
    use crate::typed_facts::TypedFactsError;
    let vm = InterpreterImage::from_linked(image(true))
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            ..Default::default()
        })
        .unwrap();
    let module = &vm.state.module;
    let cache = vm.state.baseline_jit().unwrap();
    let bodies = cache.bind_bodies(module).unwrap();
    let mut pending = None;
    // The list constructor prevents whole-body lowering. The loop may
    // still be tried after successful verification of the root binding.
    let mut cold = |_| CalleeResolution::Unavailable;
    assert!(verify::verify_bound_region(bodies, ENTRY, true, &mut pending, &mut cold).is_err());
    assert!(pending.is_some());
    let short = JitCache::new(module, 0);
    let truncated = short.bind_bodies(module).unwrap();
    assert!(matches!(
        verify::verify_bound_region(truncated, ENTRY, true, &mut pending, &mut cold),
        Err(JitRejectReason::InvalidTypedFacts(TypedFactsError::FunctionNotFound(ENTRY)))
    ));
    assert!(pending.is_none());

    let mut altered = (**module).clone();
    let mut bad = altered.typed_facts.get(ENTRY).unwrap().clone();
    bad.bytecode_digest[0] ^= 1;
    altered.typed_facts = TypedExecutionFacts::new();
    altered.typed_facts.insert(bad).unwrap();
    let altered = Arc::new(altered);
    assert!(cache.bind_bodies(&altered).is_none());
    let direct = JitCache::new(&altered, 1);
    for table in [
        direct.bind_bodies(&altered).unwrap(),
        BoundBodies::standalone(module, &altered.typed_facts),
    ] {
        assert!(matches!(
            verify::verify_bound_region(table, ENTRY, true, &mut pending, &mut cold),
            Err(JitRejectReason::InvalidTypedFacts(TypedFactsError::BytecodeDigestMismatch(ENTRY)))
        ));
        assert!(pending.is_none());
    }
    assert!(verify::verify_osr_loop_regions(module, ENTRY, &altered.typed_facts).is_empty());
}
