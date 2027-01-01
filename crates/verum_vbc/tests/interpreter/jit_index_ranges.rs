//! Range proofs belong to a memory access, its incoming edges and its view.
//! All regions below come from real VBC decoding and type verification.
use super::proven_bounds;
use crate::{
    Value,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp as Bin, CompareOp as Cmp, Instruction as I, Reg, UnaryIntOp},
    interpreter::{InterpreterConfig, InterpreterError, InterpreterImage},
    jit::{
        JitPolicy, X86CallingConv, aarch64,
        backend::{compute_branch_pred_counts, view_fixed_len},
        host_supports_native_jit,
        verify::{VerifiedScalarRegion, verify_osr_loop_regions, verify_scalar_region},
        x86_64::emit_region_for_abi,
    },
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{CbgrTier, Mutability, TypeId, TypeRef},
};
use verum_common::{Heap, List};

const F: FunctionId = FunctionId(0);
const XS: Reg = Reg(0);
const YS: Reg = Reg(1);
const COUNTER: Reg = Reg(2);
const LIMIT: Reg = Reg(3);
const SUM: Reg = Reg(4);
const TEST: Reg = Reg(5);
const STRIDE: Reg = Reg(6);
const OFFSET: Reg = Reg(7);
const INDEX: Reg = Reg(8);
const ELEMENT: Reg = Reg(9);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Case {
    Affine,
    Fused,
    Store,
    Bypass,
    StaleTest,
    Rewrite,
    Negative,
    Overflow,
    ByLength,
    NegativeByLength,
    OtherLength,
    Shifted,
}

#[rustfmt::skip]
fn image(length: Option<u64>, case: Case) -> VbcModule {
    let mut m = VbcModule::new("index_ranges".into());
    let mut f = FunctionDescriptor::new(m.intern_string("sum"));
    f.id = F;
    f.register_count = 10;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let mut semantic = List::new();
    for name in ["xs", "ys"] {
        let int = TypeRef::Concrete(TypeId::INT);
        let ty = match length {
            Some(length) => TypeRef::Array { element: Heap::new(int), length },
            None => TypeRef::Instantiated { base: TypeId::LIST, args: [int].into() },
        };
        let access = if case == Case::Store { Mutability::Mutable } else { Mutability::Immutable };
        semantic.push(Some(TypeRef::reference(ty.clone(), access, CbgrTier::Tier0)));
        f.params.push(ParamDescriptor { name: m.intern_string(name), type_ref: ty, ..Default::default() });
        if case != Case::OtherLength {
            break;
        }
    }
    f.semantic_params = Some(semantic);
    let dynamic = matches!(case, Case::ByLength | Case::NegativeByLength | Case::OtherLength | Case::Shifted);
    let mut code = List::new();
    let start = if matches!(case, Case::Negative | Case::NegativeByLength) { -1 } else { 0 };
    code.push(I::LoadI { dst: COUNTER, value: start });
    code.push(I::LoadI { dst: SUM, value: 0 });
    if dynamic {
        let arr = if case == Case::OtherLength { YS } else { XS };
        code.push(I::Len { dst: LIMIT, arr, type_hint: 1 });
    } else {
        let stride = if case == Case::Overflow { 1i64 << 62 } else { 3 };
        code.push(I::LoadI { dst: LIMIT, value: 4 });
        code.push(I::LoadI { dst: STRIDE, value: stride });
        code.push(I::LoadI { dst: OFFSET, value: 1 });
    }
    let header = code.len() as i32;
    if case != Case::Fused {
        code.push(I::CmpI { op: Cmp::Lt, dst: TEST, a: COUNTER, b: LIMIT });
    }
    let exit_jump = code.len();
    code.push(I::Nop);
    let body = code.len() as i32;
    if dynamic {
        let idx = if case == Case::Shifted {
            code.push(I::UnaryI { op: UnaryIntOp::Inc, src: COUNTER, dst: INDEX });
            INDEX
        } else {
            COUNTER
        };
        code.push(I::GetE { arr: XS, idx, dst: ELEMENT });
        code.push(I::UnaryI { op: UnaryIntOp::Inc, src: COUNTER, dst: COUNTER });
    } else {
        // x[1], x[4], x[7], x[10]. The original induction value survives
        // the increment only in INDEX, which is then updated in place.
        code.extend([
            I::Mov { src: COUNTER, dst: INDEX },
            I::UnaryI { op: UnaryIntOp::Inc, src: COUNTER, dst: COUNTER },
            I::BinaryI { op: Bin::Mul, a: INDEX, b: STRIDE, dst: INDEX },
            I::BinaryI { op: Bin::Add, a: INDEX, b: OFFSET, dst: INDEX },
            if case == Case::Store {
                I::SetE { arr: XS, idx: INDEX, value: COUNTER }
            } else {
                I::GetE { arr: XS, idx: INDEX, dst: ELEMENT }
            },
        ]);
    }
    let term = if case == Case::Store { COUNTER } else { ELEMENT };
    code.push(I::BinaryI { op: Bin::Add, a: SUM, b: term, dst: SUM });
    match case {
        Case::Bypass => {
            // The additional backedge admits i == 4 without i < 4.
            code.push(I::JmpCmp { op: Cmp::Eq, a: COUNTER, b: LIMIT, offset: body - code.len() as i32 });
        }
        Case::StaleTest => {
            // Jump directly to JmpNot with i == 4 and the old (3 < 4) flag.
            code.push(I::JmpCmp { op: Cmp::Eq, a: COUNTER, b: LIMIT, offset: exit_jump as i32 - code.len() as i32 });
        }
        Case::Rewrite => code.push(I::LoadI { dst: COUNTER, value: -1 }),
        _ => {}
    }
    code.push(I::Jmp { offset: header - code.len() as i32 });
    let offset = (code.len() - exit_jump) as i32;
    code[exit_jump] = if case == Case::Fused {
        I::JmpCmp { op: Cmp::Ge, a: COUNTER, b: LIMIT, offset }
    } else {
        I::JmpNot { cond: TEST, offset }
    };
    code.push(I::Ret { value: SUM });
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    assert_eq!(m.add_function(f), F);
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

fn region(length: Option<u64>, case: Case) -> VerifiedScalarRegion {
    let m = image(length, case);
    let r = verify_scalar_region(&m, F, &m.typed_facts).unwrap();
    assert!(r.has_backedge);
    assert_eq!(view_fixed_len(&r, 0), length);
    r
}

#[track_caller]
fn read(r: &VerifiedScalarRegion, expected: bool) -> u32 {
    let facts = proven_bounds(r, &compute_branch_pred_counts(r));
    assert!(facts.is_empty() || facts.len() == r.instructions.len());
    let i = r
        .instructions
        .iter()
        .position(|op| matches!(op.instr, I::GetE { .. }))
        .unwrap();
    assert!(!r.instructions[i].deopt_to_tier0);
    assert_eq!(facts.get(i).copied().unwrap_or(false), expected);
    assert_eq!(facts.iter().filter(|&&v| v).count(), usize::from(expected));
    r.instructions[i].pc
}

#[test]
fn a_saved_induction_value_needs_both_bounds_and_every_incoming_edge() {
    for case in [Case::Affine, Case::Fused] {
        read(&region(Some(11), case), true);
        read(&region(Some(10), case), false);
        read(&region(None, case), false);
    }
    read(&region(Some(11), Case::StaleTest), false);
    for case in [Case::Bypass, Case::Rewrite, Case::Negative, Case::Overflow] {
        read(&region(Some(11), case), false);
    }
}

#[test]
fn a_symbolic_bound_requires_the_same_view_and_an_unshifted_index() {
    read(&region(None, Case::ByLength), true);
    for case in [Case::NegativeByLength, Case::OtherLength, Case::Shifted] {
        read(&region(None, case), false);
    }
}

#[test]
fn explicit_views_recheck_fixed_extents_and_keep_dynamic_lengths() {
    use crate::jit::{CompiledScalarRegion, JitArrayView, JitCache, NativeExit};
    use std::sync::Arc;

    if !host_supports_native_jit() {
        return;
    }
    // Keep all storage initialized, even when the advertised length shrinks.
    // Affine reads four indices ending at 10. ByLength sums all live entries.
    let mut backing = List::from_elem(Value::from_i64(1).bits(), 4097);
    for (extent, case) in [(Some(4096), Case::Affine), (None, Case::ByLength)] {
        let m = Arc::new(image(extent, case));
        let direct =
            CompiledScalarRegion::compile(JitPolicy::AllowNative, &m, F, &m.typed_facts).unwrap();
        let mut cache = JitCache::new(&m, 1);
        let cached = cache.get_or_compile(&m, F).unwrap();
        for len in [4096, 10, 4097, 0, 4096] {
            let view = JitArrayView {
                data: if len == 0 && extent.is_none() {
                    std::ptr::null_mut()
                } else {
                    backing.as_mut_ptr()
                },
                len,
            };
            for exit in [
                direct.execute_with_views(&[0], &[view], 5000),
                cached.execute_with_views(&[0], &[view], 5000),
            ] {
                if extent.is_some_and(|n| n != len) {
                    assert!(
                        matches!(exit, Err(InterpreterError::InvalidOperand { .. })),
                        "{exit:?}"
                    );
                } else {
                    let expected = if extent.is_some() { 4 } else { len as i64 };
                    assert!(
                        matches!(exit, Ok(NativeExit::Returned { value, .. }) if value == expected),
                        "{exit:?}"
                    );
                }
            }
        }
        assert!(crate::jit::check_explicit_views(cached.view_params(), &[]).is_err());
    }
}

// Re-verify each CFG with the original borrowed Int array signature.
fn flow(width: u16, code: &[I]) -> VerifiedScalarRegion {
    let mut m = image(Some(1), Case::Affine);
    m.bytecode.clear();
    m.functions[0].register_count = width;
    m.functions[0].bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    verify_scalar_region(&m, F, &m.typed_facts).unwrap()
}

#[test]
fn exceeding_saved_cells_discards_even_a_proof_before_the_first_join() {
    const WIDTH: u16 = 128;
    let targets = super::MAX_SAVED_CELLS / usize::from(WIDTH);
    let mut code = List::new();
    code.push(I::LoadI {
        dst: INDEX,
        value: 0,
    });
    code.push(I::GetE {
        arr: XS,
        idx: INDEX,
        dst: ELEMENT,
    });
    for _ in 0..targets {
        code.push(I::JmpCmp {
            op: Cmp::Eq,
            a: INDEX,
            b: ELEMENT,
            offset: 2,
        });
        code.push(I::Nop);
    }
    code.push(I::Ret { value: ELEMENT });
    let fits = flow(WIDTH, &code);
    let incoming = compute_branch_pred_counts(&fits);
    let rows = incoming.iter().filter(|&&n| n != 0).count();
    assert_eq!(
        rows * usize::from(fits.register_count),
        super::MAX_SAVED_CELLS
    );
    read(&fits, true);
    // Identical instructions and edges. One more register per saved row.
    let wide = flow(WIDTH + 1, &code);
    assert_eq!(fits.bytecode_digest, wide.bytecode_digest);
    assert_eq!(compute_branch_pred_counts(&wide), incoming);
    assert!(rows * usize::from(wide.register_count) > super::MAX_SAVED_CELLS);
    assert!(proven_bounds(&wide, &incoming).is_empty());
}

#[test]
#[rustfmt::skip]
fn backward_edges_revoke_optimistic_reads_before_the_pass_limit() {
    // Read slot zero to choose the path. One side reaches the second access
    // directly. The other overwrites INDEX with -1 and reaches that same
    // access through one earlier jump per pass in lexical traversal order.
    let analyze = |edges: usize, late: i64| {
        let mut code = List::new();
        code.extend([
            I::LoadI { dst: INDEX, value: 0 },
            I::GetE { arr: XS, idx: INDEX, dst: ELEMENT },
            I::JmpCmp { op: Cmp::Eq, a: ELEMENT, b: INDEX, offset: edges as i32 + 2 },
            I::GetE { arr: XS, idx: INDEX, dst: ELEMENT },
            I::Ret { value: ELEMENT },
        ]);
        for j in 1..edges {
            code.push(I::Jmp { offset: if j == 1 { -2 } else { -1 } });
        }
        code.push(I::LoadI { dst: INDEX, value: late });
        code.push(I::Jmp { offset: -2 });
        let r = flow(10, &code);
        let back = r.instructions.iter().filter(|i| matches!(i.branch_target, Some((_, _, true)))).count();
        assert_eq!(back, edges);
        proven_bounds(&r, &compute_branch_pred_counts(&r))
    };
    // The final pass must witness stability. The first read remains valid.
    let settled = analyze(super::MAX_PASSES - 1, -1);
    assert!(settled[1]);
    assert!(!settled[3]);
    // On the last pass, -1 still changes the earlier input. A transfer
    // of zero to the identical destination already agrees with that input.
    assert!(analyze(super::MAX_PASSES, -1).is_empty());
    assert!(analyze(super::MAX_PASSES, 0)[3]);
}

#[test]
fn osr_must_not_inherit_the_preheader_proof() {
    let m = image(Some(11), Case::Affine);
    let full = verify_scalar_region(&m, F, &m.typed_facts).unwrap();
    let pc = read(&full, true);
    let loops = verify_osr_loop_regions(&m, F, &m.typed_facts);
    assert_eq!(loops.len(), 1);
    let loop_ = &loops[0];
    assert!(
        loop_
            .live_in_scalars
            .iter()
            .any(|&(reg, _)| reg == COUNTER.0)
    );
    assert_eq!(read(&loop_.region, false), pc);
}

#[test]
fn only_the_range_guard_disappears_for_a_verified_fixed_extent() {
    let safe = region(Some(11), Case::Affine);
    let short = region(Some(10), Case::Affine);
    assert_eq!(safe.bytecode_digest, short.bytecode_digest);
    let pc = read(&safe, true);
    assert_eq!(read(&short, false), pc);
    for metered in [false, true] {
        let emit = |r: &VerifiedScalarRegion| {
            [
                aarch64::emit_region(r, metered).unwrap(),
                emit_region_for_abi(r, metered, X86CallingConv::SysV),
                emit_region_for_abi(r, metered, X86CallingConv::Win64),
            ]
        };
        for (smaller, guarded) in emit(&safe).into_iter().zip(emit(&short)) {
            for code in [&smaller, &guarded] {
                assert!(code.pc_map.iter().any(|p| p.vbc_pc == pc));
                assert!(
                    code.deopt_pcs.contains(&pc),
                    "GetE still checks the element tag"
                );
            }
            assert!(smaller.code.len() < guarded.code.len());
            // A second guard adds a hot comparison and branch. The return,
            // cold recovery and epilogue keep the same size on all ABIs.
            let suffix = |code: &crate::jit::EmittedCode| {
                code.code.len() - code.pc_map.last().unwrap().native_offset as usize
            };
            assert_eq!(suffix(&smaller), suffix(&guarded));
        }
    }
}

#[test]
fn adjacent_exits_must_agree_on_status_pc_and_all_dirty_values() {
    use crate::jit::backend::{
        ColdExit, STATUS_DEOPT_TO_TIER0 as DEOPT, STATUS_FUEL_EXHAUSTED as FUEL,
    };
    let mut exits = ColdExit::default();
    let a = [(INDEX, 10_i64), (SUM, 12)];
    let b = [(INDEX, 10_i64), (SUM, 13)];
    assert_eq!(exits.reuse(31, DEOPT, &a, 100), None);
    assert_eq!(exits.reuse(31, DEOPT, &a, 120), Some(100));
    assert_eq!(exits.reuse(31, DEOPT, &b, 120), None);
    assert_eq!(exits.reuse(31, FUEL, &b, 140), None);
    assert_eq!(exits.reuse(32, FUEL, &b, 160), None);
    assert_eq!(exits.reuse(31, DEOPT, &a, 180), None);
}

#[test]
fn bounds_and_tag_exits_restore_the_same_prefix_before_the_fourth_read() {
    use crate::jit::{
        JitArrayView, NativeViews, STATUS_DEOPT_TO_TIER0, STATUS_FUEL_EXHAUSTED, emit_host_region,
        exec_mem::ExecCodeArena, run_native_window,
    };
    if !host_supports_native_jit() {
        return;
    }
    let r = region(None, Case::Affine);
    let read_pc = read(&r, false);
    let header = r.instructions[5].pc;
    for metered in [false, true] {
        let code = emit_host_region(&r, metered).unwrap();
        let mut arena = ExecCodeArena::new();
        let ptr = arena.allocate(&code.code).unwrap();
        // After reads 1, 4 and 7, either run out of fuel on the backedge,
        // fail the extent check, or read a non-Int at in-bounds index 10.
        for (len, fuel) in [(11, 2), (10, 4), (11, 4)] {
            let mut data: [u64; 11] = std::array::from_fn(|i| Value::from_i64(i as i64).bits());
            if len == 11 {
                data[10] = Value::from_f64(-1.25).bits();
            }
            let views = [JitArrayView {
                data: data.as_mut_ptr(),
                len,
            }];
            let mut regs = List::from_elem(0_i64, usize::from(r.register_count));
            let mut retired = 0;
            let exit = run_native_window(
                ptr.as_ptr() as usize,
                &mut regs,
                NativeViews::Fixed(&views),
                fuel,
                &mut retired,
            )
            .unwrap();
            let (status, pc, left, charged, counter) = if fuel == 2 {
                (STATUS_FUEL_EXHAUSTED, header, 0, 32, 3)
            } else {
                assert_eq!(regs[usize::from(INDEX.0)], 10);
                (STATUS_DEOPT_TO_TIER0, read_pc, 1, 38, 4)
            };
            assert_eq!(
                (exit.status, exit.vbc_pc, exit.remaining_fuel),
                (status, pc, left)
            );
            assert_eq!(retired, if metered { charged } else { 0 });
            assert_eq!(regs[usize::from(COUNTER.0)], counter);
            assert_eq!(regs[usize::from(SUM.0)], 12);
        }
    }
}

#[test]
fn fixed_and_dynamic_loops_match_tier_zero_on_reentry_and_deopt() {
    if !host_supports_native_jit() {
        return;
    }
    for (length, case) in [
        (Some(11), Case::Affine),
        (Some(11), Case::Fused),
        (Some(10), Case::Affine),
        (None, Case::ByLength),
    ] {
        let vm = |jit_policy| {
            InterpreterImage::from_linked(image(length, case).into())
                .unwrap()
                .instantiate(InterpreterConfig {
                    jit_policy,
                    max_instructions: 1000,
                    timeout_ms: 0,
                    count_instructions: false,
                    ..Default::default()
                })
                .unwrap()
        };
        let mut native = vm(JitPolicy::AllowNative);
        let mut tier0 = vm(JitPolicy::Disabled);
        // An out-of-line integer forces deopt after the last valid index
        // has been computed. Re-enter the same VM with an inline integer.
        for last in [10i64, 1i64 << 50, -3] {
            let n = length.unwrap_or(11) as usize;
            let mut values: [Value; 11] = std::array::from_fn(|i| Value::from_i64(i as i64));
            values[10] = Value::from_i64(last);
            let mut cost = None;
            for runner in [&mut tier0, &mut native] {
                let xs = runner.alloc_list(&values[..n]).unwrap();
                let start = runner.state.global_instruction_count;
                let result = runner.execute_function_with_args(F, &[xs]);
                let steps = runner.state.global_instruction_count - start;
                assert_eq!(*cost.get_or_insert(steps), steps, "{case:?}, {length:?}");
                if n == 10 {
                    assert!(
                        matches!(
                            result,
                            Err(InterpreterError::IndexOutOfBounds {
                                index: 10,
                                length: 10
                            })
                        ),
                        "{case:?} {result:?}"
                    );
                } else {
                    let prefix = if case == Case::ByLength { 45 } else { 12 };
                    assert_eq!(result.unwrap().as_i64(), prefix + last);
                }
            }
        }
        let exits = native.state.baseline_jit().unwrap().live_frame_exits();
        if length != Some(10) {
            assert!(exits.returned > 0, "{case:?} {exits:?}");
        }
        assert!(exits.deoptimized > 0, "{case:?} {length:?} {exits:?}");
    }
}

#[test]
fn affine_stores_keep_the_exact_prefix_on_limit_or_bounds_failure() {
    use InterpreterError::{IndexOutOfBounds, InstructionLimitExceeded};
    for n in [10usize, 11] {
        let extent = Some(n as u64);
        let r = region(extent, Case::Store);
        let (at, store) = r
            .instructions
            .iter()
            .enumerate()
            .find(|(_, op)| matches!(op.instr, I::SetE { .. }))
            .unwrap();
        let facts = proven_bounds(&r, &compute_branch_pred_counts(&r));
        assert!(!store.deopt_to_tier0);
        assert_eq!(facts.get(at).copied().unwrap_or(false), n == 11);
        // Five setup steps, three complete laps of nine, then six
        // instructions before the attempted fourth store (step 39).
        for limit in [38, 39, 128] {
            let run = |jit_policy| {
                let mut vm = InterpreterImage::from_linked(image(extent, Case::Store).into())
                    .unwrap()
                    .instantiate(InterpreterConfig {
                        jit_policy,
                        timeout_ms: 0,
                        max_instructions: limit,
                        count_instructions: false,
                        ..Default::default()
                    })
                    .unwrap();
                let xs = vm.alloc_list(&[Value::from_i64(-1); 11][..n]).unwrap();
                let result = vm.execute_function_with_args(F, &[xs]);
                let pc = vm.state.call_stack.current().map(|f| f.pc);
                let steps = vm.state.global_instruction_count;
                let expected = if limit == 38 || (limit == 39 && n == 11) {
                    assert!(
                        matches!(result, Err(InstructionLimitExceeded { count, limit: cap })
                        if count == limit + 1 && cap == limit)
                    );
                    (
                        limit + 1,
                        Some(if limit == 38 { store.pc } else { store.next_pc }),
                    )
                } else if n == 10 {
                    assert!(matches!(
                        result,
                        Err(IndexOutOfBounds {
                            index: 10,
                            length: 10
                        })
                    ));
                    (39, Some(store.next_pc))
                } else {
                    assert_eq!(result.unwrap().try_as_i64(), Some(10));
                    (44, None)
                };
                assert_eq!((steps, pc), expected, "{jit_policy:?} {n} {limit}");
                if limit == 128
                    && jit_policy == JitPolicy::AllowNative
                    && host_supports_native_jit()
                {
                    let exits = vm.state.baseline_jit().unwrap().live_frame_exits();
                    assert!(if n == 11 {
                        exits.returned > 0
                    } else {
                        exits.deoptimized > 0
                    });
                }
                let row = vm.state.list_elements(xs).unwrap();
                let mut expected = [-1; 11];
                for k in 0..if limit > 38 && n == 11 { 4 } else { 3 } {
                    expected[k * 3 + 1] = k as i64 + 1;
                }
                assert_eq!(row.len(), n);
                for (word, want) in row.iter().zip(expected) {
                    assert_eq!(word.try_as_i64(), Some(want));
                }
                (steps, pc)
            };
            assert_eq!(
                run(JitPolicy::AllowNative),
                run(JitPolicy::Disabled),
                "len={n} limit={limit}"
            );
        }
    }
}

#[test]
fn one_plan_removes_proven_length_uses_but_keeps_data_and_unproven_guards() {
    use crate::jit::backend::{LoopGprAlloc, NativePlan, NativeTarget};
    // Length 4096 cannot use the short immediate. Leave enough registers
    // for every candidate so a missing length pin cannot be a ranking tie.
    for cvt_fi_clears_cache in [false, true] {
        for case in [Case::Affine, Case::Store, Case::Negative] {
            let r = region(Some(4096), case);
            let plan = NativePlan::build(
                &r,
                NativeTarget {
                    gprs: 16,
                    floats: 0,
                    cvt_fi_clears_cache,
                },
            );
            let index = r
                .instructions
                .iter()
                .position(|op| matches!(op.instr, I::GetE { .. } | I::SetE { .. }))
                .unwrap();
            let proven = case != Case::Negative;
            assert_eq!(plan.index_bounds.proven(index), proven);
            assert!(!plan.index_bounds.proven(r.instructions.len()));
            assert!(plan.loop_plan.gprs.contains(&LoopGprAlloc::ViewData(0)));
            assert_eq!(
                plan.loop_plan.gprs.contains(&LoopGprAlloc::ViewLen(0)),
                !proven
            );
        }
    }
}
