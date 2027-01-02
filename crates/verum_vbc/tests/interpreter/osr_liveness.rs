//! Per-instruction liveness and register kinds at OSR boundaries.
use super::{
    FullIndex, MAX_JIT_INSTRUCTIONS, MAX_JIT_REGISTERS, ScalarSlotKind as K, compute_function_liveness,
    loop_header_liveness, verify_osr_loop_regions,
};
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{TypeId, TypeRef},
};
use verum_common::List;

#[test]
fn forward_kinds_reset_sparse_rows_and_only_fill_unknown_slots() {
    use super::{
        ForwardKinds,
        OsrEntryKind::{Bool, Float, Int},
    };
    let tail = MAX_JIT_INSTRUCTIONS - 1;
    let mut rows = ForwardKinds::new(MAX_JIT_INSTRUCTIONS, 3, 3);
    for (a, b) in [(tail, 1), (1, tail), (tail, 1)] {
        rows.start(&[None, Some(Int), None]);
        assert_eq!(rows.row(0), &[None, Some(Int), None]);
        let base = rows.cells.as_slice().as_ptr();
        assert!(rows.merge(a, &[None; 3]));
        assert_eq!(rows.row(a), &[None; 3]);
        assert!(rows.merge(b, &[Some(Int), Some(Float), None]));
        assert!(rows.merge(a, &[Some(Bool), None, Some(Int)]));
        assert!(!rows.merge(a, &[Some(Float), None, None]));
        assert!(rows.merge(0, &[Some(Float), Some(Bool), None]));
        assert_eq!(rows.row(a), &[Some(Bool), None, Some(Int)]);
        assert_eq!(rows.row(b), &[Some(Int), Some(Float), None]);
        assert_eq!(rows.row(0), &[Some(Float), Some(Int), None]);
        assert_eq!(rows.cells.len(), 9);
        assert_eq!(base, rows.cells.as_slice().as_ptr());
    }
}

#[test]
fn full_indices_preserve_zero_boundaries_and_relocated_byte_pcs() {
    let last = MAX_JIT_INSTRUCTIONS - 1;
    assert_eq!(std::mem::size_of::<Option<FullIndex>>(), 2);
    assert!(FullIndex::new(MAX_JIT_INSTRUCTIONS).is_none());
    assert!(FullIndex::new(usize::MAX).is_none());

    let mut body = List::new();
    assert!(FullIndex::resolve(&body, 0).is_none());
    for i in 0..last as u32 {
        body.push((i * 3, i * 3 + 3, I::RetV));
    }
    body.push((32_000, 32_001, I::RetV));
    let lookup = |body: &[(u32, u32, I)], pc| FullIndex::resolve(body, pc).map(FullIndex::get);
    assert_eq!(lookup(&body, 0), Some(0));
    assert_eq!(lookup(&body, 32_000), Some(last));
    for invalid in [-1, 1, 2, 31_999, 32_001, 1_i64 << 32] {
        assert_eq!(lookup(&body, invalid), None);
    }
    // No stale address or row can survive removal of a portable gap.
    body.retain(|(pc, _, _)| !matches!(*pc, 3 | 6));
    assert_eq!(lookup(&body, 3), None);
    assert_eq!(lookup(&body, 6), None);
    assert_eq!(lookup(&body, 9), Some(1));
    assert_eq!(lookup(&body, 32_000), Some(last - 2));
}

#[test]
fn inspected_control_edges_match_relocation_order_without_mutating_switch_cases() {
    let mut ops = [
        I::Jmp { offset: 23 },
        I::TryBegin { handler_offset: -12 },
        I::Guard { reg: Reg(2), expected_type: 1, deopt_offset: -7 },
        I::CtxProvide { ctx_type: 1, value: Reg(2), body_offset: 6 },
        I::Switch { value: Reg(1), default_offset: 4, cases: vec![(0, -21), (7, 9)] },
        I::RetV,
    ];
    let read = |ops: &[I]| {
        let mut seen = List::new();
        for op in ops {
            crate::bytecode::visit_control_offsets(op, |offset| seen.push(offset));
        }
        seen
    };
    let before = read(&ops);
    assert_eq!(before.as_slice(), &[23, -12, -7, 6, 4, -21, 9]);
    for op in &mut ops {
        crate::bytecode::map_control_offsets(op, |offset| offset + 1);
    }
    assert_eq!(read(&ops).as_slice(), &[24, -11, -6, 7, 5, -20, 10]);
}

#[test]
fn backedge_propagates_only_its_successors_across_passes() {
    // PC 3 reaches the uses at PC 0 on the second backwards pass. Neither
    // of its adjacent returns is a successor, even on later passes.
    let decoded = [
        (
            0,
            1,
            I::JmpIf {
                cond: Reg(0),
                offset: 2,
            },
        ),
        (1, 2, I::Ret { value: Reg(1) }),
        (2, 3, I::Ret { value: Reg(2) }),
        (3, 4, I::Jmp { offset: -4 }),
        (4, 5, I::Ret { value: Reg(3) }),
    ];
    let targets = [FullIndex::new(3), None, None, FullIndex::new(0), None];
    let live = compute_function_liveness(&decoded, &targets, 4);
    let live: List<[bool; 4]> = live
        .iter()
        .map(|row| std::array::from_fn(|r| row.contains(r)))
        .collect();
    assert_eq!(live[0], [true, true, false, false]);
    assert_eq!(live[1], [false, true, false, false]);
    assert_eq!(live[2], [false, false, true, false]);
    assert_eq!(live[3], live[0]);
    assert_eq!(live[4], [false, false, false, true]);
}

#[test]
fn a_reused_temporary_has_separate_kinds_and_no_live_in() {
    let temp = Reg(MAX_JIT_REGISTERS - 1);
    let high = usize::from(temp.0);
    for valid in [true, false] {
        let mut module = VbcModule::new("osr_liveness".into());
        let mut f = FunctionDescriptor::new(module.intern_string("advance"));
        f.id = FunctionId(0);
        f.register_count = MAX_JIT_REGISTERS;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        let body = [
            I::LoadI {
                dst: Reg(0),
                value: 0,
            },
            I::LoadI {
                dst: Reg(1),
                value: 3,
            },
            I::JmpCmp {
                op: CompareOp::Ge,
                a: Reg(0),
                b: Reg(1),
                offset: 6,
            },
            I::LoadTrue { dst: temp },
            I::Not {
                dst: temp,
                src: temp,
            },
            if valid {
                I::LoadI {
                    dst: temp,
                    value: 1,
                }
            } else {
                I::Nop
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(0),
                a: Reg(0),
                b: temp,
            },
            I::Jmp { offset: -5 },
            I::Ret { value: Reg(0) },
        ];
        f.bytecode_length = encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
        let id = module.add_function(f);
        module.header.function_table_count = 1;
        module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
        assert!(module.typed_facts.get(id).is_some());
        let loops = verify_osr_loop_regions(&module, id, &module.typed_facts);
        if !valid {
            // The missing second definition leaves a Bool at the integer add.
            assert!(loops.is_empty());
            continue;
        }
        assert_eq!(loops.len(), 1);
        let plan = &loops[0];
        assert_eq!(plan.live_in_scalars.as_slice(), &[(0, K::Int), (1, K::Int)]);
        let region = &plan.region;
        assert_eq!(region.slot_kinds[high], K::Dead);
        assert_eq!(region.slot_kinds_at_pc(plan.entry_pc)[high], K::Unknown);
        assert_eq!(region.instructions[2].in_slot_kinds[high], K::Bool);
        assert_eq!(region.instructions[4].in_slot_kinds[high], K::Int);
        assert_eq!(region.slot_kinds_at_pc(plan.exit_pcs[0])[high], K::Unknown);
    }
}

// Independent, synchronous boolean equations for the scalar CFG below.
// Evaluate every register across every word boundary, including reads of
// the old value at a read-modify-write. No verifier def/use helpers here.
fn scalar_reference(
    body: &[(u32, u32, I)],
    succs: &[[Option<usize>; 2]],
    deopt: &[bool],
    width: usize,
) -> List<List<bool>> {
    let mut rows = List::from_elem(List::from_elem(false, width), body.len());
    loop {
        let prior = rows.clone();
        for (i, (_, _, op)) in body.iter().enumerate() {
            if deopt[i] {
                continue;
            }
            for r in 0..width {
                let reg = Reg(r as u16);
                let (read, written) = match *op {
                    I::Jmp { .. } => (false, false),
                    I::JmpCmp { a, b, .. } => (reg == a || reg == b, false),
                    I::LoadI { dst, .. } => (false, reg == dst),
                    I::Mov { dst, src } => (reg == src, reg == dst),
                    I::BinaryI { dst, a, b, .. } => (reg == a || reg == b, reg == dst),
                    I::Ret { value } => (reg == value, false),
                    _ => panic!("unexpected fixture opcode"),
                };
                let after = succs[i].iter().flatten().any(|&s| prior[s][r]);
                rows[i][r] = read || (!written && after);
            }
        }
        if prior == rows {
            return rows;
        }
    }
}

#[test]
fn borrowed_loop_edges_match_dense_rows_and_liveness_inputs() {
    use super::LoopGraph;

    // The dense builder packed a lone branch into the first free slot.
    // Worklists consume its flattened order; Flow needs a canonical pair.
    fn dense(
        i: usize,
        start: usize,
        len: usize,
        fall: bool,
        target: Option<usize>,
        cold: bool,
    ) -> [Option<usize>; 2] {
        let mut row = [None; 2];
        if !cold {
            let falls = fall && i + 1 < len;
            if falls {
                row[0] = Some(i + 1);
            }
            if let Some(t) = target
                && (start..start + len).contains(&t)
                && row[0] != Some(t - start)
            {
                row[usize::from(falls)] = Some(t - start);
            }
        }
        row
    }

    // Rotate targets so each row sees every local destination, no branch
    // and either external edge when present. PCs need not be contiguous.
    for len in 1..=6 {
        let last = MAX_JIT_INSTRUCTIONS - len;
        for start in [0, 1, last - 1, last] {
            let end = start + len;
            let first = start.saturating_sub(1);
            let limit = (end + 1).min(MAX_JIT_INSTRUCTIONS);
            let choices = limit - first + 1;
            for phase in 0..2 * choices {
                let dest = |i: usize| {
                    let t = first + (phase / 2 + i) % choices;
                    (t < limit).then_some(t)
                };
                let fall = |i: usize| (phase + i) & 1 == 0;
                let targets: List<_> = (0..len).map(|i| dest(i).and_then(FullIndex::new)).collect();
                let body: List<_> = (0..len)
                    .map(|i| {
                        let pc = 5 * (start + i) as u32;
                        let next = pc + 2;
                        let op = match (fall(i), dest(i).map(|t| 5 * t as i32 - next as i32)) {
                            (true, None) => I::Nop,
                            (false, None) => I::Ret { value: Reg(0) },
                            (true, Some(offset)) => I::JmpIf { cond: Reg(0), offset },
                            (false, Some(offset)) => I::Jmp { offset },
                        };
                        (pc, next, op)
                    })
                    .collect();
                for mask in 0..1usize << len {
                    let deopt: List<_> = (0..len).map(|i| mask & (1 << i) != 0).collect();
                    let graph = LoopGraph { start, body: &body, targets: &targets, deopt: &deopt };
                    for i in 0..len {
                        let old = dense(i, start, len, fall(i), dest(i), deopt[i]);
                        let new = graph.successors(i);
                        assert!(new.into_iter().flatten().eq(old.into_iter().flatten()));
                        let expected = if old[0] == Some(i + 1) { old } else { [None, old[0]] };
                        assert_eq!(new, expected, "start={start} len={len} i={i} phase={phase} mask={mask}");
                    }
                }
            }
        }
    }
}

#[test]
fn packed_liveness_matches_boolean_fixed_point_across_word_boundaries() {
    let succs = [
        [Some(1), Some(6)],
        [Some(2), None],
        [Some(3), Some(5)],
        [Some(4), None],
        [Some(5), None],
        [Some(0), None],
        [None, None],
    ];
    let targets = [FullIndex::new(6), None, FullIndex::new(5), None, None, FullIndex::new(0), None];
    for width in [1, 4, 63, 64, 65, 127, 128, 129, 191, 192, 193, 255, 256] {
        let high = Reg((width - 1) as u16);
        let mid = Reg((width / 2) as u16);
        let read = Reg((width / 3) as u16);
        let body = [
            (
                0,
                1,
                I::JmpCmp {
                    op: CompareOp::Ge,
                    a: Reg(0),
                    b: high,
                    offset: 5,
                },
            ),
            (1, 2, I::LoadI { dst: mid, value: 0 }),
            (
                2,
                3,
                I::JmpCmp {
                    op: CompareOp::Ne,
                    a: mid,
                    b: Reg(0),
                    offset: 2,
                },
            ),
            (
                3,
                4,
                I::BinaryI {
                    op: BinaryIntOp::Add,
                    dst: read,
                    a: read,
                    b: mid,
                },
            ),
            (
                4,
                5,
                I::Mov {
                    src: read,
                    dst: high,
                },
            ),
            (5, 6, I::Jmp { offset: -6 }),
            (
                6,
                7,
                I::Ret {
                    value: Reg((width - 1) as u16 / 4),
                },
            ),
        ];
        let live = compute_function_liveness(&body, &targets, width);
        let expected = scalar_reference(&body, &succs, &[false; 7], width);
        for i in 0..body.len() {
            for r in 0..width {
                assert_eq!(
                    live[i].contains(r),
                    expected[i][r],
                    "width {width} pc {i} r{r}"
                );
            }
        }
        for cold in [false, true] {
            let mut deopt = [false; 7];
            deopt[6] = true; // interpreter-only return
            deopt[3] = cold;
            let mut reachable = [true; 7];
            reachable[4] = !cold;
            let expected = scalar_reference(&body, &succs, &deopt, width);
            let graph = super::LoopGraph { start: 0, body: &body, targets: &targets, deopt: &deopt };
            let header = loop_header_liveness(&graph, &reachable, width);
            for r in 0..width {
                assert_eq!(
                    header.contains(r),
                    expected[0][r],
                    "width {width} cold {cold} r{r}"
                );
            }
        }
    }
}

#[test]
fn handler_union_survives_kills_duplicates_and_late_discovery() {
    // PC 0 is visited last in the first pass. The call overwrites r64 only
    // on success. Both destinations are required on the exceptional path.
    let body = [
        (0, 1, I::Ret { value: Reg(64) }),
        (1, 2, I::TryBegin { handler_offset: -2 }),
        (2, 3, I::TryBegin { handler_offset: 3 }),
        (3, 4, I::TryBegin { handler_offset: -4 }),
        (
            4,
            5,
            I::Call {
                dst: Reg(64),
                func_id: 1,
                args: Default::default(),
            },
        ),
        (5, 6, I::RetV),
        (6, 7, I::Ret { value: Reg(255) }),
    ];
    let live = compute_function_liveness(&body, &[None; 7], 256);
    for row in &live {
        for r in 0..256 {
            assert_eq!(row.contains(r), matches!(r, 64 | 255));
        }
    }
    // An unresolvable handler keeps every slot in the window live.
    let mut body = body;
    body[2].2 = I::TryBegin { handler_offset: 4 };
    for width in [1, 63, 64, 65, 127, 128, 129, 255, 256] {
        let live = compute_function_liveness(&body, &[None; 7], width);
        for row in &live {
            for r in 0..256 {
                assert_eq!(row.contains(r), r < width, "width {width} r{r}");
            }
        }
    }
}

#[test]
fn maximum_body_uses_one_bounded_register_set_per_instruction() {
    let n = MAX_JIT_INSTRUCTIONS;
    let hi = Reg(MAX_JIT_REGISTERS - 1);
    let mut body: List<_> = (0..n as u32).map(|pc| (pc, pc + 1, I::Nop)).collect();
    body[n / 2].2 = I::LoadI { dst: hi, value: 7 };
    body[n - 1].2 = I::Ret { value: hi };
    let targets = List::from_elem(None, n);
    let live =
        compute_function_liveness(&body, &targets, usize::from(MAX_JIT_REGISTERS));
    assert_eq!(live.len(), n);
    assert_eq!(std::mem::size_of_val(live.as_slice()), n * 32);
    for (i, row) in live.iter().enumerate() {
        assert_eq!(row.contains(usize::from(hi.0)), i > n / 2);
        assert!(!row.contains(0));
    }
}

#[test]
fn pack_keeps_every_source_word_including_the_old_destination() {
    let body = [(
        0,
        1,
        I::Pack {
            dst: Reg(128),
            src_start: Reg(1),
            count: 255,
        },
    )];
    let live = compute_function_liveness(&body, &[None], 256);
    for r in 0..256 {
        assert_eq!(live[0].contains(r), r != 0);
    }
}

#[test]
fn fixed_ownership_envelopes_preserve_inputs_and_reject_incomplete_reads() {
    use crate::instruction::{MemSubOpcode, TextSubOpcode};
    let check = |op| {
        let live = compute_function_liveness(&[(0, 1, op)], &[None], 6);
        std::array::from_fn::<_, 6, _>(|r| live[0].contains(r))
    };
    let adopt = |operands| I::TextExtended {
        sub_op: TextSubOpcode::AdoptOwned.to_byte(),
        operands,
    };
    let replace = |operands| I::MemExtended {
        sub_op: MemSubOpcode::Replace.to_byte(),
        operands,
    };
    assert_eq!(check(adopt(vec![4, 1, 5, 2])), [false, true, true, false, true, true]);
    assert_eq!(check(replace(vec![3, 5, 1])), [false, true, false, true, false, true]);
    assert_eq!(check(adopt(vec![4, 1, 5])), [true; 6]);
    assert_eq!(check(replace(vec![3, 5, 1, 0])), [true; 6]);
    assert_eq!(check(replace(vec![3, 6, 1])), [true; 6]);
}

#[test]
fn atomic_sites_share_one_recovery_record_and_demote_only_complete_spans() {
    use super::{OsrDirectMethodSite, Sites, Step};
    use crate::interpreter::dispatch_table::handlers::map_probe::DirectMethodKind;
    use crate::jit::runtime_bridge::DirectMethodEntry;
    let mut sites = Sites::new(MAX_JIT_INSTRUCTIONS);
    assert_eq!(sites.at(0), Step::Plain);
    let mut cold = [false, true, false];
    assert!(!sites.demote(0, &mut cold));
    assert_eq!(cold, [false, true, false]);
    let start = MAX_JIT_INSTRUCTIONS - 8;
    sites.record_borrow(start, Reg(53));
    assert_eq!(sites.at(start + 2), Step::Deref(Reg(53)));
    for (offset, len) in [(3usize, 2usize), (5, 3)] {
        let first = start + offset;
        let last = first + len - 1;
        let kind = if len == 2 {
            DirectMethodKind::MapGet {
                map_tid: TypeId(500),
                maybe_tid: TypeId(501),
            }
        } else {
            DirectMethodKind::MapInsert {
                map_tid: TypeId(500),
                maybe_tid: TypeId(501),
            }
        };
        sites.record_method(OsrDirectMethodSite {
            resume_idx: first,
            call_idx: last,
            end_idx: last,
            entry: DirectMethodEntry {
                kind,
                fusion: crate::jit::runtime_bridge::DirectMethodFusion::Single,
                val_kind: K::Int,
                recv_reg: 1,
                arg0_reg: 2,
                resume_pc: first as u32 * 7,
                call_pc: last as u32 * 7,
                step_count: len as u8,
            },
        });
        for index in first..=last {
            let entry = sites.method(index).unwrap();
            assert!(std::ptr::eq(entry, sites.call(last).unwrap()));
            assert_eq!(entry.entry.kind, kind);
            assert_eq!(sites.call(index).is_some(), index == last);
        }
    }
    for span in [0..3, 3..5, 5..8] {
        for i in span.clone() {
            let mut cold = [false; 8];
            cold[i] = true;
            assert!(sites.demote(start, &mut cold));
            assert_eq!(cold, std::array::from_fn(|k| span.contains(&k)));
        }
    }
    let mut cut = [false, true];
    assert!(!sites.demote(start + 6, &mut cut));
    assert!(!sites.demote(start, &mut cut));
    assert_eq!(cut, [false, true]);
}

#[test]
fn use_walk_retains_popped_pairs_and_resets_across_registers() {
    use super::{LoopGraph, UseWalk};
    let len = MAX_JIT_INSTRUCTIONS;
    let width = usize::from(MAX_JIT_REGISTERS);
    let mut body: List<_> = (0..len as u32).map(|i| (i, i + 1, I::Nop)).collect();
    body[0].2 = I::JmpIf {
        cond: Reg(0),
        offset: len as i32 - 2,
    };
    body[len - 1].2 = I::Jmp {
        offset: -(len as i32),
    };
    let mut targets = List::from_elem(None, len);
    targets[0] = FullIndex::new(len - 1);
    targets[len - 1] = FullIndex::new(0);
    let mut deopt = List::from_elem(false, len);
    deopt[2] = true;
    let graph = LoopGraph {
        start: 0,
        body: &body,
        targets: &targets,
        deopt: &deopt,
    };
    let mut walk = UseWalk::new(&graph, width);
    for reg in [width - 1, 0, width - 1] {
        walk.reset();
        assert!(walk.touched.is_empty());
        walk.push(0, reg);
        assert_eq!(walk.pop(), Some((0, reg)));
        walk.follow(0, reg);
        walk.follow(0, reg);
        assert_eq!(walk.pop(), Some((len - 1, reg)));
        walk.follow(len - 1, reg);
        assert_eq!(walk.pop(), Some((1, reg)));
        walk.follow(1, reg);
        assert_eq!(walk.pop(), None);
        assert_eq!(walk.touched.len(), 2);
        for i in [63, 64, 65, len - 1] {
            walk.push(i, 1);
            assert_eq!(walk.pop(), Some((i, 1)));
        }
        assert_eq!(walk.touched.len(), 5);
        walk.push(0, 1);
    }
    // With a non-word-aligned stride, two registers can share a word.
    let graph = LoopGraph {
        start: 0,
        body: &body.as_slice()[..65],
        targets: &targets.as_slice()[..65],
        deopt: &deopt.as_slice()[..65],
    };
    let mut walk = UseWalk::new(&graph, 2);
    for _ in 0..2 {
        walk.reset();
        walk.push(64, 0);
        walk.push(0, 1);
        assert_eq!(walk.touched.len(), 1);
        assert_eq!(walk.pop(), Some((0, 1)));
        assert_eq!(walk.pop(), Some((64, 0)));
    }
}
