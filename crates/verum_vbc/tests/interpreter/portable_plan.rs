//! Exercise portable lowering through the same wire encoder and verifier
//! used for live loops. No architecture-specific executable memory required.
use super::*;
use crate::{
    bytecode::encode_instructions_with_fixup, jit::verify::verify_osr_loop_regions,
    module::FunctionDescriptor, typed_facts::TypedExecutionFacts,
};

pub(in super::super) fn nested(seed: i64) -> (VbcModule, VerifiedOsrLoop) {
    nested_drop(seed, Reg(6), false)
}

pub(in super::super) fn nested_drop(
    seed: i64,
    source: Reg,
    drop_before_store: bool,
) -> (VbcModule, VerifiedOsrLoop) {
    let mut m = VbcModule::new("nested".into());
    let mut f = FunctionDescriptor::new(m.intern_string("scale_rows"));
    f.id = FunctionId(0);
    f.register_count = 10;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let factor = m.add_constant(Constant::Float(-0.0));
    let store = I::SetE {
        arr: Reg(2),
        idx: Reg(4),
        value: Reg(8),
    };
    let retire = I::DropTyped {
        src: source,
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    let [first, second] = if drop_before_store {
        [retire, store]
    } else {
        [store, retire]
    };
    let body = [
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::LoadI {
            dst: Reg(1),
            value: 2,
        },
        I::NewList {
            dst: Reg(2),
            capacity_hint: 2,
        },
        I::LoadF {
            dst: Reg(5),
            value: 1.0,
        },
        I::ListPush {
            list: Reg(2),
            val: Reg(5),
        },
        I::ListPush {
            list: Reg(2),
            val: Reg(5),
        },
        // Outer guard and counted inner loop. Offsets here are relative
        // instruction indices. The encoder relocates them to byte offsets.
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(3),
            a: Reg(0),
            b: Reg(1),
        },
        I::JmpNot {
            cond: Reg(3),
            offset: 13,
        },
        I::LoadI {
            dst: Reg(4),
            value: seed,
        },
        I::JmpCmp {
            op: CompareOp::Ge,
            a: Reg(4),
            b: Reg(1),
            offset: 9,
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(2),
            idx: Reg(4),
        },
        I::CloneTyped {
            dst: Reg(6),
            src: Reg(5),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        },
        I::LoadK {
            dst: Reg(7),
            const_id: factor.0,
        },
        I::BinaryF {
            op: BinaryFloatOp::Mul,
            dst: Reg(8),
            a: Reg(6),
            b: Reg(7),
        },
        first,
        second,
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(4),
            src: Reg(4),
        },
        I::Jmp { offset: -8 },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(0),
            src: Reg(0),
        },
        I::Jmp { offset: -13 },
        I::Ret { value: Reg(0) },
    ];
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.header.function_table_count = 1;
    m.header.constant_pool_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let mut loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
    assert_eq!(loops.len(), 1);
    (m, loops.pop().unwrap())
}

#[test]
fn lowering_keeps_the_verified_live_and_view_buffers() {
    let (module, verified) = nested(0);
    assert!(!verified.live_in_scalars.is_empty());
    assert!(!verified.region.view_params.is_empty());
    let live = verified.live_in_scalars.as_ptr();
    let views = verified.region.view_params.as_ptr();
    let plan = Plan::lower(&module, verified).unwrap();
    assert_eq!(plan.live.as_ptr(), live);
    assert_eq!(plan.views.as_ptr(), views);
}

#[test]
fn nested_branches_keep_wire_steps_and_direct_views() {
    let (m, verified) = nested(0);
    let plan = Plan::lower(&m, verified.clone()).unwrap();
    assert_eq!(plan.steps.len(), 15);
    for (i, (step, wire)) in plan
        .steps
        .iter()
        .zip(&verified.region.instructions)
        .enumerate()
    {
        assert_eq!(plan.resume[i], wire.pc);
        if !wire.deopt_to_tier0 && !matches!(wire.instr, I::Jmp { .. }) {
            assert_eq!(plan.resume[i + 1], wire.next_pc);
        }
        assert_eq!(matches!(step, Op::Exit), wire.deopt_to_tier0);
    }
    let steps = &plan.steps;
    assert!(matches!(
        steps[1],
        Op::Branch {
            when: false,
            target: 14,
            ..
        }
    ));
    assert!(matches!(
        steps[3],
        Op::JmpCmp {
            op: Opcode::GeI,
            target: 12,
            ..
        }
    ));
    assert!(matches!(steps[11], Op::Jump { target: 3 }));
    assert!(matches!(steps[13], Op::Jump { target: 0 }));
    assert_eq!(plan.resume[14], verified.exit_pcs[0]);
    assert_eq!(plan.views.len(), 1);
    assert!(plan.views[0].writable);
    assert!(matches!(
        steps[4],
        Op::GetE {
            view: 0,
            arr: Reg(2),
            ..
        }
    ));
    assert!(matches!(
        steps[8],
        Op::SetE {
            view: 0,
            arr: Reg(2),
            ..
        }
    ));
    assert!(matches!(
        steps[5],
        Op::CloneTyped { ty, .. } if ty.id() == TypeId::FLOAT
    ));
    assert!(matches!(
        steps[9],
        Op::DropTyped { src: Slot(6), ty } if ty.id() == TypeId::FLOAT
    ));
    let writes: List<_> = steps
        .iter()
        .filter_map(|s| s.destination())
        .map(|r| r.0)
        .collect();
    assert_eq!(writes.as_slice(), &[3, 4, 5, 6, 7, 8, 6, 4, 0]);
}

#[test]
fn compact_steps_keep_immediate_and_cached_loads_distinct() {
    assert!(size_of::<Op>() <= 8);
    assert!(size_of::<Op>() + size_of::<u32>() <= 12);
    assert!(size_of::<Literal>() <= 16);
    let (m, verified) = nested(MIN_SMALL_INT);
    let plan = Plan::lower(&m, verified).unwrap();
    assert_eq!(plan.literals.len(), 2);
    for (i, constant, bits) in [
        (2, None, Value::from_i64(MIN_SMALL_INT).to_bits()),
        (6, Some(0), (-0.0f64).to_bits()),
    ] {
        let Op::Load { literal, .. } = plan.steps[i] else {
            panic!("expected load at step {i}");
        };
        let entry = plan.literals[usize::from(literal)];
        assert_eq!(entry.const_id, constant);
        assert_eq!(entry.value.to_bits(), bits);
    }
}

#[test]
fn reject_wide_literal_without_allocating_its_box() {
    let (m, verified) = nested(MAX_SMALL_INT + 1);
    assert!(Plan::lower(&m, verified).is_none());
}

#[test]
fn reject_unresolved_edges_changed_literals_and_view_permissions() {
    let (mut m, mut verified) = nested(0);
    assert!(Plan::lower(&m, verified.clone()).is_some());
    let branch = verified.region.instructions[3].branch_target.take();
    assert!(Plan::lower(&m, verified.clone()).is_none());
    // Truncation would redirect this edge to a valid target at the same PC.
    let (index, pc, back) = branch.unwrap();
    verified.region.instructions[3].branch_target =
        Some((index + usize::from(u16::MAX) + 1, pc, back));
    assert!(Plan::lower(&m, verified.clone()).is_none());
    verified.region.instructions[3].branch_target = branch;
    verified.region.view_params[0].writable = false;
    assert!(Plan::lower(&m, verified.clone()).is_none());
    verified.region.view_params[0].writable = true;
    m.constants[0] = Constant::Float(0.0);
    assert!(Plan::lower(&m, verified).is_none());
}

#[test]
fn drop_is_a_write_even_without_a_native_definition() {
    let (m, mut verified) = nested(0);
    // Exercise the publication rule independently of the verifier's
    // treatment of trivial drops. They must never retire pinned owners.
    for (src, admitted) in [(Reg(9), true), (Reg(2), false), (Reg(10), false)] {
        verified.region.instructions[9].instr = I::DropTyped {
            src,
            type_ref: TypeRef::Concrete(TypeId::UNIT),
        };
        assert!(!verified.written_regs.contains(&src.0));
        let plan = Plan::lower(&m, verified.clone());
        assert_eq!(plan.is_some(), admitted);
        if let Some(plan) = plan {
            assert_eq!(plan.steps[9].destination(), Some(src));
        }
    }
}

#[test]
fn osr_span_filter_matches_every_subrange_and_visits_each_opcode_once() {
    use crate::jit::verify::osr_span_filter;

    // Exhaust every possible verdict of the opcode whitelist at each PC.
    const N: usize = 8;
    for mask in 0..(1usize << N) {
        let allowed = |pc: usize| mask & (1 << pc) != 0;
        let mut visits = [0; N];
        {
            let mut span = osr_span_filter(|pc| {
                visits[pc] += 1;
                allowed(pc)
            });
            for end in 0..N {
                for start in 0..=end {
                    assert_eq!(
                        span(start, end),
                        (start..=end).all(allowed),
                        "mask={mask:08b} span={start}..={end}"
                    );
                }
            }
        }
        assert_eq!(visits, [1; N]);
    }
}

#[test]
fn compact_reads_reject_pinned_and_out_of_frame_slots_before_narrowing() {
    let (module, verified) = nested(0);
    let registers = verified.region.register_count;
    let owner = verified.region.view_params[0].param_idx;
    assert_eq!((registers, owner), (10, 2));
    assert!(Plan::lower(&module, verified.clone()).is_some());

    // Change just the named read. Keep the original relocated branch targets
    // and first establish a positive control for each instruction shape.
    let check = |step: usize, valid: u16, make: &dyn Fn(Reg) -> I| {
        let mut control = verified.clone();
        control.region.instructions[step].instr = make(Reg(valid));
        assert!(
            Plan::lower(&module, control.clone()).is_some(),
            "step {step}"
        );
        for bad in [owner, registers, 256, 257, u16::MAX] {
            let mut changed = control.clone();
            let item = &mut changed.region.instructions[step];
            item.instr = make(Reg(bad));
            if matches!(item.instr, I::Mov { .. }) {
                // Give Mov a plausible scalar kind even for a pinned or
                // out-of-frame source. A kind lookup alone must not suffice.
                let kind = &mut item.in_slot_kinds;
                let i = usize::from(bad);
                if i >= kind.len() {
                    kind.resize(i + 1, K::Float);
                }
                kind[i] = K::Float;
            }
            assert!(
                Plan::lower(&module, changed).is_none(),
                "step {step} accepted r{bad} in {:?}",
                make(Reg(bad))
            );
        }
    };
    check(5, 5, &|src| I::Mov { dst: Reg(6), src });
    check(4, 4, &|idx| I::GetE {
        dst: Reg(5),
        arr: Reg(2),
        idx,
    });
    check(8, 4, &|idx| I::SetE {
        arr: Reg(2),
        idx,
        value: Reg(8),
    });
    check(8, 8, &|value| I::SetE {
        arr: Reg(2),
        idx: Reg(4),
        value,
    });
    let I::JmpCmp { op, offset, .. } = verified.region.instructions[3].instr else {
        panic!("missing inner conditional");
    };
    for left in [true, false] {
        check(7, if left { 6 } else { 7 }, &|src| I::BinaryF {
            op: BinaryFloatOp::Mul,
            dst: Reg(8),
            a: if left { src } else { Reg(6) },
            b: if left { Reg(7) } else { src },
        });
        check(10, if left { 4 } else { 1 }, &|src| I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(4),
            a: if left { src } else { Reg(4) },
            b: if left { Reg(1) } else { src },
        });
        check(3, if left { 4 } else { 1 }, &|src| I::JmpCmp {
            op,
            a: if left { src } else { Reg(4) },
            b: if left { Reg(1) } else { src },
            offset,
        });
    }
    let I::JmpNot { offset, .. } = verified.region.instructions[1].instr else {
        panic!("missing outer conditional");
    };
    check(1, 3, &|cond| I::JmpNot { cond, offset });
}

#[test]
fn verified_wire_reads_keep_the_highest_scalar_slot() {
    let (mut module, _) = nested(0);
    let mut body = crate::bytecode::decode_relocatable(&module.bytecode).unwrap();
    // Re-encode the real function so widening the registers also relocates
    // the branches. The verifier derives every slot kind from the new bytes.
    for instr in &mut body {
        match instr {
            I::CmpI { dst, .. } | I::JmpNot { cond: dst, .. } => *dst = Reg(253),
            I::LoadI { dst: r, .. } if *r == Reg(4) => *r = Reg(254),
            I::JmpCmp { a, .. } => *a = Reg(254),
            I::GetE { dst, idx, .. } => {
                *dst = Reg(255);
                *idx = Reg(254);
            }
            I::CloneTyped { .. } => {
                *instr = I::Mov {
                    dst: Reg(6),
                    src: Reg(255),
                }
            }
            I::BinaryF { dst, .. } => *dst = Reg(255),
            I::SetE { idx, value, .. } => {
                *idx = Reg(254);
                *value = Reg(255);
            }
            I::UnaryI { dst, src, .. } if *src == Reg(4) => {
                *dst = Reg(254);
                *src = Reg(254);
            }
            _ => {}
        }
    }
    module.bytecode.clear();
    let len = encode_instructions_with_fixup(&body, &mut module.bytecode);
    let id = FunctionId(0);
    let f = module.get_function_mut(id).unwrap();
    f.bytecode_length = len as u32;
    f.register_count = 256;
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let mut loops = verify_osr_loop_regions(&module, id, &module.typed_facts);
    assert_eq!(loops.len(), 1);
    let plan = Plan::lower(&module, loops.pop().unwrap()).unwrap();
    assert!(matches!(
        plan.steps[1],
        Op::Branch {
            cond: Slot(253),
            ..
        }
    ));
    assert!(matches!(
        plan.steps[4],
        Op::GetE {
            dst: Slot(255),
            idx: Slot(254),
            ..
        }
    ));
    assert!(matches!(plan.steps[5], Op::Mov { src: Slot(255), .. }));
    assert!(matches!(plan.steps[7], Op::BinaryF { dst: Slot(255), .. }));
    assert!(matches!(
        plan.steps[8],
        Op::SetE {
            arr: Reg(2),
            idx: Slot(254),
            value: Slot(255),
            ..
        }
    ));
}

#[test]
fn verified_array_reads_prove_the_copy_but_still_charge_typed_work() {
    use super::super::blocks::Source;

    for early in [false, true] {
        let (module, verified) = nested_drop(0, Reg(6), early);
        let plan = Plan::lower(&module, verified).unwrap();
        let block = plan.blocks.at(4).unwrap();
        assert!(block.work);
        assert_eq!(block.len, if early { 5 } else { 4 });
        assert!(plan.blocks.at(4 + block.len).is_none());
        assert!(matches!(plan.steps[4 + block.len], Op::SetE { .. }));
        // GetE checks the Float element. Only LoadK needs a cache guard.
        let ips: List<_> = block.actions.iter().map(|a| a.ip).collect();
        assert_eq!(ips.as_slice(), &[0, 2, 3]);
        assert_eq!(block.actions[2].a, Source::result(0));
        let Op::Load { literal, .. } = plan.steps[6] else {
            panic!("missing factor")
        };
        assert_eq!(
            block.actions[2].b,
            Source::literal(u8::try_from(literal).unwrap())
        );
        let payload = block.outputs.iter().find(|o| o.dst == Slot(6)).unwrap();
        assert_eq!(payload.drops, u8::from(early));
        assert_eq!(
            payload.source,
            if early {
                Source::UNIT
            } else {
                Source::result(0)
            }
        );
    }
}
