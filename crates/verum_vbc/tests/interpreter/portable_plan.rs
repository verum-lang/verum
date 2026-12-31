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
fn nested_branches_keep_wire_steps_and_direct_views() {
    let (m, verified) = nested(0);
    let plan = Plan::lower(&m, &verified).unwrap();
    assert_eq!(plan.steps.len(), 15);
    for (step, wire) in plan.steps.iter().zip(&verified.region.instructions) {
        assert_eq!((step.pc, step.next_pc), (wire.pc, wire.next_pc));
        assert_eq!(matches!(step.op, Op::Exit), wire.deopt_to_tier0);
    }
    let steps = &plan.steps;
    assert!(matches!(
        steps[1].op,
        Op::Branch {
            when: false,
            target: 14,
            ..
        }
    ));
    assert!(matches!(
        steps[3].op,
        Op::JmpCmp {
            op: Opcode::GeI,
            target: 12,
            ..
        }
    ));
    assert!(matches!(steps[11].op, Op::Jump { target: 3 }));
    assert!(matches!(steps[13].op, Op::Jump { target: 0 }));
    assert_eq!(steps[14].pc, verified.exit_pcs[0]);
    assert_eq!(plan.views.len(), 1);
    assert!(plan.views[0].writable);
    assert!(matches!(
        steps[4].op,
        Op::GetE {
            view: 0,
            arr: Reg(2),
            ..
        }
    ));
    assert!(matches!(
        steps[8].op,
        Op::SetE {
            view: 0,
            arr: Reg(2),
            ..
        }
    ));
    assert!(matches!(
        steps[5].op,
        Op::CloneTyped { ty, .. } if ty.id() == TypeId::FLOAT
    ));
    assert!(matches!(
        steps[9].op,
        Op::DropTyped { src: Reg(6), ty } if ty.id() == TypeId::FLOAT
    ));
    let writes: List<_> = steps
        .iter()
        .filter_map(|s| s.op.destination())
        .map(|r| r.0)
        .collect();
    assert_eq!(writes.as_slice(), &[3, 4, 5, 6, 7, 8, 6, 4, 0]);
}

#[test]
fn compact_steps_keep_immediate_and_cached_loads_distinct() {
    assert!(size_of::<Op>() <= 8);
    assert!(size_of::<Step>() <= 16);
    assert!(size_of::<Literal>() <= 16);
    let (m, verified) = nested(MIN_SMALL_INT);
    let plan = Plan::lower(&m, &verified).unwrap();
    assert_eq!(plan.literals.len(), 2);
    for (i, constant, bits) in [
        (2, None, Value::from_i64(MIN_SMALL_INT).to_bits()),
        (6, Some(0), (-0.0f64).to_bits()),
    ] {
        let Op::Load { literal, .. } = plan.steps[i].op else {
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
    assert!(Plan::lower(&m, &verified).is_none());
}

#[test]
fn reject_unresolved_edges_changed_literals_and_view_permissions() {
    let (mut m, mut verified) = nested(0);
    assert!(Plan::lower(&m, &verified).is_some());
    let branch = verified.region.instructions[3].branch_target.take();
    assert!(Plan::lower(&m, &verified).is_none());
    // Truncation would redirect this edge to a valid target at the same PC.
    let (index, pc, back) = branch.unwrap();
    verified.region.instructions[3].branch_target =
        Some((index + usize::from(u16::MAX) + 1, pc, back));
    assert!(Plan::lower(&m, &verified).is_none());
    verified.region.instructions[3].branch_target = branch;
    verified.region.view_params[0].writable = false;
    assert!(Plan::lower(&m, &verified).is_none());
    verified.region.view_params[0].writable = true;
    m.constants[0] = Constant::Float(0.0);
    assert!(Plan::lower(&m, &verified).is_none());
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
        let plan = Plan::lower(&m, &verified);
        assert_eq!(plan.is_some(), admitted);
        if let Some(plan) = plan {
            assert_eq!(plan.steps[9].op.destination(), Some(src));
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
