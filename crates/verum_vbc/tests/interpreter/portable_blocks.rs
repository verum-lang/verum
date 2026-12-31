//! Block-local versions must distinguish entry words from later writes,
//! including guarded definitions whose destinations are overwritten.
use super::super::plan::{Plan, Scalar, record_tests::record_region, tests::nested};
use super::*;
use crate::{
    instruction::{Opcode, Reg},
    value::Value,
};

fn alias(dst: u8, src: u8) -> Op {
    Op::Mov {
        dst: Slot(dst),
        src: Slot(src),
    }
}

fn load(dst: u8, literal: u16) -> Op {
    Op::Load {
        dst: Slot(dst),
        literal,
    }
}

fn output(block: Block<'_>, dst: u8) -> (Source, u8) {
    let out = block
        .outputs
        .iter()
        .find(|out| out.dst == Slot(dst))
        .unwrap();
    (out.source, out.drops)
}

fn action_ips(block: Block<'_>) -> List<u8> {
    block.actions.iter().map(|action| action.ip).collect()
}

fn float() -> Scalar {
    let (module, verified) = nested(0);
    let plan = Plan::lower(&module, &verified).unwrap();
    let Op::CloneTyped { ty, .. } = plan.steps[5] else {
        panic!("missing typed copy")
    };
    assert_eq!(ty.id(), TypeId::F64);
    ty
}

#[test]
fn overlapping_assignments_use_the_version_at_each_read() {
    let ops = [alias(255, 0), alias(0, 1), alias(1, 255), alias(255, 0)];
    let blocks = Blocks::lower(&ops, &[], &[]).unwrap();
    let block = blocks.at(0).unwrap();
    assert!(block.actions.is_empty());
    assert!(!block.work);
    assert_eq!(block.len, 4);
    assert_eq!(block.outputs.len(), 3);
    assert_eq!(block.direct, 1);
    assert_eq!(block.outputs[0].dst, Slot(255));
    assert!(block.retirements.is_empty());
    assert_eq!(output(block, 0), (Source::entry(Slot(1)), 0));
    assert_eq!(output(block, 1), (Source::entry(Slot(0)), 0));
    assert_eq!(output(block, 255), (Source::entry(Slot(1)), 0));
}

#[test]
fn a_drop_creates_unit_but_retains_the_guard_and_retirement_history() {
    let ty = float();
    let copy = |dst| Op::CloneTyped {
        dst: Slot(dst),
        src: Slot(0),
        ty,
    };
    let drop = Op::DropTyped { src: Slot(0), ty };
    let ops = [copy(1), copy(2), drop, copy(3), drop, alias(0, 1)];
    let blocks = Blocks::lower(&ops, &[], &[]).unwrap();
    let b = blocks.at(0).unwrap();
    // The second copy shares a check, but the third reads a different
    // version. A previous drop accepting Unit cannot authorize that copy.
    assert_eq!(action_ips(b).as_slice(), &[0, 2, 3]);
    assert_eq!(b.actions[2].a, Source::UNIT);
    assert!(b.work);
    assert_eq!(b.retirements, &[(Slot(0), 2)]);
    assert_eq!(b.direct, b.outputs.len());
    assert_eq!(output(b, 0), (Source::entry(Slot(0)), 2));
    assert_eq!(output(b, 2), (Source::entry(Slot(0)), 0));
    assert_eq!(output(b, 3), (Source::UNIT, 0));

    let blocks = Blocks::lower(&[drop, drop], &[], &[]).unwrap();
    let b = blocks.at(0).unwrap();
    assert_eq!(action_ips(b).as_slice(), &[0]);
    assert_eq!(b.actions[0].a, Source::entry(Slot(0)));
    assert_eq!(output(b, 0), (Source::UNIT, 2));
}

#[test]
fn cache_checks_survive_overwrites_and_only_identical_obligations_merge() {
    let literal = |value, const_id| Literal {
        value: Value::from_f64(value),
        const_id,
    };
    let literals = [
        literal(0.0, Some(3)),
        literal(0.0, None),
        literal(0.0, Some(4)),
        literal(0.0, Some(3)),
        literal(-0.0, Some(3)),
    ];
    let ops = [load(0, 0), load(0, 1), load(0, 2), load(1, 3), load(0, 4)];
    let blocks = Blocks::lower(&ops, &literals, &[]).unwrap();
    let b = blocks.at(0).unwrap();
    assert_eq!(action_ips(b).as_slice(), &[0, 2, 4]);
    assert_eq!(output(b, 1), (Source::literal(0), 0));
    assert_eq!(output(b, 0), (Source::literal(4), 0));
}

#[test]
fn integer_reuse_keeps_the_first_fault_and_both_ordered_operands() {
    let literal = Literal {
        value: Value::from_i64(7),
        const_id: None,
    };
    let binary = |op, dst, a, b| Op::BinaryI {
        op,
        dst: Slot(dst),
        a: Slot(a),
        b: Slot(b),
    };
    let ops = [
        load(1, 0),
        binary(Opcode::SubI, 2, 0, 1),
        alias(2, 0),
        load(3, 1),
        binary(Opcode::SubI, 4, 2, 3),
        binary(Opcode::SubI, 5, 3, 2),
        binary(Opcode::AddI, 6, 2, 3),
        alias(0, 4),
        binary(Opcode::SubI, 7, 0, 3),
    ];
    let blocks = Blocks::lower(&ops, &[literal; 2], &[]).unwrap();
    let b = blocks.at(0).unwrap();
    assert_eq!(action_ips(b).as_slice(), &[1, 5, 6, 8]);
    assert_eq!(output(b, 2), (Source::entry(Slot(0)), 0));
    assert_eq!(output(b, 4), (Source::result(1), 0));
    assert_eq!(b.actions[3].a, Source::result(1));
    assert_eq!(b.actions[3].b, Source::literal(0));
    assert_eq!(output(b, 7), (Source::result(8), 0));
}

#[test]
fn late_branch_targets_and_stores_split_versions_even_on_untaken_edges() {
    let ops = [
        alias(0, 1),
        alias(1, 2),
        alias(2, 1),
        alias(3, 2),
        Op::SetE {
            view: 0,
            arr: Reg(9),
            idx: Slot(0),
            value: Slot(3),
        },
        alias(4, 3),
        alias(5, 4),
        Op::Branch {
            cond: Slot(8),
            when: true,
            target: 2,
        },
        Op::Exit,
    ];
    let blocks = Blocks::lower(&ops, &[], &[]).unwrap();
    for start in [0, 2, 5] {
        assert_eq!(blocks.at(start).unwrap().len, 2);
    }
    for other in [1, 3, 4, 6, 7, 8, 9] {
        assert!(blocks.at(other).is_none());
    }
    assert_eq!(
        output(blocks.at(2).unwrap(), 3),
        (Source::entry(Slot(1)), 0)
    );
    assert_eq!(
        output(blocks.at(5).unwrap(), 5),
        (Source::entry(Slot(3)), 0)
    );
}

#[test]
fn a_full_piece_cannot_lend_a_result_to_the_next_piece() {
    let mut ops = [alias(1, 0); LIMIT + 2];
    let inc = Op::UnaryI {
        op: Opcode::Inc,
        dst: Slot(0),
        src: Slot(0),
    };
    ops[LIMIT - 1] = inc;
    let blocks = Blocks::lower(&ops, &[], &[]).unwrap();
    let first = blocks.at(0).unwrap();
    assert_eq!(first.len, LIMIT);
    assert_eq!(output(first, 0), (Source::result((LIMIT - 1) as u8), 0));
    let second = blocks.at(LIMIT).unwrap();
    assert_eq!(second.len, 2);
    assert_eq!(output(second, 1), (Source::entry(Slot(0)), 0));
    assert!(
        Blocks::lower(&[inc, inc], &[], &[])
            .unwrap()
            .at(0)
            .is_none()
    );
}

#[test]
fn projected_reads_require_the_same_local_owner_version_even_in_short_pieces() {
    let (_, region) = record_region(2);
    let lower = |ops: &[Op]| Blocks::lower(ops, &[], &region.region.view_params);
    let project = |dst, view| Op::Project {
        dst: Slot(dst),
        obj: Reg(0),
        view,
    };
    let read = Op::ReadProjected {
        dst: Slot(5),
        arr: Slot(4),
        idx: Slot(1),
        view: 1,
    };
    let field = project(4, 1);
    assert!(lower(&[field, read]).is_some());
    assert!(lower(&[read]).is_none());
    assert!(lower(&[project(3, 1), read]).is_none());
    assert!(lower(&[project(4, 2), read]).is_none());
    assert!(lower(&[field, alias(4, 3), read]).is_none());
    // A branch target starts a new piece, even on the fallthrough path.
    let skip = Op::Branch {
        cond: Slot(2),
        when: true,
        target: 2,
    };
    assert!(lower(&[skip, field, read]).is_none());
}

#[test]
fn projections_reuse_results_only_with_the_same_owner_and_index_versions() {
    let (_, region) = record_region(2);
    let lower = |ops: &[Op]| Blocks::lower(ops, &[], &region.region.view_params).unwrap();
    let project = |dst, view| Op::Project {
        dst: Slot(dst),
        obj: Reg(0),
        view,
    };
    let read = |dst, arr, idx, view| Op::ReadProjected {
        dst: Slot(dst),
        arr: Slot(arr),
        idx: Slot(idx),
        view,
    };
    let ops = [
        project(4, 1),
        read(5, 4, 1, 1),
        alias(5, 2), // The first destination is dead, its scratch result survives.
        alias(3, 1),
        alias(1, 2), // r3 carries the old index.
        project(4, 1),
        read(6, 4, 3, 1),
        read(7, 4, 1, 1),
        project(4, 2), // Same physical register, different field.
        read(8, 4, 3, 2),
        project(9, 1),
        read(10, 9, 3, 1),
    ];
    let blocks = lower(&ops);
    let b = blocks.at(0).unwrap();
    assert_eq!(action_ips(b).as_slice(), &[0, 1, 7, 8, 9]);
    assert_eq!(output(b, 5), (Source::entry(Slot(2)), 0));
    for (dst, ip) in [(6, 1), (7, 7), (8, 9), (9, 0), (10, 1)] {
        assert_eq!(output(b, dst), (Source::result(ip), 0));
    }

    let split = lower(&[
        ops[0],
        ops[1],
        Op::Nop,
        Op::Jump { target: 4 },
        ops[0],
        ops[1],
        Op::Nop,
    ]);
    for start in [0, 4] {
        assert_eq!(action_ips(split.at(start).unwrap()).as_slice(), &[0, 1]);
    }
}

#[test]
fn a_wide_literal_discards_only_its_piece_and_never_aliases_slot_zero() {
    assert_eq!(size_of::<Source>(), 2);
    let zero = Literal {
        value: Value::from_i64(0),
        const_id: None,
    };
    let mut pool = [zero; 257];
    pool[255].value = Value::from_i64(255);
    pool[256].value = Value::from_i64(256);
    let ops = [
        load(0, 255),
        alias(1, 0),
        Op::Jump { target: 3 },
        alias(2, 1),
        load(3, 256),
        Op::Jump { target: 6 },
        load(5, 0),
        alias(6, 5),
    ];
    let blocks = Blocks::lower(&ops, &pool, &[]).unwrap();
    assert_eq!(output(blocks.at(0).unwrap(), 1), (Source::literal(255), 0));
    assert!(blocks.at(3).is_none());
    assert!(blocks.at(4).is_none());
    assert_eq!(output(blocks.at(6).unwrap(), 6), (Source::literal(0), 0));
    assert_eq!(blocks.outputs.len(), 4);
    assert!(matches!(ops[4], Op::Load { literal: 256, .. }));
}

#[test]
fn direct_outputs_keep_all_readers_and_leave_only_disjoint_cycles() {
    // Every mapping of four outputs to four incoming slots and one
    // unassigned source. The cases include fan-out, chains and two swaps.
    for mut pattern in 0..5usize.pow(4) {
        let mut outputs: [Output; 4] = std::array::from_fn(|i| {
            let src = (pattern % 5) as u8;
            pattern /= 5;
            Output {
                dst: Slot(i as u8),
                source: Source::entry(Slot(src)),
                drops: i as u8,
            }
        });
        let before = outputs;
        let split = order_outputs(&mut outputs);
        let (direct, cycles) = outputs.split_at(split);
        for (i, out) in direct.iter().enumerate() {
            assert!(
                outputs[i + 1..]
                    .iter()
                    .all(|p| p.source != Source::entry(out.dst))
            );
        }
        for out in cycles {
            assert_ne!(out.source, Source::entry(out.dst));
            assert_eq!(
                cycles
                    .iter()
                    .filter(|p| p.source == Source::entry(out.dst))
                    .count(),
                1
            );
        }
        for out in outputs {
            let original = before[usize::from(out.dst.0)];
            assert_eq!((out.source, out.drops), (original.source, original.drops));
        }
    }
}

#[test]
fn recovery_requires_one_immutable_source_and_no_incoming_use() {
    let branch = Op::Jump { target: 0 };
    let prefix = [alias(3, 1), alias(4, 3)];
    let link =
        |tail| Blocks::lower(&[prefix[0], prefix[1], branch, tail, Op::Nop], &[], &[]).unwrap();
    let stable = link(alias(3, 1));
    assert_eq!(
        stable.recovery.as_ref(),
        &[
            (Slot(3), Source::entry(Slot(1))),
            (Slot(4), Source::entry(Slot(1))),
        ]
    );
    for tail in [
        alias(3, 2), // different reaching definition
        alias(1, 2), // would clobber the recovery source
        alias(5, 3), // another entry reads the old word
        Op::Branch {
            cond: Slot(3),
            when: true,
            target: 0,
        },
        Op::SetE {
            view: 0,
            arr: Reg(0),
            idx: Slot(2),
            value: Slot(3),
        },
        Op::SetE {
            view: 0,
            arr: Reg(0),
            idx: Slot(3),
            value: Slot(2),
        },
    ] {
        assert!(
            link(tail).recovery.iter().all(|&(slot, _)| slot != Slot(3)),
            "{tail:?}"
        );
    }
    // One unlinked assignment, even with the same apparent source, cannot
    // participate in a schedule proved only for complete pieces.
    let single = Blocks::lower(&[prefix[0], prefix[1], branch, alias(3, 1)], &[], &[]).unwrap();
    assert!(single.recovery.iter().all(|&(s, _)| s != Slot(3)));
}

#[test]
fn linked_actions_bind_the_full_owner_and_guard_the_exact_literal() {
    assert_eq!(size_of::<Action>(), 8);
    let (module, verified) = nested(0);
    let mut plan = Plan::lower(&module, &verified).unwrap();
    let guarded = Literal {
        value: Value::from_f64(-0.0),
        const_id: Some(401),
    };
    let pool = [guarded; 256];
    for owner in [255u16, 256, u16::MAX] {
        plan.views[0].param_idx = owner;
        let ops = [
            Op::GetE {
                dst: Slot(1),
                arr: Reg(owner),
                idx: Slot(0),
                view: 0,
            },
            alias(2, 1),
            load(3, 255),
        ];
        let blocks = Blocks::lower(&ops, &pool, &plan.views).unwrap();
        if owner > 255 {
            assert!(blocks.at(0).is_none());
            continue;
        }
        let block = blocks.at(0).unwrap();
        assert_eq!(action_ips(block).as_slice(), &[0, 2]);
        assert!(matches!(
            block.actions[0].kind,
            ActionKind::GetE {
                view: 0,
                owner: 255
            }
        ));
        assert!(matches!(
            block.actions[1].kind,
            ActionKind::CheckLiteral(255)
        ));
        assert_eq!(output(block, 2), (Source::result(0), 0));
        assert_eq!(output(block, 3), (Source::literal(255), 0));
    }
}
