//! Cached reader bodies keep the committed wire, never unfinished moves.
use super::{
    JitCache,
    tests::{ARG, LEAF, ROOT, TEMP, group, module},
};
use crate::{
    instruction::{Instruction as I, Reg},
    jit::host_supports_native_jit,
    types::Mutability,
};
use std::sync::Arc;
use verum_common::List;

#[test]
fn truncated_borrowed_wire_does_not_pin_scan_scratch_or_retired_routes() {
    let mut ops = List::from_iter(group(LEAF, Reg(4)));
    ops.extend(group(LEAF, Reg(5)));
    let resume = ops
        .iter()
        .map(|op| crate::bytecode::encode_instruction(op, &mut Default::default()) as u32)
        .sum::<u32>();
    // This loan never reaches a call. The active reader ends before its Ref.
    ops.push(I::Ref {
        src: Reg(0),
        dst: TEMP,
    });
    for _ in 0..512 {
        ops.push(I::Mov {
            src: TEMP,
            dst: ARG,
        });
        ops.push(I::Mov {
            src: ARG,
            dst: TEMP,
        });
    }
    ops.push(I::Ret { value: Reg(5) });
    let wrapper = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::Ret { value: Reg(1) },
    ];
    let m = Arc::new(module(&ops, Mutability::Immutable, &wrapper, 2));
    let mut cache = JitCache::new(&m, 3);
    let footprint = |cache: &JitCache| {
        (
            cache.arena_code_bytes(),
            cache.arena_mapped_bytes(),
            cache.arena_slab_count(),
        )
    };
    for _ in 0..3 {
        cache.select_metering(false);
        let native = host_supports_native_jit();
        if native {
            cache.get_or_compile(&m, LEAF).unwrap();
            assert!(cache.arena_code_bytes() > 0);
        }
        let installed = footprint(&cache);
        for _ in 0..8 {
            cache.select_metering(false);
            assert_eq!(cache.prepare_borrowed_calls(&m, ROOT, 0), native);
            assert!(!cache.prepare_borrowed_calls(&m, LEAF, 0));
            assert_eq!(cache.borrowed_plans.len(), 2);
            assert!(matches!(cache.borrowed_plans.get(&LEAF), Some(None)));
            let body = cache.reader_body(ROOT).unwrap();
            assert_eq!(body.steps.len(), 8);
            assert!(body.steps.capacity() <= 2 * body.steps.len());
            if native {
                let run = cache.borrowed_sequence(&m, ROOT, 0).unwrap();
                assert_eq!(run.resume_pc(8), Some(resume));
                cache.get_or_compile(&m, LEAF).unwrap();
            }
            assert_eq!(footprint(&cache), installed);
        }
        cache.select_metering(true);
        assert!(!cache.prepare_borrowed_calls(&m, ROOT, 0));
        assert_eq!(cache.borrowed_plans.capacity(), 0);
        assert_eq!(footprint(&cache), (0, 0, 0));
    }
}

#[test]
fn reader_ordinals_follow_only_committed_calls_and_preserve_staged_operands() {
    use super::Op;
    use crate::instruction::RegRange;
    const OWNER: Reg = Reg(0);
    let mut ops = List::new();
    let prefix = |ops: &mut List<I>, transfers: usize| {
        ops.push(I::Ref {
            dst: TEMP,
            src: OWNER,
        });
        let mut active = TEMP;
        for _ in 0..transfers {
            let next = if active == TEMP { ARG } else { TEMP };
            ops.push(I::Mov {
                dst: next,
                src: active,
            });
            active = next;
        }
        active
    };
    let call = || I::Call {
        dst: TEMP,
        func_id: LEAF.0,
        args: RegRange::new(ARG, 1),
    };

    // The last move produced TEMP. A Call expecting ARG is not its consumer.
    assert_eq!(prefix(&mut ops, 1024), TEMP);
    ops.push(call());
    let first = ops.len();
    assert_eq!(prefix(&mut ops, 77), ARG);
    ops.push(call());
    ops.push(I::Mov {
        dst: Reg(4),
        src: TEMP,
    });
    // Every move of a scalar result is already committed.
    for _ in 0..23 {
        ops.push(I::Mov {
            dst: Reg(146),
            src: Reg(4),
        });
        ops.push(I::Mov {
            dst: Reg(4),
            src: Reg(146),
        });
    }
    let gap = ops.len();
    // A new Ref replaces an unfinished prefix without an intervening Nop.
    prefix(&mut ops, 1025);
    let second = ops.len();
    ops.extend(group(LEAF, Reg(5)));
    let hole = ops.len();
    prefix(&mut ops, 1025);
    ops.push(I::Nop);
    // The incoming Mov is dispatched separately on entry. Physical
    // fallthrough to a second staged group must include the next Mov.
    let staged = ops.len();
    for dst in [Reg(6), Reg(7)] {
        ops.push(I::Mov {
            src: OWNER,
            dst: ARG,
        });
        ops.push(call());
        ops.push(I::Mov { src: TEMP, dst });
    }
    let tail = ops.len();
    prefix(&mut ops, 1025);
    ops.push(I::Ret { value: Reg(7) });
    let ranges = [
        (first, gap, false),
        (second, hole, false),
        (staged, staged + 3, true),
        (staged + 3, tail, true),
    ];
    let mut offset = 0;
    let pcs: List<u32> = ops
        .iter()
        .map(|op| {
            let here = offset;
            offset += crate::bytecode::encode_instruction(op, &mut Default::default()) as u32;
            here
        })
        .collect();
    let wrapper = [
        I::GetF {
            dst: Reg(1),
            obj: OWNER,
            field_idx: 0,
        },
        I::Ret { value: Reg(1) },
    ];
    let m = Arc::new(module(&ops, Mutability::Immutable, &wrapper, 2));
    let mut cache = JitCache::new(&m, 3);
    cache.select_metering(false);
    let native = host_supports_native_jit();
    if native {
        cache.get_or_compile(&m, LEAF).unwrap();
    }
    for _ in 0..5 {
        for rejected in [0, gap, hole, staged, staged + 3, tail] {
            assert!(!cache.prepare_borrowed_calls(&m, ROOT, pcs[rejected]));
        }
        for (begin, _, skip) in ranges {
            assert_eq!(
                cache.prepare_borrowed_calls(&m, ROOT, pcs[begin + usize::from(skip)]),
                native
            );
        }
        assert_eq!(cache.borrowed_plans.len(), 1);
        let body = cache.reader_body(ROOT).unwrap();
        assert_eq!(body.groups.len(), ranges.len());
        assert_eq!(body.by_pc.len(), ranges.len());
        let mut cursor = 0;
        for (ordinal, (begin, end, skip)) in ranges.into_iter().enumerate() {
            let entry = begin + usize::from(skip);
            let site = &body.groups[ordinal];
            assert_eq!((site.receiver, site.staged), (OWNER, skip));
            assert_eq!(body.wire_index(pcs[entry]), Some(ordinal as u16));
            assert_eq!(usize::from(site.begin), cursor);
            for i in begin..end {
                let w = &body.steps[cursor];
                assert_eq!((w.pc, w.next_pc), (pcs[i], pcs[i + 1]));
                match (&ops[i], w.op) {
                    (I::Ref { src, dst }, Op::Ref) => {
                        assert_eq!((*src, *dst), (site.receiver, w.dst))
                    }
                    (I::Mov { src, dst }, Op::Mov(actual)) => {
                        assert_eq!((*src, *dst), (actual, w.dst))
                    }
                    (I::Call { dst, func_id, args }, Op::Call(argument, id)) => {
                        assert_eq!((*dst, *func_id, args.start), (w.dst, id.0, argument))
                    }
                    _ => panic!("wire mismatch at ordinal {ordinal}, byte {}", pcs[i]),
                }
                cursor += 1;
            }
            assert_eq!(usize::from(site.end), cursor);
            if native {
                let run = cache.borrowed_sequence(&m, ROOT, pcs[entry]).unwrap();
                let stop = if begin == staged { tail } else { end };
                assert_eq!(run.staged, skip.then_some(ARG));
                assert_eq!(run.len(), stop - entry);
                for k in 0..=run.len() {
                    assert_eq!(run.resume_pc(k), Some(pcs[entry + k]));
                }
            }
        }
        assert_eq!(body.steps.len(), cursor);
        assert!(body.steps.capacity() <= 2 * cursor);
    }
}
