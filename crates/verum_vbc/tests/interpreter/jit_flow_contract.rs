//! Fixed-point oracle over one register at a time. Handwritten reads, kills
//! and edges keep the expected rows independent of the verifier's transfers.
use super::*;
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{Instruction as I, RegRange},
};

// Instruction, successful destination, reads, taken edge. None for reads
// means an opaque instruction that could inspect the whole guest frame.
type Step = (I, Option<u16>, Option<&'static [u16]>, Option<usize>);

fn check(code: &[Step], handlers: &[usize], widths: &[usize], loop_masks: &[(usize, usize)]) {
    let ops: List<_> = code.iter().map(|s| s.0.clone()).collect();
    let mut bytes = Default::default();
    encode_instructions_with_fixup(&ops, &mut bytes);
    let mut cursor = 0;
    let mut body = List::new();
    let mut pcs = Map::new();
    let mut edges = List::new();
    let mut targets = List::new();
    for (i, (op, _, _, target)) in code.iter().enumerate() {
        let pc = cursor as u32;
        pcs.insert(pc, i);
        let decoded = decode_instruction(&bytes, &mut cursor).unwrap();
        body.push((pc, cursor as u32, decoded));
        let stop = matches!(
            op,
            I::Jmp { .. } | I::Ret { .. } | I::RetV | I::Throw { .. } | I::RethrowException
        );
        edges.push([(!stop && i + 1 < code.len()).then_some(i + 1), *target]);
        targets.push(*target);
    }
    assert_eq!(cursor, bytes.len());

    for &width in widths {
        let all = compute_function_liveness(&body, &pcs, &targets, width);
        assert_eq!(all.len(), code.len());
        let compare = |rows: &[RegisterSet], handlers: &[usize], active: &[bool]| {
            for r in 0..usize::from(MAX_JIT_REGISTERS) {
                let mut live = List::from_elem(false, code.len());
                if r < width {
                    loop {
                        let mut changed = false;
                        for i in (0..code.len()).rev() {
                            if !active[i] || live[i] {
                                continue;
                            }
                            let (_, dst, reads, _) = &code[i];
                            // A transfer to a handler observes the old destination.
                            let needed = reads.is_none_or(|u| u.contains(&(r as u16)))
                                || handlers.iter().any(|&h| live[h])
                                || (*dst != Some(r as u16)
                                    && edges[i].iter().flatten().any(|&j| live[j]));
                            if needed {
                                live[i] = true;
                                changed = true;
                            }
                        }
                        if !changed {
                            break;
                        }
                    }
                }
                for (i, row) in rows.iter().enumerate() {
                    assert_eq!(
                        row.contains(r),
                        live[i],
                        "width={width} row={i} r={r} active={active:?}"
                    );
                }
            }
        };
        compare(&all, handlers, &List::from_elem(true, code.len()));
        for &(unreachable, cold) in loop_masks {
            let reached: List<_> = (0..code.len()).map(|i| i != unreachable).collect();
            let deopt: List<_> = (0..code.len()).map(|i| i == cold).collect();
            let active: List<_> = (0..code.len()).map(|i| reached[i] && !deopt[i]).collect();
            let header = loop_header_liveness(&body, &edges, &reached, &deopt, width);
            compare(&[header], &[], &active);
        }
    }
}

#[test]
fn fan_in_cycles_and_read_modify_write_match_the_scan() {
    let never = usize::MAX;
    // Three edges converge at 4. The branch at 5 needs a second pass
    // through the backedge. r64 is read before being overwritten.
    check(
        &[
            (
                I::JmpIf {
                    cond: Reg(0),
                    offset: 4,
                },
                None,
                Some(&[0]),
                Some(4),
            ),
            (
                I::JmpNot {
                    cond: Reg(1),
                    offset: 3,
                },
                None,
                Some(&[1]),
                Some(4),
            ),
            (
                I::LoadI {
                    dst: Reg(63),
                    value: 9,
                },
                Some(63),
                Some(&[]),
                None,
            ),
            (
                I::Mov {
                    dst: Reg(1),
                    src: Reg(65),
                },
                Some(1),
                Some(&[65]),
                None,
            ),
            (
                I::BinaryI {
                    op: BinaryIntOp::Add,
                    dst: Reg(64),
                    a: Reg(64),
                    b: Reg(63),
                },
                Some(64),
                Some(&[64, 63]),
                None,
            ),
            (
                I::JmpIf {
                    cond: Reg(255),
                    offset: -4,
                },
                None,
                Some(&[255]),
                Some(1),
            ),
            (
                I::Call {
                    dst: Reg(3),
                    func_id: 1,
                    args: RegRange::new(Reg(62), 4),
                },
                Some(3),
                Some(&[62, 63, 64, 65]),
                None,
            ),
            (I::Jmp { offset: -7 }, None, Some(&[]), Some(0)),
        ],
        &[],
        &[1, 63, 64, 65, 66, 255, 256],
        &[
            (never, never),
            (never, 4),
            (never, 6),
            (3, never),
            (never, 0),
            (0, never),
        ],
    );
}

#[test]
fn handlers_read_the_pre_write_register_even_on_a_terminal_edge() {
    // The second handler (at 1) is discovered late in the backwards scan.
    // Its input r64 must survive the successful destination kill at 4.
    check(
        &[
            (I::Jmp { offset: 2 }, None, Some(&[]), Some(2)),
            (I::Ret { value: Reg(64) }, None, Some(&[64]), None),
            (I::TryBegin { handler_offset: 5 }, None, Some(&[]), None),
            (I::TryBegin { handler_offset: -2 }, None, Some(&[]), None),
            (
                I::CallM {
                    dst: Reg(64),
                    receiver: Reg(0),
                    method_id: 7,
                    args: RegRange::new(Reg(253), 3),
                },
                Some(64),
                Some(&[0, 253, 254, 255]),
                None,
            ),
            (I::TryEnd, None, Some(&[]), None),
            (I::RetV, None, Some(&[]), None),
            (I::Throw { error: Reg(63) }, None, Some(&[63]), None),
        ],
        &[1, 7],
        &[64, 65, 256],
        &[],
    );
}

#[test]
fn opaque_use_and_missing_handler_conservatively_keep_the_window() {
    check(
        &[
            (
                I::LoadI {
                    dst: Reg(64),
                    value: 1,
                },
                Some(64),
                Some(&[]),
                None,
            ),
            (I::GetException { dst: Reg(0) }, None, None, None),
            (I::RetV, None, Some(&[]), None),
            (I::Ret { value: Reg(255) }, None, Some(&[255]), None),
        ],
        &[],
        &[0, 1, 64, 65, 256],
        &[(usize::MAX, 1)],
    );
    let body = [(0, 2, I::TryBegin { handler_offset: -3 }), (2, 3, I::RetV)];
    let live = compute_function_liveness(&body, &Map::new(), &[None, None], 65);
    assert_eq!(live.len(), 2);
    for row in live.iter() {
        for r in 0..usize::from(MAX_JIT_REGISTERS) {
            assert_eq!(row.contains(r), r < 65);
        }
    }
}
