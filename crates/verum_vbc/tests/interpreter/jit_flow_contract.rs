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
        targets.push(target.map(|i| FullIndex::new(i).expect("bounded oracle edge")));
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
            let graph = LoopGraph { start: 0, body: &body, targets: &targets, deopt: &deopt };
            let header = loop_header_liveness(&graph, &reached, width);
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

#[test]
fn text_transfers_share_the_native_word_order_and_keep_aliased_inputs_live() {
    use crate::instruction::TextSubOpcode as T;

    let never = usize::MAX;
    let cases: [(T, _, &'static [u16]); 7] = [
        (T::Trim, vec![0x80, 128, 0x80, 128, 0x80, 255], &[128, 255]),
        (T::Split, vec![0x80, 128, 63, 0x80, 128], &[63, 128]),
        (T::Eq, vec![0x80, 128, 64, 64], &[64, 64]),
        (T::HasPrefix, vec![0x80, 128, 63, 64], &[63, 64]),
        (T::HasSuffix, vec![0x80, 128, 64, 63], &[64, 63]),
        (T::ByteLen, vec![0x80, 128, 64], &[64]),
        (T::IntToText, vec![0x80, 128, 0x80, 255], &[255]),
    ];
    for (op, payload, expected) in cases {
        let instr = I::TextExtended {
            sub_op: op as u8,
            operands: payload,
        };
        let mut inputs = List::new();
        let dst = osr_instr_flow(&instr, |r| inputs.push(r.0));
        assert_eq!(dst, Some(Reg(128)));
        assert_eq!(inputs.as_slice(), expected);
        check(
            &[
                (instr, Some(128), Some(expected), None),
                (I::Ret { value: Reg(128) }, None, Some(&[128]), None),
            ],
            &[],
            &[64, 128, 129, 256],
            &[(never, never), (never, 1), (0, never)],
        );
    }
}

#[test]
fn rejected_text_envelopes_never_kill_registers_in_the_interpreter_fallback() {
    use crate::instruction::TextSubOpcode as T;

    for (sub_op, operands) in [
        (T::ByteLen as u8, vec![0x80, 1, 2]), // overlong dst
        (T::IntToText as u8, vec![1, 0x80, 2]), // overlong src
        (T::Trim as u8, vec![1, 2, 0x80]), // truncated mode
        (T::Split as u8, vec![1, 2, 3, 4]), // trailing operand
        (T::FxHash as u8, vec![1, 2]), // no native transfer
        (0xff, vec![1, 2, 3]),
    ] {
        let instr = I::TextExtended { sub_op, operands };
        assert!(osr_assignment(&instr).is_none());
        assert_eq!(osr_instr_flow(&instr, |_| panic!("partial read")), None);
        check(&[(instr, None, None, None)], &[], &[4, 256], &[]);
    }
}

#[test]
fn conditional_reads_and_list_retirement_preserve_the_native_input_set() {
    let list = I::DropTyped {
        src: Reg(127),
        type_ref: TypeRef::Instantiated {
            base: TypeId::LIST,
            args: vec![TypeRef::Concrete(TypeId::TEXT)],
        },
    };
    // Both forms read the old owner. Only Text has a native slot write.
    let text = I::DropTyped {
        src: Reg(127),
        type_ref: TypeRef::Concrete(TypeId::TEXT),
    };
    for (op, expected) in [(&list, None), (&text, Some(Reg(127)))] {
        let mut read = List::new();
        assert_eq!(osr_instr_flow(op, |r| read.push(r)), expected);
        assert_eq!(read.as_slice(), &[Reg(127)]);
    }
    let never = usize::MAX;
    let cases: [(BitwiseOp, &'static [u16]); 2] =
        [(BitwiseOp::Not, &[1]), (BitwiseOp::And, &[1, 255])];
    for (op, inputs) in cases {
        check(
            &[
                (
                    I::JmpCmp {
                        op: CompareOp::Lt,
                        a: Reg(63),
                        b: Reg(64),
                        offset: 3,
                    },
                    None,
                    Some(&[63, 64]),
                    Some(3),
                ),
                (
                    I::Bitwise {
                        op,
                        dst: Reg(128),
                        a: Reg(1),
                        b: Reg(255),
                    },
                    Some(128),
                    Some(inputs),
                    None,
                ),
                (I::Ret { value: Reg(128) }, None, Some(&[128]), None),
                (list.clone(), Some(127), Some(&[127]), None),
                (I::RetV, None, Some(&[]), None),
            ],
            &[],
            &[64, 65, 128, 129, 256],
            &[(never, never), (never, 1), (never, 3), (3, never)],
        );
    }
}

#[test]
fn call_inputs_cover_every_arity_without_wrapping_into_live_slots() {
    let width = usize::from(MAX_JIT_REGISTERS);
    let dst = Reg(128);
    let inspect = |start: u16, count: u8| {
        let call = I::Call {
            dst,
            func_id: 1,
            args: RegRange::new(Reg(start), count),
        };
        // Synthetic ranges outside the wire domain exercise the transfer
        // alone. They do not bypass validation to enter a native region.
        let body = [(0, 1, call), (1, 2, I::Ret { value: dst })];
        let mut seen = 0usize;
        let written = osr_instr_flow(&body[0].2, |arg| {
            let index = usize::from(start) + seen;
            assert_eq!(arg.0, u16::try_from(index).unwrap_or(u16::MAX));
            seen += 1;
        });
        assert_eq!(written, Some(dst));
        assert_eq!(seen, usize::from(count));
        let rows = compute_function_liveness(&body, &Map::new(), &[None; 2], width);
        let graph = LoopGraph { start: 0, body: &body, targets: &[None; 2], deopt: &[false; 2] };
        let header = loop_header_liveness(&graph, &[true; 2], width);
        assert_eq!(header, rows[0]);
        let first = usize::from(start);
        let range = first..first + usize::from(count);
        for r in 0..width {
            assert_eq!(header.contains(r), range.contains(&r), "{start}+{count} r{r}");
        }
    };
    for count in 0..=u8::MAX {
        // r128 is killed unless it is also an input.
        inspect(1, count);
    }
    inspect(255, 2);
    inspect(Reg::MAX, u8::MAX);
    inspect(u16::MAX - 1, u8::MAX);
}
