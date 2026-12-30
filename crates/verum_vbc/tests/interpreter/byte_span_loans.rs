//! Only the successful, closed return can retire a span reader's two loans.
use super::*;
use verum_vbc::instruction::MemSubOpcode::{BytesCmp, BytesFindByte};

pub(super) fn spans(find: bool, replace_alias: bool) -> List<I> {
    let dst = if replace_alias { 5 } else { 9 };
    let mut code = List::from(vec![
        text(TextSubOpcode::ByteLen, 2, 0),
        text(TextSubOpcode::ByteLen, 3, 1),
        text(TextSubOpcode::AsBytes, 4, 0),
        I::Mov {
            dst: Reg(5),
            src: Reg(4),
        },
        text(TextSubOpcode::AsBytes, 6, 1),
        I::Mov {
            dst: Reg(7),
            src: Reg(6),
        },
        I::LoadI {
            dst: Reg(8),
            value: 0,
        },
    ]);
    if find {
        code.push(I::GetE {
            dst: Reg(9),
            arr: Reg(7),
            idx: Reg(8),
        });
        code.push(I::MemExtended {
            sub_op: BytesFindByte.to_byte(),
            operands: vec![dst, 5, 8, 2, 9],
        });
    } else {
        code.push(I::MemExtended {
            sub_op: BytesCmp.to_byte(),
            operands: vec![dst, 5, 8, 2, 7, 8, 3],
        });
    }
    code.push(I::DropTyped {
        src: Reg(7),
        type_ref: borrowed(),
    });
    if !replace_alias {
        code.push(I::DropTyped {
            src: Reg(5),
            type_ref: borrowed(),
        });
    }
    code.push(I::Ret {
        value: Reg(u16::from(dst)),
    });
    code
}

#[test]
fn span_reads_retire_both_views_except_on_live_alias_reuse() {
    for find in [false, true] {
        for replace in [false, true] {
            let code = spans(find, replace);
            let mut ordinary = machine(&code, INT, false);
            let mut checked = machine(&code, INT, true);
            for (left, right, index, ordering) in [
                ("abc", "abc", 0, 0),
                ("Ω/longer", "/", 2, 1),
                ("a\0b", "\0", 1, 1),
                ("", "x", -1, -1),
                ("abc", "x", -1, -1),
            ] {
                let mut steps = None;
                for (vm, verified) in [(&mut ordinary, false), (&mut checked, true)] {
                    let args = [arg(vm, left), arg(vm, right)];
                    let before = vm.state.heap.stats().clone();
                    let start = vm.state.global_instruction_count;
                    let out = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
                    assert_eq!(out.try_as_i64(), Some(if find { index } else { ordering }));
                    let count = vm.state.global_instruction_count - start;
                    assert_eq!(*steps.get_or_insert(count), count);
                    let after = vm.state.heap.stats();
                    assert_eq!(after.total_allocs - before.total_allocs, 2);
                    let charged = 2 * (verum_common::layout::OBJECT_HEADER_SIZE as u64 + 16)
                        + args
                            .iter()
                            .filter(|s| s.is_small_string())
                            .map(|s| s.as_small_string().len() as u64)
                            .sum::<u64>();
                    let private = verified && !replace;
                    assert_eq!(after.total_bytes - before.total_bytes, charged);
                    assert_eq!(
                        after.elided_allocs - before.elided_allocs,
                        if private { 2 } else { 0 }
                    );
                    assert_eq!(
                        after.elided_bytes - before.elided_bytes,
                        if private { charged } else { 0 }
                    );
                    assert_eq!(
                        after.total_frees - before.total_frees,
                        if verified && !replace { 2 } else { 0 },
                        "find={find}, replace={replace}"
                    );
                    assert_eq!(vm.state.read_text(args[0]).as_deref(), Some(left));
                    assert_eq!(vm.state.read_text(args[1]).as_deref(), Some(right));
                }
            }
        }
    }
}

#[test]
fn invalid_span_keeps_both_descriptors_and_original_diagnostic() {
    for find in [false, true] {
        let mut code = spans(find, false);
        // Pass the other view's larger length, including the very last
        // operand of BytesCmp. This remains valid wire and fails at runtime.
        let I::MemExtended { operands, .. } = &mut code[if find { 8 } else { 7 }] else {
            unreachable!()
        };
        if find {
            operands[3] = 3
        } else {
            operands[6] = 2
        }
        let run = |verified| {
            let mut vm = machine(&code, INT, verified);
            let small = arg(&mut vm, "a");
            let big = arg(&mut vm, "longer text");
            let args = if find { [small, big] } else { [big, small] };
            let before = vm.state.heap.stats().clone();
            let err = vm
                .execute_function_with_args(FunctionId(0), &args)
                .unwrap_err();
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 2);
            assert_eq!(after.elided_allocs, before.elided_allocs);
            assert_eq!(after.elided_bytes, before.elided_bytes);
            assert_eq!(after.total_frees, before.total_frees);
            for (reg, src) in [(5, args[0]), (7, args[1])] {
                let view = vm.state.registers.get(0, Reg(reg));
                assert!(vm.state.heap.contains(view.as_ptr()));
                assert_eq!(vm.state.read_text(view), vm.state.read_text(src));
            }
            (
                format!("{err:?}"),
                vm.state.pc(),
                vm.state.global_instruction_count,
            )
        };
        let baseline = run(false);
        assert!(baseline.0.contains("out of bounds"));
        assert_eq!(run(true), baseline);
    }
}

// Even a branch not taken must prove which slots are integer inputs and
// which are live loans. A register number alone is insufficient evidence.
#[test]
fn incompatible_span_input_on_a_cold_return_revokes_retirement() {
    for find in [false, true] {
        let operation = if find { 8 } else { 7 };
        let last = if find { 4 } else { 6 };
        for changed in 0..=last {
            let mut code = spans(find, false);
            let mut cold = code[operation].clone();
            if changed != 0 {
                let I::MemExtended { operands, .. } = &mut cold else {
                    unreachable!()
                };
                // Swap the fact, without changing the number of registers.
                operands[changed] = if changed == 1 || (!find && changed == 4) {
                    2
                } else {
                    7
                };
            }
            for (offset, step) in [
                I::LoadTrue { dst: Reg(2) },
                I::JmpIf {
                    cond: Reg(2),
                    offset: 4,
                },
                text(TextSubOpcode::ByteLen, 2, 0),
                cold,
                I::Ret { value: Reg(9) },
                text(TextSubOpcode::ByteLen, 2, 0),
            ]
            .into_iter()
            .enumerate()
            {
                code.insert(operation + offset, step);
            }
            let mut vm = machine(&code, INT, true);
            let args = [arg(&mut vm, "Ω"), arg(&mut vm, "Ω")];
            let before = vm.state.heap.stats().total_frees;
            let out = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
            assert_eq!(out.try_as_i64(), Some(0));
            assert_eq!(
                vm.state.heap.stats().total_frees - before,
                if changed == 0 { 2 } else { 0 },
                "find={find}, changed={changed}"
            );
        }
    }
}
