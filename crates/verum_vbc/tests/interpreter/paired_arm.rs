//! Pair layout and side exits are checked even when the host is not ARM64.
use super::emit_reader_pair;
use crate::{
    instruction::{CompareOp, Opcode, UnaryFloatOp},
    jit::borrowed_run::{GateOp, PairGate, Reader, ReaderWindow},
};
use verum_common::List;

fn gate(op: CompareOp, required: bool) -> PairGate {
    use GateOp::*;
    PairGate {
        ops: List::from_iter([
            Input,
            Float(0.0f64.to_bits()),
            Binary(Opcode::MulF, 0, 1),
            Unary(UnaryFloatOp::Neg, 2),
            Unary(UnaryFloatOp::Abs, 3),
            Float(2.0f64.to_bits()),
            Binary(Opcode::AddF, 4, 5),
            Binary(Opcode::SubF, 6, 5),
            Compare(op, 0, 7),
            Unit, // The test need not be the final SSA value.
        ]),
        test: 8,
        required,
        suffix: false,
    }
}

#[test]
fn arm_pair_offsets_and_exit_polarity() {
    use CompareOp::*;
    let readers = [0x1000, 0x2000].map(|entry_ptr| Reader {
        entry_ptr,
        view_start: 0,
    });
    let window = ReaderWindow::new(256).unwrap();
    for (op, cond) in [(Eq, 0), (Ne, 1), (Lt, 4), (Le, 9), (Gt, 12), (Ge, 10)] {
        for required in [false, true] {
            let code = emit_reader_pair(&readers, window, &gate(op, required)).unwrap();
            let words = List::from_iter(
                code.as_slice()
                    .chunks_exact(4)
                    .map(|b| u32::from_le_bytes(b.try_into().unwrap())),
            );
            let exit = words.len() - 4;
            let mut calls = 0;
            let mut exits = List::new();
            for (pc, &word) in words.iter().enumerate() {
                if word == 0xd63f_0180 {
                    // blr x12
                    let result = 256 + 1 + 2 * calls;
                    assert_eq!(words[pc - 6], 0x9100_0262 | (result * 8 << 10));
                    assert_eq!(words[pc - 4], 0x9100_02a4); // common view base
                    calls += 1;
                }
                let opcode = word & 0xff00_001f;
                if matches!(
                    opcode,
                    0x3500_0000 | 0x5400_0006 | 0xb400_0009 | 0xb500_0009
                ) {
                    assert_eq!(pc + ((word >> 5) & 0x7ffff) as usize, exit);
                    exits.push(opcode);
                }
            }
            assert_eq!(calls, 2);
            assert!(words.contains(&(0x9a9f_07e9 | ((cond ^ 1) << 12)))); // cset x9
            assert_eq!(
                exits.as_slice(),
                &[
                    0x3500_0000, // A status in w0
                    0x5400_0006, // raw A unordered
                    0x5400_0006,
                    0x5400_0006,
                    0x5400_0006, // mul, add, sub
                    if required { 0xb400_0009 } else { 0xb500_0009 },
                ]
            );
        }
    }
}

#[test]
fn arm_pair_resolves_only_the_selected_suffix_before_resetting_fuel() {
    let readers = [0x1000, 0x2000].map(|entry_ptr| Reader {
        entry_ptr,
        view_start: 0,
    });
    let window = ReaderWindow::new(3).unwrap();
    for suffix in [false, true] {
        let mut g = gate(CompareOp::Lt, true);
        g.suffix = suffix;
        let code = emit_reader_pair(&readers, window, &g).unwrap();
        let words = List::from_iter(
            code.as_slice()
                .chunks_exact(4)
                .map(|b| u32::from_le_bytes(b.try_into().unwrap())),
        );
        let words = words.as_slice();
        let indices = |op| {
            List::from_iter(
                words
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &word)| (word == op).then_some(i)),
            )
        };
        let calls = indices(0xd63f_0180); // blr x12
        let exit = words.len() - 4;
        assert_eq!(calls.len(), if suffix { 3 } else { 2 });
        assert_eq!(words[calls[0] - 2], 0xd280_0006); // ctx A = null
        assert_eq!(words[calls[calls.len() - 1] - 2], 0xd280_0006); // ctx B = null
        if !suffix {
            assert_eq!(words[0], 0xa9bd_7bfd);
            assert!(indices(0xf900_1be6).is_empty());
            assert!(indices(0xf940_1be0).is_empty());
            continue;
        }
        assert_eq!(words[0], 0xa9bc_7bfd); // 64-byte frame
        assert_eq!(words[exit + 2], 0xa8c4_7bfd);
        let saved = indices(0xf900_1be6); // str x6, [sp, #48]
        let ctx = indices(0xf940_1be0); // ldr x0, [sp, #48]
        assert_eq!((saved.len(), ctx.len()), (1, 1));
        assert!(saved[0] < calls[0] && calls[0] < ctx[0] && ctx[0] < calls[1]);
        let skip = ctx[0] - 3;
        assert_eq!(words[skip] & 0xff00_001f, 0xb400_0009);
        assert_eq!(&words[skip + 1..ctx[0]], &[0xd280_0069, 0xf900_0e69]); // phase 3
        let decline = calls[1] + 3;
        assert_eq!(&words[calls[1] + 1..decline], &[0x7100_041f, 0xd280_0000]);
        assert_eq!(words[decline] & 0xff00_001f, 0x5400_0001);
        for pc in [skip, decline] {
            assert_eq!(pc + ((words[pc] >> 5) & 0x7ffff) as usize, exit);
        }
        let fuel = indices(0xf900_0289); // str x9, [x20]
        assert_eq!(fuel.len(), 1);
        assert!(decline < fuel[0] && fuel[0] < calls[2]);
        assert_eq!(
            &words[fuel[0] + 1..fuel[0] + 3],
            &[0xd280_0049, 0xf900_0e69]
        ); // phase 2
    }
}

#[test]
fn arm_pair_rejects_other_layouts_and_operations() {
    let mut readers = [0x1000, 0x2000].map(|entry_ptr| Reader {
        entry_ptr,
        view_start: 0,
    });
    let window = ReaderWindow::new(3).unwrap();
    let mut g = gate(CompareOp::Eq, true);
    assert!(emit_reader_pair(&readers[..1], window, &g).is_err());
    readers[1].view_start = 1;
    assert!(emit_reader_pair(&readers, window, &g).is_err());
    readers[1].view_start = 0;
    g.ops[2] = GateOp::Binary(Opcode::DivF, 0, 1);
    assert!(emit_reader_pair(&readers, window, &g).is_err());
}

#[cfg(target_arch = "aarch64")]
#[test]
fn arm_pair_preserves_first_return_and_only_resets_fuel_on_the_selected_arm() {
    use super::{AArch64Assembler, PatchKind, X0, X1, X2, X3, X4, X9, X10};
    use crate::jit::{
        JitArrayView, NATIVE_FUEL, NativeViews, STATUS_DEOPT_TO_TIER0, STATUS_DIVISION_BY_ZERO,
        exec_mem::ExecCodeBuffer, host_supports_native_jit, run_native_window,
    };
    if !host_supports_native_jit() {
        return;
    }

    // A returns view.data[0]. B returns its initial fuel plus the r0 placeholder
    // that A dirtied. Each reads its own status from the same immutable view.
    fn child(first: bool) -> ExecCodeBuffer {
        let mut asm = AArch64Assembler::new();
        asm.emit_ldr_x(X9, X4, 0);
        if first {
            asm.emit_ldr_x(X10, X9, 0);
            asm.emit_str_x(X10, X0, 0);
        } else {
            asm.emit_ldr_x(X10, X1, 0);
            asm.emit_ldr_x(X4, X0, 0);
            asm.emit_add_x(X10, X10, X4);
        }
        asm.emit_str_x(X10, X2, 0);
        asm.emit_ldr_x(X10, X1, 0);
        asm.emit_sub_imm(X10, X10, if first { 3 } else { 7 });
        asm.emit_str_x(X10, X1, 0);
        asm.emit_ldr_x(X0, X9, if first { 1 } else { 2 });
        let check = asm.pos();
        asm.emit(0);
        asm.emit_str_w(X0, X3);
        asm.patch_branch(check, asm.pos(), &PatchKind::Cbz(X0))
            .unwrap();
        asm.emit_ret();
        let code = List::from_iter(asm.words.iter().flat_map(|w| w.to_le_bytes()));
        ExecCodeBuffer::from_bytes(code.as_slice()).unwrap()
    }

    let children = [child(true), child(false)];
    let readers = children.each_ref().map(|rx| Reader {
        entry_ptr: rx.as_ptr() as usize,
        view_start: 0,
    });
    const W: usize = 3;
    let window = ReaderWindow::new(W as u16).unwrap();
    let mut scratch = [-1; W + 4 + 10];
    for required in [true, false] {
        let code = emit_reader_pair(&readers, window, &gate(CompareOp::Lt, required)).unwrap();
        let rx = ExecCodeBuffer::from_bytes(code.as_slice()).unwrap();
        let selected = if required { -1.5_f64 } else { 1.5_f64 };
        let cases = [
            (selected, 0, 0, 2),
            (-selected, 0, 0, 1),
            (f64::NAN, 0, 0, 1),
            (f64::from_bits(0x7ff0_0000_0000_0001), 0, 0, 1),
            (f64::NEG_INFINITY, 0, 0, 1), // infinity * zero
            (selected, 0, STATUS_DIVISION_BY_ZERO, 2),
            (selected, STATUS_DEOPT_TO_TIER0, 0, 0),
        ];
        for (a, status_a, status_b, phase) in cases {
            scratch[W + 3] = -1;
            let mut inputs = [a.to_bits(), u64::from(status_a), u64::from(status_b)];
            let views = [JitArrayView {
                data: inputs.as_mut_ptr(),
                len: 3,
            }];
            let exit = run_native_window(
                rx.as_ptr() as usize,
                &mut scratch,
                NativeViews::Fixed(&views),
                NATIVE_FUEL,
                &mut 0,
            )
            .unwrap();
            assert_eq!(exit.status, status_a | status_b);
            assert_eq!(exit.vbc_pc, exit.status);
            assert_eq!(scratch[W], phase);
            assert_eq!(
                exit.remaining_fuel,
                NATIVE_FUEL - if phase == 2 { 7 } else { 3 }
            );
            if phase != 0 {
                assert_eq!(scratch[W + 1] as u64, a.to_bits());
                assert_eq!(scratch[W + 2] as u64, NATIVE_FUEL - 3);
            }
            if phase == 2 {
                assert_eq!(scratch[W + 3] as u64, NATIVE_FUEL);
                let floats = [a, 0., a * 0., -(a * 0.), 0., 2., 2., 0.];
                assert_eq!(&scratch[W + 4..W + 12], &floats.map(|v| v.to_bits() as i64));
                assert_eq!(&scratch[W + 12..], &[i64::from(required), 0]);
            } else {
                assert_eq!(scratch[W + 3], -1);
            }
        }
    }
}
