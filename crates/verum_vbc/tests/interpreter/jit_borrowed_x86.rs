//! Cross-host encoding checks. The synthetic child addresses are never executed.
use super::{X86CallingConv, emit_borrowed_group_for_abi};
use crate::jit::{
    borrowed_run::{MAX_READERS, Reader, ReaderWindow},
    verify::{MAX_JIT_REGISTERS, MAX_JIT_VIEWS},
};
use verum_common::List;

fn contains(code: &[u8], pattern: &[u8]) -> bool {
    code.windows(pattern.len()).any(|window| window == pattern)
}

#[test]
fn borrowed_group_sysv_and_win64_share_one_balanced_exit() {
    for registers in [1, 13, MAX_JIT_REGISTERS] {
        check_result_offsets(registers);
    }
}

fn check_result_offsets(registers: u16) {
    let window = ReaderWindow::new(registers).unwrap();
    let readers = List::from_iter((0..MAX_READERS).map(|index| Reader {
        entry_ptr: 0x1234_5000 + index,
        view_start: (index * MAX_JIT_VIEWS) as u16,
    }));
    for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
        let code = emit_borrowed_group_for_abi(readers.as_slice(), window, abi);
        let code = code.as_slice();
        let win = abi == X86CallingConv::Win64;
        let frame = if win { 56 } else { 8 };
        assert!(code.starts_with(&[0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56]));
        let epilogue = [
            0x48, 0x83, 0xc4, frame, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3,
        ];
        assert!(code.ends_with(&epilogue));
        let exit = code.len() - epilogue.len();
        let mut cursor = code
            .windows(4)
            .position(|w| w == [0x48, 0x83, 0xec, frame])
            .unwrap()
            + 4;
        if win {
            // Incoming view table is at original RSP+40 before the four pushes.
            assert!(contains(&code[..cursor], &[0x4c, 0x8b, 0x64, 0x24, 72]));
        } else {
            assert!(contains(&code[..cursor], &[0x4d, 0x89, 0xc4])); // r12 <- r8
        }
        for (i, reader) in readers.iter().enumerate() {
            let call = cursor
                + code[cursor..]
                    .windows(3)
                    .position(|w| w == [0x41, 0xff, 0xd3])
                    .unwrap();
            let setup = &code[cursor..call];
            assert!(setup.starts_with(&[0x48, 0x31, 0xc0, 0x48, 0x89, 0x03])); // regs[0] = 0
            assert!(setup.ends_with(&(reader.entry_ptr as u32).to_le_bytes()));
            let result = ((usize::from(registers) + i) * 8) as u32;
            // RBX-relative LEA uses a signed byte through offset 127, then
            // a dword. Exercise both forms in the same sequence of calls.
            if let Ok(short) = i8::try_from(result) {
                let out = if win {
                    [0x4c, 0x8d, 0x43]
                } else {
                    [0x48, 0x8d, 0x53]
                };
                assert!(
                    setup
                        .windows(4)
                        .any(|w| w[..3] == out && w[3] == short as u8)
                );
            } else {
                let out = if win {
                    [0x4c, 0x8d, 0x83]
                } else {
                    [0x48, 0x8d, 0x93]
                };
                assert!(
                    setup
                        .windows(7)
                        .any(|w| w[..3] == out && w[3..] == result.to_le_bytes())
                );
            }
            if i > 0 {
                let view = if win {
                    [0x4d, 0x8d, 0x94, 0x24]
                } else {
                    [0x4d, 0x8d, 0x84, 0x24]
                };
                let disp = u32::from(reader.view_start) * 16;
                assert!(
                    setup
                        .windows(8)
                        .any(|w| w[..4] == view && w[4..] == disp.to_le_bytes())
                );
            }
            if win {
                assert!(contains(setup, &[0x4c, 0x89, 0x54, 0x24, 32])); // views
                assert!(contains(setup, &[0x48, 0x89, 0x44, 0x24, 40])); // retired
                assert!(contains(setup, &[0x48, 0x89, 0x44, 0x24, 48])); // context
            } else {
                assert!(contains(setup, &[0x49, 0x89, 0xc1])); // retired
                assert!(contains(setup, &[0x48, 0x89, 0x04, 0x24])); // context
            }
            cursor = call + 3;
            if i + 1 < readers.len() {
                // test eax,eax / jne rel32. All early exits preserve the status.
                assert_eq!(&code[cursor..cursor + 4], &[0x85, 0xc0, 0x0f, 0x85]);
                let rel = i32::from_le_bytes(code[cursor + 4..cursor + 8].try_into().unwrap());
                cursor += 8;
                assert_eq!(cursor as i32 + rel, exit as i32);
            }
        }
        assert_eq!(cursor, exit);
    }
}

// Two symbolic slabs differ only above bit 31. Calling the first reader
// again must load its own complete address on each ABI.
#[cfg(target_pointer_width = "64")]
#[test]
fn borrowed_group_x86_keeps_absolute_targets_across_slabs() {
    let first = 0x1234_2345_1000_usize;
    let later = 0x5678_2345_1000_usize;
    let addresses = [first, later, first];
    let readers = addresses.map(|entry_ptr| Reader {
        entry_ptr,
        view_start: 0,
    });
    for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
        let code = emit_borrowed_group_for_abi(&readers, ReaderWindow::new(7).unwrap(), abi);
        let mut targets = List::new();
        for call in code.as_slice().windows(13) {
            if call[10..] == [0x41, 0xff, 0xd3] {
                assert_eq!(call[..2], [0x49, 0xbb]); // movabs r11, imm64
                targets.push(usize::from_le_bytes(call[2..10].try_into().unwrap()));
            }
        }
        assert_eq!(targets.as_slice(), &addresses);
    }
}
