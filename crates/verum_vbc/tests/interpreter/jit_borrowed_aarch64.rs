//! A maximum-size group with distinct physical layouts. No synthetic entry runs.
use crate::jit::{
    aarch64::emit_borrowed_group,
    borrowed_run::{MAX_READERS, Reader, ReaderWindow},
    verify::{MAX_JIT_REGISTERS, MAX_JIT_VIEWS},
};
use verum_common::List;

#[test]
fn borrowed_group_aarch64_preserves_full_offsets_and_exits_from_every_reader() {
    for registers in [1, 13, MAX_JIT_REGISTERS] {
        check_result_offsets(registers);
    }
}

fn check_result_offsets(registers: u16) {
    let window = ReaderWindow::new(registers).unwrap();
    let readers = List::from_iter((0..MAX_READERS).map(|index| Reader {
        entry_ptr: 0x1000 + index * 4,
        view_start: (index * MAX_JIT_VIEWS) as u16,
    }));
    let code = emit_borrowed_group(readers.as_slice(), window).unwrap();
    let words = List::from_iter(
        code.as_slice()
            .chunks_exact(4)
            .map(|w| u32::from_le_bytes(w.try_into().unwrap())),
    );
    let words = words.as_slice();
    assert_eq!(words.len() * 4, code.len());
    // 48 bytes, aligned. Restore the incoming LR and the four shared pointers.
    assert_eq!(words[0], 0xa9bd_7bfd);
    let exit = words.len() - 4;
    assert_eq!(
        &words[exit..],
        &[0xa942_5bf5, 0xa941_53f3, 0xa8c3_7bfd, 0xd65f_03c0],
    );
    let mut seen = 0;
    for (pc, &word) in words.iter().enumerate() {
        if word != 0xd63f_0180 {
            // blr x12
            continue;
        }
        let reader = &readers[seen];
        let setup = &words[pc - 9..pc];
        assert_eq!(setup[0], 0xf900_027f); // str xzr, [x19]
        let add = |word: u32, expected: u32| {
            assert_eq!(word & !0x003f_fc00, expected);
            (word >> 10) & 0xfff
        };
        assert_eq!(
            add(setup[3], 0x9100_0262),
            8 * (u32::from(registers) + seen as u32)
        );
        assert_eq!(
            add(setup[5], 0x9100_02a4),
            16 * u32::from(reader.view_start)
        );
        assert_eq!(setup[6..8], [0xd280_0005, 0xd280_0006]); // retired, ctx
        assert_eq!(setup[8], 0xd280_000c | ((reader.entry_ptr as u32) << 5));
        seen += 1;
        let next = pc + 1;
        if seen < readers.len() {
            let branch = words[next];
            assert_eq!(branch & 0xff00_001f, 0x3500_0000); // cbnz w0, status is u32
            assert_eq!(next + ((branch >> 5) & 0x7ffff) as usize, exit);
        } else {
            assert_eq!(next, exit);
        }
    }
    assert_eq!(seen, readers.len());
}

// Model a reader in an older slab, one in a later slab, then the old reader
// again. The low 32 bits coincide. No executable mapping or invocation.
#[cfg(target_pointer_width = "64")]
#[test]
fn borrowed_group_aarch64_keeps_absolute_targets_across_slabs() {
    let first = 0x1234_2345_1000_usize;
    let later = 0x5678_2345_1000_usize;
    let addresses = [first, later, first];
    let readers = addresses.map(|entry_ptr| Reader {
        entry_ptr,
        view_start: 0,
    });
    let code = emit_borrowed_group(&readers, ReaderWindow::new(7).unwrap()).unwrap();
    let mut targets = List::new();
    let mut value = None;
    for chunk in code.as_slice().chunks_exact(4) {
        let word = u32::from_le_bytes(chunk.try_into().unwrap());
        let shift = ((word >> 21) & 3) * 16;
        let part = ((word >> 5) & 0xffff) as usize;
        match word & 0xff80_001f {
            0xd280_000c => value = Some(part << shift), // movz x12
            0xf280_000c => {
                let prev = value.unwrap(); // movk x12
                value = Some((prev & !(0xffff_usize << shift)) | (part << shift));
            }
            _ if word == 0xd63f_0180 => targets.push(value.take().unwrap()), // blr x12
            _ => {}
        }
    }
    assert_eq!(targets.as_slice(), &addresses);
}
