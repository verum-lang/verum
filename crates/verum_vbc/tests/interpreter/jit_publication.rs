//! T6979. Host refusal after the copy must leave every older entry executable.
use super::*;

#[cfg(target_arch = "x86_64")]
fn constant(value: u8) -> [u8; 6] {
    // mov eax, imm32; ret
    [0xb8, value, 0, 0, 0, 0xc3]
}
#[cfg(target_arch = "aarch64")]
fn constant(value: u8) -> [u8; 8] {
    // mov w0, imm16; ret
    let mov = (0x5280_0000u32 | (u32::from(value) << 5)).to_le_bytes();
    [mov[0], mov[1], mov[2], mov[3], 0xc0, 0x03, 0x5f, 0xd6]
}

unsafe fn call(entry: NonNull<u8>) -> u32 {
    // SAFETY: tests pass only installed `constant` entries, with the owner
    // still live and the exact host signature.
    let f: unsafe extern "C" fn() -> u32 = unsafe { std::mem::transmute(entry.as_ptr()) };
    // SAFETY: same contract as above.
    unsafe { f() }
}

#[test]
fn failed_append_cannot_reopen_published_pages_or_reuse_a_partially_sealed_span() {
    let mut arena = ExecCodeArena::new();
    let bytes = constant(19);
    let old = arena.allocate(&bytes).unwrap();
    let mapped = arena.total_mapped_bytes();
    let pieces = [&bytes[..]];
    let batch = Batch::new(&pieces).unwrap();
    let mut refused = None;
    let failure = arena.append(batch.len, |dst, span| {
        // Validate page separation before emulating refusal after actual sealing.
        if !cfg!(all(target_arch = "aarch64", target_os = "macos")) {
            let page = page_size().unwrap();
            assert_eq!(dst.addr().get() % page, 0);
            assert_ne!(old.addr().get() / page, dst.addr().get() / page);
            assert_eq!(span, page);
        }
        refused = Some((dst, span));
        // SAFETY: append provided a fresh exclusive range with room for batch.
        unsafe { publish(&batch, dst, span) }?;
        Err(ExecMemError::HostPermissionDenied(
            "refused publication".into(),
        ))
    });
    assert!(matches!(
        failure,
        Err(ExecMemError::HostPermissionDenied(_))
    ));
    assert_eq!(arena.total_code_bytes(), bytes.len());
    assert_eq!(arena.total_mapped_bytes(), mapped);
    let (discarded, span) = refused.unwrap();
    let new = arena.allocate(&constant(47)).unwrap();
    // An unsuccessful first publication in a new slab releases that slab.
    // On a reused slab the failed span must stay retired.
    if mapped >= 3 * span {
        assert_eq!(arena.slab_count(), 1);
        assert_eq!(new.addr().get(), discarded.addr().get() + span);
    }
    assert_eq!(arena.total_code_bytes(), bytes.len() * 2);
    // SAFETY: both successful entries are still owned by arena.
    unsafe {
        assert_eq!(call(old), 19);
        assert_eq!(call(new), 47);
    }
}

#[test]
fn fresh_slab_refusal_and_invalid_batch_do_not_change_accounting() {
    let mut arena = ExecCodeArena::new();
    let code = constant(7);
    let old = arena.allocate(&code).unwrap();
    let mapped = arena.total_mapped_bytes();
    let prior = arena.slabs[0].used;
    let failure = arena.append(mapped + 1, |_, _| {
        Err(ExecMemError::HostPermissionDenied("denied".into()))
    });
    assert!(failure.is_err());
    assert_eq!(
        arena.allocate_batch(&[&code, &[], &code]).unwrap_err(),
        ExecMemError::EmptyCode
    );
    assert!(arena.allocate_batch(&[]).unwrap().is_empty());
    assert!(arena.append(usize::MAX, |_, _| unreachable!()).is_err());
    assert_eq!(arena.slabs[0].used, prior);
    assert_eq!(arena.slab_count(), 1);
    assert_eq!(arena.total_mapped_bytes(), mapped);
    assert_eq!(arena.total_code_bytes(), code.len());
    // SAFETY: old was published by this still-live arena.
    assert_eq!(unsafe { call(old) }, 7);
}

#[test]
fn one_batch_packs_256_entries_in_order_without_page_gaps() {
    let mut arena = ExecCodeArena::new();
    let code: List<_> = (0..=u8::MAX).map(constant).collect();
    let slices: List<_> = code.iter().map(|bytes| bytes.as_slice()).collect();
    let entries = arena.allocate_batch(&slices).unwrap();
    assert_eq!(entries.len(), 256);
    assert_eq!(arena.slab_count(), 1);
    assert_eq!(
        arena.total_mapped_bytes(),
        DEFAULT_ARENA_SLAB_BYTES.max(page_size().unwrap())
    );
    assert_eq!(
        arena.total_code_bytes(),
        255 * ARENA_CODE_ALIGN + code[255].len()
    );
    for (i, &entry) in entries.iter().enumerate() {
        assert_eq!(
            entry.addr().get(),
            entries[0].addr().get() + i * ARENA_CODE_ALIGN
        );
        // SAFETY: all entries in this published batch are constants.
        assert_eq!(unsafe { call(entry) }, i as u32);
    }
}
