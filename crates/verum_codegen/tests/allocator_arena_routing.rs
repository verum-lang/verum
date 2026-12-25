//! Regression tests for T5587: AOT small allocations route through `verum_alloc` /
//! `verum_dealloc` (2 MiB bump arena + 9-class freelist) instead of raw `mmap`
//! (`verum_os_alloc`), and `verum_alloc` is UB-free under LLVM `-O2` optimization.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_common::{List, Set, Text};
use verum_llvm::{
    OptimizationLevel,
    context::Context,
    memory_buffer::MemoryBuffer,
    targets::{InitializationConfig, Target},
    values::AnyValue,
};
use verum_vbc::VbcModule;

static OS_ALLOC_CALLS: AtomicUsize = AtomicUsize::new(0);
static OS_FREE_CALLS: AtomicUsize = AtomicUsize::new(0);
static LAST_OS_ALLOC_SIZE: AtomicUsize = AtomicUsize::new(0);
static LAST_OS_FREE_SIZE: AtomicUsize = AtomicUsize::new(0);
static BACKING: Mutex<Vec<Vec<u8>>> = Mutex::new(Vec::new());

extern "C" fn mock_os_alloc(size: u64) -> *mut u8 {
    OS_ALLOC_CALLS.fetch_add(1, Ordering::SeqCst);
    LAST_OS_ALLOC_SIZE.store(size as usize, Ordering::SeqCst);
    let mut buf = vec![0u8; size as usize];
    let ptr = buf.as_mut_ptr();
    BACKING.lock().unwrap().push(buf);
    ptr
}

extern "C" fn mock_os_free(ptr: *mut u8, size: u64) {
    OS_FREE_CALLS.fetch_add(1, Ordering::SeqCst);
    LAST_OS_FREE_SIZE.store(size as usize, Ordering::SeqCst);
    let mut backing = BACKING.lock().unwrap();
    if let Some(pos) = backing.iter().position(|b| b.as_ptr() == ptr as *const u8) {
        backing.swap_remove(pos);
    }
}

extern "C" fn mock_os_exit(code: i32) {
    panic!("unexpected verum_os_exit({code}) in allocator test");
}

#[test]
fn t5587_runtime_allocators_route_through_verum_alloc_and_verum_dealloc() {
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("t5587_ir_routing").with_debug_info(false),
    );
    lowering
        .lower_module(&VbcModule::new("t5587_ir_routing".into()))
        .expect("runtime lowering");
    let module = lowering.module();

    let checked_malloc = module
        .get_function("verum_checked_malloc")
        .expect("verum_checked_malloc")
        .print_to_string()
        .to_string();
    assert!(
        checked_malloc.contains("@verum_alloc(") && !checked_malloc.contains("@verum_os_alloc("),
        "verum_checked_malloc must call @verum_alloc, not raw @verum_os_alloc:\n{checked_malloc}"
    );

    let try_cbgr = module
        .get_function("verum_try_cbgr_allocate_aligned")
        .expect("verum_try_cbgr_allocate_aligned")
        .print_to_string()
        .to_string();
    assert!(
        try_cbgr.contains("@verum_alloc(") && !try_cbgr.contains("@verum_os_alloc("),
        "verum_try_cbgr_allocate_aligned must call @verum_alloc, not raw @verum_os_alloc:\n{try_cbgr}"
    );

    let cbgr_dealloc = module
        .get_function("verum_cbgr_retire_allocation")
        .expect("verum_cbgr_retire_allocation")
        .print_to_string()
        .to_string();
    assert!(
        cbgr_dealloc.contains("@verum_dealloc(") && !cbgr_dealloc.contains("@verum_os_free("),
        "verum_cbgr_retire_allocation must pair with @verum_dealloc:\n{cbgr_dealloc}"
    );

    // Ensure `verum_alloc` never computes an `inbounds` GEP in `try_bump` before
    // branching on null / available arena bytes (prevents LLVM -O2 poison UB).
    let verum_alloc_ir = module
        .get_function("verum_alloc")
        .expect("verum_alloc")
        .print_to_string()
        .to_string();
    assert!(
        verum_alloc_ir.contains("check_space:"),
        "verum_alloc must separate null check from bounds check before inbounds GEP:\n{verum_alloc_ir}"
    );
}

#[test]
fn t5587_verum_alloc_o2_reuses_freelist_refills_arenas_and_handles_edge_sizes() {
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::release("t5587_o2_exec").with_debug_info(false),
    );
    lowering
        .lower_module(&VbcModule::new("t5587_o2_exec".into()))
        .expect("runtime lowering");
    let full = lowering.module();

    // Extract verum_alloc, verum_dealloc, verum_checked_malloc and their globals,
    // replacing only verum_os_alloc / verum_os_free / verum_os_exit with counting mocks.
    let mut ir = Text::new();
    for line in full.print_to_string().to_str().unwrap().lines() {
        if line.starts_with("target ") || line.starts_with("attributes #") {
            ir.push_str(line);
            ir.push('\n');
        }
    }
    ir.push_str(
        "declare ptr @verum_os_alloc(i64)\ndeclare void @verum_os_free(ptr, i64)\ndeclare void @verum_os_exit(i32)\n",
    );
    let mut seen: Set<Text> = [
        Text::from("verum_os_alloc"),
        Text::from("verum_os_free"),
        Text::from("verum_os_exit"),
    ]
    .into_iter()
    .collect();
    let mut pending: List<Text> = [
        Text::from("verum_alloc"),
        Text::from("verum_dealloc"),
        Text::from("verum_checked_malloc"),
    ]
    .into_iter()
    .collect();
    while let Some(name) = pending.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let item = if let Some(f) = full.get_function(&name) {
            f.print_to_string()
        } else if let Some(g) = full.get_global(&name) {
            g.print_to_string()
        } else {
            continue;
        };
        let text = item.to_str().unwrap();
        ir.push_str(text);
        ir.push('\n');
        for tail in text.split('@').skip(1) {
            let sym = tail
                .split(|ch: char| !ch.is_ascii_alphanumeric() && !"_.$".contains(ch))
                .next()
                .unwrap();
            if full.get_function(sym).is_some() || full.get_global(sym).is_some() {
                pending.push(Text::from(sym));
            }
        }
    }

    Target::initialize_native(&InitializationConfig::default()).unwrap();
    let executable = context
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(),
            "t5587_o2_exec",
        ))
        .expect("parse allocator IR");
    executable.verify().expect("valid allocator IR");

    // Run real LLVM -O2 optimization passes on verum_alloc/verum_dealloc to prove
    // zero poison/UB miscompilation under release codegen!
    let engine = executable
        .create_jit_execution_engine(OptimizationLevel::Default)
        .expect("O2 JIT");
    let executable = engine.module();
    engine.add_global_mapping(
        &executable.get_function("verum_os_alloc").unwrap(),
        mock_os_alloc as *const () as usize,
    );
    engine.add_global_mapping(
        &executable.get_function("verum_os_free").unwrap(),
        mock_os_free as *const () as usize,
    );
    engine.add_global_mapping(
        &executable.get_function("verum_os_exit").unwrap(),
        mock_os_exit as *const () as usize,
    );

    OS_ALLOC_CALLS.store(0, Ordering::SeqCst);
    OS_FREE_CALLS.store(0, Ordering::SeqCst);
    BACKING.lock().unwrap().clear();

    // SAFETY: exact signatures of verum_alloc(i64)->ptr, verum_dealloc(ptr,i64), verum_checked_malloc(i64)->ptr.
    unsafe {
        let alloc = engine
            .get_function::<unsafe extern "C" fn(u64) -> *mut u8>("verum_alloc")
            .unwrap();
        let dealloc = engine
            .get_function::<unsafe extern "C" fn(*mut u8, u64)>("verum_dealloc")
            .unwrap();
        let checked = engine
            .get_function::<unsafe extern "C" fn(u64) -> *mut u8>("verum_checked_malloc")
            .unwrap();

        // 1. Edge case: size == 0 clamps to class 0 (16 bytes) without OOB freelist access.
        let p0 = alloc.call(0);
        assert!(!p0.is_null(), "verum_alloc(0) must return a valid block");
        assert_eq!(OS_ALLOC_CALLS.load(Ordering::SeqCst), 1);
        assert_eq!(LAST_OS_ALLOC_SIZE.load(Ordering::SeqCst), 2 * 1024 * 1024);
        dealloc.call(p0, 0);

        // 2. Freelist reuse + zeroing guarantee: 10,000 alloc/write/free cycles on 64-byte blocks
        // must reuse the exact same single arena block with ZERO additional verum_os_alloc calls.
        let first = checked.call(64);
        assert!(!first.is_null());
        for i in 0..10_000usize {
            let p = checked.call(64);
            assert!(!p.is_null());
            // Verify zero-initialized memory even when popped from freelist.
            assert_eq!(
                std::slice::from_raw_parts(p, 64),
                &[0u8; 64],
                "freelist block must be zeroed on iteration {i}"
            );
            std::ptr::write_bytes(p, 0xA5, 64);
            dealloc.call(p, 64);
        }
        dealloc.call(first, 64);
        assert_eq!(
            OS_ALLOC_CALLS.load(Ordering::SeqCst),
            1,
            "10,000 small alloc/free cycles must reuse freelist with only 1 OS arena allocation"
        );

        // 3. Arena refill (> 2 MiB live small allocations): 600 * 4096 = 2.4 MiB > 2 MiB
        // must trigger a second 2 MiB OS arena allocation cleanly (proving -O2 did not fold bounds).
        let mut live = Vec::with_capacity(600);
        for _ in 0..600 {
            let p = alloc.call(4096);
            assert!(!p.is_null());
            *p = 0x5A;
            *p.add(4095) = 0xA5;
            live.push(p);
        }
        assert_eq!(
            OS_ALLOC_CALLS.load(Ordering::SeqCst),
            2,
            "allocating 2.4 MiB of live 4 KiB blocks must refill the 2 MiB arena exactly once"
        );
        for p in live {
            dealloc.call(p, 4096);
        }

        // 4. Large path (> 4096 bytes) delegates directly to verum_os_alloc / verum_os_free.
        let big = alloc.call(8192);
        assert!(!big.is_null());
        assert_eq!(OS_ALLOC_CALLS.load(Ordering::SeqCst), 3);
        assert_eq!(LAST_OS_ALLOC_SIZE.load(Ordering::SeqCst), 8192);
        dealloc.call(big, 8192);
        assert_eq!(OS_FREE_CALLS.load(Ordering::SeqCst), 1);
        assert_eq!(LAST_OS_FREE_SIZE.load(Ordering::SeqCst), 8192);

        // 5. Overflow guard: u64::MAX must fail cleanly (NULL) without calling verum_os_alloc.
        let ovf = alloc.call(u64::MAX);
        assert!(ovf.is_null(), "verum_alloc(u64::MAX) must return NULL");
        assert_eq!(OS_ALLOC_CALLS.load(Ordering::SeqCst), 3);
    }

    BACKING.lock().unwrap().clear();
}
