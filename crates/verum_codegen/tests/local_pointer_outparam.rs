//! Cross-platform Tier-1 LLVM verification for local raw-pointer out-parameters (T5168).
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, verum_llvm};
use verum_llvm::context::Context;

const OUTPARAM_SOURCE: &str = r#"
    type Handle is *mut Byte;

    fn write_out(out: *mut Handle, value: Handle) -> Bool {
        unsafe {
            if out.is_null() { return false; }
            *out = value;
            true
        }
    }

    fn via_param(mut h: Handle, target: Handle) -> Int {
        if !h.is_null() { return 20; }
        let out: *mut Handle = unsafe { &mut h as *mut Handle };
        if out.is_null() { return 21; }
        if !write_out(out, target) { return 22; }
        if h.is_null() { return 23; }
        unsafe { (*h) as Int }
    }

    fn observe(p: &*const Byte) -> Bool {
        (*p).is_null()
    }

    fn main() -> Int {
        let mut cell: Byte = 73;
        let target: Handle = unsafe { &mut cell as *mut Byte };

        // 1. Named pointer alias local out-parameter
        let mut h: Handle = 0 as *mut Byte;
        if !h.is_null() { return 1; }
        let out: *mut Handle = unsafe { &mut h as *mut Handle };
        if out.is_null() { return 2; }
        if !write_out(out, target) { return 3; }
        if h.is_null() { return 4; }
        if unsafe { (*h) as Int } != 73 { return 5; }

        // 2. USize storage control
        let mut word: USize = 0;
        let word_out: *mut Handle = unsafe { &mut word as *mut USize as *mut Handle };
        if word_out.is_null() { return 10; }
        if !write_out(word_out, target) { return 11; }
        if word == 0 { return 12; }
        let loaded: Handle = word as Handle;
        if unsafe { (*loaded) as Int } != 73 { return 13; }

        // 3. Pointer parameter out-parameter
        if via_param(0 as *mut Byte, target) != 73 { return 24; }

        // 4. Immutable borrow of null and non-null raw pointers
        let null_p: *const Byte = 0 as *const Byte;
        let live_p: *const Byte = target as *const Byte;
        if !observe(&null_p) { return 30; }
        if observe(&live_p) { return 31; }

        73
    }
"#;

#[test]
fn local_pointer_alias_outparam_executes_natively_and_preserves_controls() {
    source_image::run(OUTPARAM_SOURCE);
}

#[test]
fn readonly_borrow_of_local_pointer_still_aborts_on_write_natively() {
    let source = r#"
        type Handle is *mut Byte;
        fn main() -> Int {
            let mut cell: Byte = 73;
            let target: Handle = unsafe { &mut cell as *mut Byte };
            let ro_handle: Handle = 0 as *mut Byte;
            let ro = unsafe { &ro_handle as *const Handle as *mut Handle };
            unsafe { *ro = target; }
            0
        }
    "#;
    let output = source_image::execute_module(source_image::module(source), |_| {});
    assert!(
        !output.status.success(),
        "writing through immutable borrow of local pointer must fail"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("CBGR: write through a read-only reference"),
        "expected read-only CBGR abort, got: {stderr}"
    );
}

#[test]
fn local_pointer_outparam_lowers_cleanly_across_all_target_triples() {
    let wire = source_image::specialize(source_image::module(OUTPARAM_SOURCE));
    for triple in [
        "aarch64-apple-darwin",
        "x86_64-unknown-linux-gnu",
        "x86_64-pc-windows-msvc",
    ] {
        let context = Context::create();
        let config = LoweringConfig::new("local_pointer_outparam")
            .with_target(triple);
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&wire)
            .unwrap_or_else(|err| panic!("{triple}: lowering failed: {err}"));
        let ir = lowering.module().print_to_string().to_string();
        lowering
            .verify()
            .unwrap_or_else(|err| panic!("{triple}: LLVM IR verification failed: {err}"));
        assert!(
            ir.contains("ptrtoint ptr"),
            "{triple}: expected stack-slot ptrtoint in lowered IR"
        );
    }
}
