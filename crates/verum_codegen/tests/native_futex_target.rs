//! Cross-target verification for native futex lowering (T2264).
//!
//! Ensures `emit_futex_ir` and futex instruction lowering dispatch strictly on
//! `module.get_triple()`:
//! - Linux x86_64/aarch64 emits direct `SYS_futex` syscalls (`202` / `98`) with
//!   ZERO Darwin `__ulock_wait`/`__ulock_wake` declarations.
//! - Darwin emits libSystem `__ulock_wait`/`__ulock_wake` with `ULF_NO_ERRNO`
//!   (`0x0100_0001`), positive sub-microsecond ceil rounding, and canonical
//!   `-11` / `-110` status mapping.
//! - Unsupported targets (Windows, WASI, unsupported Linux arch) emit ZERO
//!   `__ulock_*` declarations and reject futex lowering at compile time.

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::context::Context;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::module::VbcModule;

fn lower_empty_runtime_ir(triple: &str) -> String {
    let context = Context::create();
    let mut config = LoweringConfig::debug("futex_target_probe").with_debug_info(false);
    config.target_triple = Some(triple.into());
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    lowering
        .lower_module(&VbcModule::new("futex_target_probe".into()))
        .unwrap_or_else(|e| panic!("empty runtime lowering failed for {triple}: {e}"));
    lowering
        .module()
        .verify()
        .unwrap_or_else(|e| panic!("LLVM verify failed for {triple}: {e}"));
    lowering.module().print_to_string().to_string()
}

fn compile_futex_wait_module() -> VbcModule {
    let source = r#"
        module app;
        public fn probe(addr: &Int, expected: Int, timeout_ns: Int) -> Int {
            @intrinsic("futex_wait", addr as &unsafe Byte, expected, timeout_ns as UInt64)
        }
    "#;
    let ast = Parser::new(source).parse_module().expect("parse futex probe");
    VbcCodegen::with_config(CodegenConfig::new("app"))
        .compile_module(&ast)
        .expect("compile futex probe")
}

fn compile_futex_wake_module() -> VbcModule {
    let source = r#"
        module app;
        public fn probe(addr: &Int, count: Int) -> Int {
            @intrinsic("futex_wake", addr as &unsafe Byte, count)
        }
    "#;
    let ast = Parser::new(source).parse_module().expect("parse futex wake probe");
    VbcCodegen::with_config(CodegenConfig::new("app"))
        .compile_module(&ast)
        .expect("compile futex wake probe")
}

#[test]
fn linux_targets_emit_sys_futex_without_darwin_ulock_symbols() {
    for (triple, expected_asm, expected_nr) in [
        ("x86_64-unknown-linux-gnu", "syscall", "i64 202"),
        ("aarch64-unknown-linux-gnu", "svc #0", "i64 98"),
    ] {
        let ir = lower_empty_runtime_ir(triple);
        assert!(
            !ir.contains("__ulock_wait") && !ir.contains("__ulock_wake"),
            "{triple} runtime IR must not declare Darwin __ulock_* symbols"
        );
        let wait_body = ir
            .split("define i64 @verum_futex_wait(")
            .nth(1)
            .and_then(|s| s.split("\n}\n").next())
            .expect("verum_futex_wait definition");
        assert!(
            wait_body.contains(expected_asm) && wait_body.contains(expected_nr),
            "{triple} verum_futex_wait must invoke {expected_asm} with {expected_nr}:\n{wait_body}"
        );
        assert!(
            wait_body.contains("i64 128"),
            "{triple} verum_futex_wait must pass FUTEX_WAIT_PRIVATE (128):\n{wait_body}"
        );

        let wake_body = ir
            .split("define i64 @verum_futex_wake(")
            .nth(1)
            .and_then(|s| s.split("\n}\n").next())
            .expect("verum_futex_wake definition");
        assert!(
            wake_body.contains(expected_asm) && wake_body.contains(expected_nr),
            "{triple} verum_futex_wake must invoke {expected_asm} with {expected_nr}:\n{wake_body}"
        );
        assert!(
            wake_body.contains("i64 129"),
            "{triple} verum_futex_wake must pass FUTEX_WAKE_PRIVATE (129):\n{wake_body}"
        );
    }
}

#[test]
fn darwin_target_emits_ulock_with_no_errno_and_ceil_timeout() {
    let ir = lower_empty_runtime_ir("aarch64-apple-darwin");
    assert!(ir.contains("@__ulock_wait("));
    assert!(ir.contains("@__ulock_wake("));

    let wait_body = ir
        .split("define i64 @verum_futex_wait(")
        .nth(1)
        .and_then(|s| s.split("\n}\n").next())
        .expect("verum_futex_wait definition");
    // UL_COMPARE_AND_WAIT | ULF_NO_ERRNO = 0x0100_0001 = 16777217
    assert!(
        wait_body.contains("16777217"),
        "Darwin verum_futex_wait must pass UL_COMPARE_AND_WAIT | ULF_NO_ERRNO:\n{wait_body}"
    );
    // Ceil microsecond rounding (+999 / 1000) and -ETIMEDOUT (-60 -> -110) mapping
    assert!(
        wait_body.contains("999") && wait_body.contains("-60") && wait_body.contains("-110"),
        "Darwin verum_futex_wait must ceil-round positive timeouts and map -60 -> -110:\n{wait_body}"
    );
}

#[test]
fn unsupported_targets_omit_ulock_and_refuse_futex_lowering() {
    let wait_vbc = compile_futex_wait_module();
    let wake_vbc = compile_futex_wake_module();

    for triple in ["x86_64-pc-windows-msvc", "wasm32-unknown-wasi"] {
        let ir = lower_empty_runtime_ir(triple);
        assert!(
            !ir.contains("__ulock_wait") && !ir.contains("__ulock_wake"),
            "{triple} runtime IR must not declare Darwin __ulock_* symbols"
        );

        for (label, vbc) in [("wait", &wait_vbc), ("wake", &wake_vbc)] {
            let context = Context::create();
            let mut config = LoweringConfig::debug("app").with_debug_info(false);
            config.target_triple = Some(triple.into());
            let mut lowering = VbcToLlvmLowering::new(&context, config);
            let err = lowering
                .lower_module(vbc)
                .expect_err("unsupported target must reject native futex lowering");
            assert!(
                err.to_string().contains("unsupported"),
                "{triple} futex_{label}: unexpected error: {err}"
            );
        }
    }
}
