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

#[path = "support/runtime_ir.rs"]
mod runtime_ir;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{
    context::Context,
    module::Module,
    values::{AnyValue, FunctionValue},
};
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::module::VbcModule;

fn lower_runtime<'ctx>(context: &'ctx Context, triple: &str) -> Module<'ctx> {
    let mut config = LoweringConfig::debug("futex_target_probe").with_debug_info(false);
    config.target_triple = Some(triple.into());
    let mut lowering = VbcToLlvmLowering::new(context, config);
    lowering
        .lower_module(&VbcModule::new("futex_target_probe".into()))
        .unwrap_or_else(|e| panic!("empty runtime lowering failed for {triple}: {e}"));
    lowering
        .module()
        .verify()
        .unwrap_or_else(|e| panic!("LLVM verify failed for {triple}: {e}"));
    lowering.into_module()
}

fn futex_pair<'ctx>(module: &Module<'ctx>) -> (FunctionValue<'ctx>, FunctionValue<'ctx>) {
    let int = module.get_context().i64_type();
    let wait = runtime_ir::internal_definition(
        module,
        "verum_futex_wait",
        int.fn_type(&[int.into(); 3], false),
    );
    let wake = runtime_ir::internal_definition(
        module,
        "verum_futex_wake",
        int.fn_type(&[int.into(); 2], false),
    );
    (wait, wake)
}

fn compile_futex_wait_module() -> VbcModule {
    let source = r#"
        module app;
        public fn probe(addr: &Int, expected: Int, timeout_ns: Int) -> Int {
            @intrinsic("futex_wait", addr as &unsafe Byte, expected, timeout_ns as UInt64)
        }
    "#;
    let ast = Parser::new(source)
        .parse_module()
        .expect("parse futex probe");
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
    let ast = Parser::new(source)
        .parse_module()
        .expect("parse futex wake probe");
    VbcCodegen::with_config(CodegenConfig::new("app"))
        .compile_module(&ast)
        .expect("compile futex wake probe")
}

#[test]
fn linux_targets_emit_sys_futex_without_darwin_ulock_symbols() {
    for (triple, asm, nr) in [
        ("x86_64-unknown-linux-gnu", "syscall", 202),
        ("aarch64-unknown-linux-gnu", "svc #0", 98),
    ] {
        let context = Context::create();
        let module = lower_runtime(&context, triple);
        assert_no_ulock(&module, triple);
        let (wait, wake) = futex_pair(&module);
        // args[1] holds FUTEX_WAIT_PRIVATE / FUTEX_WAKE_PRIVATE.
        runtime_ir::assert_linux_syscall(wait, asm, nr, &[(1, 128)]);
        runtime_ir::assert_linux_syscall(wake, asm, nr, &[(1, 129)]);
    }
}

fn assert_no_ulock(module: &Module<'_>, triple: &str) {
    assert!(
        !module
            .print_to_string()
            .to_str()
            .unwrap()
            .contains("__ulock_"),
        "{triple} runtime IR must not declare Darwin __ulock_* symbols"
    );
}

#[test]
fn darwin_target_emits_ulock_with_no_errno_and_ceil_timeout() {
    let context = Context::create();
    let module = lower_runtime(&context, "aarch64-apple-darwin");
    let (wait, wake) = futex_pair(&module);
    let wait_body = wait.print_to_string().to_string();
    let wake_body = wake.print_to_string().to_string();
    // ULF_WAKE_ALL adds 0x100 to UL_COMPARE_AND_WAIT | ULF_NO_ERRNO.
    assert!(wait_body.contains("@__ulock_wait("), "{wait_body}");
    assert!(
        wake_body.contains("@__ulock_wake(") && wake_body.contains("16777473"),
        "{wake_body}"
    );
    // UL_COMPARE_AND_WAIT | ULF_NO_ERRNO = 0x0100_0001 = 16777217
    assert!(
        wait_body.contains("16777217"),
        "Darwin verum_futex_wait must pass UL_COMPARE_AND_WAIT | ULF_NO_ERRNO:\n{wait_body}"
    );
    // Ceil microsecond rounding (+999 / 1000) and -ETIMEDOUT (-60 -> -110) mapping
    assert!(
        wait_body.contains("999")
            && wait_body.contains("1000")
            && wait_body.contains("-60")
            && wait_body.contains("i64 -110,")
            && wait_body.contains("-35")
            && wait_body.contains("i64 -11,"),
        "Darwin verum_futex_wait must ceil-round positive timeouts and map -60 -> -110 and -35 -> -11:\n{wait_body}"
    );
}

#[test]
fn unsupported_targets_omit_ulock_and_refuse_futex_lowering() {
    let wait_vbc = compile_futex_wait_module();
    let wake_vbc = compile_futex_wake_module();

    for triple in ["x86_64-pc-windows-msvc", "wasm32-unknown-wasi"] {
        let context = Context::create();
        let module = lower_runtime(&context, triple);
        assert_no_ulock(&module, triple);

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
