//! Regression tests verifying target-triple dispatch and libc-free IR emission
//! independent of the compiler host OS.

use verum_codegen::llvm::metal_ir::MetalIR;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::context::Context;
use verum_llvm::targets::TargetTriple;
use verum_llvm::values::AnyValue;
use verum_vbc::codegen::VbcCodegen;

#[test]
fn metal_ir_follows_target_triple_not_host_os() {
    let linux_ctx = Context::create();
    let linux_module = linux_ctx.create_module("metal_linux");
    linux_module.set_triple(&TargetTriple::create("x86_64-unknown-linux-gnu"));
    MetalIR::new(&linux_ctx)
        .emit_metal_functions(&linux_module)
        .expect("emit Metal stubs for Linux target");
    assert!(
        linux_module.get_function("objc_msgSend").is_none(),
        "Linux target must not declare Darwin objc_msgSend"
    );
    assert!(
        linux_module
            .get_function("MTLCreateSystemDefaultDevice")
            .is_none(),
        "Linux target must not declare Darwin MTLCreateSystemDefaultDevice"
    );

    let darwin_ctx = Context::create();
    let darwin_module = darwin_ctx.create_module("metal_darwin");
    darwin_module.set_triple(&TargetTriple::create("aarch64-apple-darwin"));
    MetalIR::new(&darwin_ctx)
        .emit_metal_functions(&darwin_module)
        .expect("emit Metal runtime for Darwin target");
    assert!(
        darwin_module.get_function("objc_msgSend").is_some(),
        "Darwin target must declare objc_msgSend"
    );
    assert!(
        darwin_module
            .get_function("MTLCreateSystemDefaultDevice")
            .is_some(),
        "Darwin target must declare MTLCreateSystemDefaultDevice"
    );
}

#[test]
fn linux_platform_ir_avoids_glibc_errno_location_and_bare_memcpy() {
    let ast = Parser::new("fn main() -> Int { 0 }").parse_module().unwrap();
    let vbc = VbcCodegen::new().compile_module(&ast).unwrap();

    let linux_ctx = Context::create();
    let linux_cfg = LoweringConfig::debug("platform_linux")
        .with_debug_info(false)
        .with_target("x86_64-unknown-linux-gnu");
    let mut linux_lowering = VbcToLlvmLowering::new(&linux_ctx, linux_cfg);
    linux_lowering
        .lower_module(&vbc)
        .expect("lower minimal module for Linux target");
    let linux_module = linux_lowering.into_module();

    assert!(
        linux_module.get_function("__errno_location").is_none(),
        "Linux direct-syscall lowering must not reference glibc __errno_location"
    );
    for forbidden in [
        "strlen",
        "getpid",
        "syscall",
        "remainder",
        "setenv",
        "unsetenv",
    ] {
        assert!(
            linux_module.get_function(forbidden).is_none(),
            "T5634: Linux AOT module must not declare libc/Darwin symbol `{forbidden}`"
        );
    }
    let linux_ir = linux_module.print_to_string().to_string();
    for unused_on_linux in ["fcntl", "getsockopt", "kqueue", "kevent"] {
        let call_needle = format!("@{unused_on_linux}(");
        let has_call = linux_ir
            .lines()
            .any(|line| !line.starts_with("declare ") && line.contains(&call_needle));
        assert!(
            !has_call,
            "T5634: Linux AOT module must never call `{unused_on_linux}`"
        );
    }
    for linux_direct in [
        "verum_raw_open3",
        "verum_socket_set_nonblocking",
        "verum_socket_set_blocking",
        "verum_socket_get_error",
        "verum_io_engine_new",
        "verum_io_submit",
        "verum_io_poll",
        "verum_io_remove",
        "verum_io_submit_both",
        "verum_setenv_linux",
        "verum_unsetenv_linux",
    ] {
        let func = linux_module
            .get_function(linux_direct)
            .unwrap_or_else(|| panic!("expected Linux helper `{linux_direct}`"));
        assert!(
            func.count_basic_blocks() > 0 && func.verify(true),
            "T5634: `{linux_direct}` must have a valid IR body"
        );
    }
    assert!(
        linux_module
            .get_function("memcpy")
            .is_none_or(|f| f.count_basic_blocks() > 0),
        "T5634: Linux AOT module must never leave an external libc `memcpy` declaration"
    );
    assert!(
        linux_module
            .get_function("verum_internal_strlen")
            .is_some_and(|f| f.count_basic_blocks() > 0),
        "verum_internal_strlen must carry its internal byte-scan body"
    );
    assert!(
        linux_module.get_function("objc_msgSend").is_none(),
        "Linux lowering must not declare Darwin objc_msgSend"
    );
    assert!(
        linux_module
            .get_function("verum_internal_memcpy")
            .is_some_and(|f| f.count_basic_blocks() > 0),
        "verum_internal_memcpy must carry its internal llvm.memcpy body"
    );
    if let Some(connect_nb) = linux_module.get_function("verum_socket_connect_nonblocking")
        && connect_nb.count_basic_blocks() > 0
    {
        let ir = connect_nb.print_to_string().to_string();
        assert!(
            !ir.contains("__errno_location"),
            "Linux verum_socket_connect_nonblocking must negate syscall return directly, got:\n{ir}"
        );
        assert!(
            ir.contains("sub i64 0, %cr"),
            "Linux verum_socket_connect_nonblocking must negate syscall error code -errno, got:\n{ir}"
        );
    }
    for name in [
        "verum_cbgr_allocate_aligned",
        "verum_cbgr_reallocate",
        "verum_internal_read_all",
        "verum_gen_create",
    ] {
        if let Some(func) = linux_module.get_function(name)
            && func.count_basic_blocks() > 0
        {
            let ir = func.print_to_string().to_string();
            assert!(
                !ir.contains("@memcpy(") && !ir.contains("@memset("),
                "{name} must use verum_internal_memcpy/memset rather than bare libc memcpy/memset:\n{ir}"
            );
        }
    }

    // Positive control: Darwin target uses documented libSystem __error().
    let darwin_ctx = Context::create();
    let darwin_cfg = LoweringConfig::debug("platform_darwin")
        .with_debug_info(false)
        .with_target("aarch64-apple-darwin");
    let mut darwin_lowering = VbcToLlvmLowering::new(&darwin_ctx, darwin_cfg);
    darwin_lowering
        .lower_module(&vbc)
        .expect("lower minimal module for Darwin target");
    let darwin_module = darwin_lowering.into_module();
    if let Some(darwin_connect_nb) = darwin_module.get_function("verum_socket_connect_nonblocking")
        && darwin_connect_nb.count_basic_blocks() > 0
    {
        let darwin_ir = darwin_connect_nb.print_to_string().to_string();
        assert!(
            darwin_ir.contains("__error"),
            "Darwin verum_socket_connect_nonblocking should read libSystem __error(), got:\n{darwin_ir}"
        );
    }
}
