//! ABI boundary between a freestanding VBC module and board startup.
use super::{FunctionValue, LlvmLoweringError, Module, Result, VbcModule};
use verum_common::Maybe;
use verum_llvm::values::BasicValue;

pub(super) fn check_startup(
    target: &str,
    vbc: &VbcModule,
    entry: Maybe<usize>,
    thread_statics: bool,
    hosted_runtime: bool,
) -> Result<()> {
    let reason = if hosted_runtime {
        "cannot import hosted runtime declarations"
    } else if entry.is_some_and(|i| vbc.functions[i].arity() != 0) {
        "board startup requires main() without process arguments"
    } else if thread_statics {
        "thread-local storage requires a target TLS implementation"
    } else if !vbc.global_ctors.is_empty() || !vbc.global_dtors.is_empty() {
        "global constructors and destructors require a target startup implementation"
    } else {
        return Ok(());
    };
    Err(LlvmLoweringError::unsupported(format!(
        "freestanding target {target}: {reason}"
    )))
}

/// Reject runtime imports introduced by lowering. Explicit board FFI imports
/// remain relocations for the linker. Intrinsics belong to LLVM and do not
/// name external functions in the IR.
pub(super) fn verify<'ctx>(
    target: &str,
    module: &Module<'ctx>,
    board_ffi: Maybe<&VbcModule>,
    entry: Maybe<FunctionValue<'ctx>>,
) -> Result<()> {
    if let Some(f) = entry
        && (module.get_function("verum_main") != Some(f)
            || f.count_basic_blocks() == 0
            || f.count_params() != 0
            || f.get_type().is_var_arg()
            || f.get_call_conventions() != super::llvm_calling_conventions::C)
    {
        return Err(LlvmLoweringError::unsupported(format!(
            "freestanding target {target}: expected an ABI-compatible definition of verum_main()"
        )));
    }
    for f in module.get_functions() {
        if f.count_basic_blocks() != 0
            || f.get_intrinsic_id() != 0
            || f.as_global_value()
                .as_pointer_value()
                .get_first_use()
                .is_none()
        {
            continue;
        }
        let name = f.get_name().to_string_lossy();
        if board_ffi.and_then(|vbc| vbc.find_ffi_symbol(&name)).is_none() {
            return Err(LlvmLoweringError::unsupported(format!(
                "freestanding target {target}: no target implementation for {name}"
            )));
        }
    }
    for g in module.get_globals() {
        if (g.is_thread_local() || g.is_declaration())
            && g.as_pointer_value().get_first_use().is_some()
        {
            return Err(LlvmLoweringError::unsupported(format!(
                "freestanding target {target}: unsupported global {}",
                g.get_name().to_string_lossy()
            )));
        }
    }
    Ok(())
}
