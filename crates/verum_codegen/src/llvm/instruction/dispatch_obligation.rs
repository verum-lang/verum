//! A terminal CallM failure belongs to its emitted panic instruction. Keeping
//! the diagnostic there makes runtime replacement erase the obligation too.
use super::{FunctionContext, LlvmLoweringError, Module, Reg, Result};
use verum_common::{List, Set};
use verum_llvm::{
    attributes::AttributeLoc,
    module::Linkage,
    values::{AnyValueEnum, AsValueRef, BasicValue, BasicValueEnum, CallSiteValue, FunctionValue},
};

const MISSING_METHOD: &str = "verum.missing-method";

pub(super) fn emit(
    ctx: &FunctionContext<'_, '_>,
    method: &str,
    receiver: Reg,
    arguments: u8,
) -> Result<()> {
    let detail = format!(
        "in {} at VBC instruction {}: CallM method '{}' has no compiled candidate \
         (receiver r{}, {} explicit arguments)",
        ctx.function_name(),
        ctx.current_vbc_instr_idx(),
        method,
        receiver.0,
        arguments,
    );
    if std::env::var_os("VERUM_AOT_TRACE_CALLM").is_some() {
        eprintln!("[callm]   UNRESOLVED: {detail}");
    }
    // Preserve the existing audit and explicit strict-mode controls. The
    // executable gate below does not depend on their process-global state.
    super::super::error::record_unresolved_generic_call(ctx.function_name(), detail.clone());
    let message = format!("AOT dispatch fault: {detail}");
    let call = super::emit_abort_site(ctx, &message, "callm_unresolved_msg")?;
    call.add_attribute(
        AttributeLoc::Function,
        ctx.llvm_context()
            .create_string_attribute(MISSING_METHOD, &detail),
    );
    Ok(())
}

/// Walk actual use chains, including function pointers passed as arguments.
/// Recursive components with no incoming use are dead. A non-instruction
/// user may expose a callback through a table, so retain it conservatively.
fn live(function: FunctionValue<'_>) -> bool {
    let mut pending = List::new();
    let mut seen = Set::new();
    pending.push(function);
    while let Some(body) = pending.pop() {
        if !seen.insert(body.as_value_ref() as usize) {
            continue;
        }
        if !matches!(body.get_linkage(), Linkage::Internal | Linkage::Private) {
            return true;
        }
        let mut usage = body.as_global_value().as_pointer_value().get_first_use();
        while let Some(edge) = usage {
            usage = edge.get_next_use();
            let instruction = match edge.get_user() {
                AnyValueEnum::InstructionValue(inst) => Some(inst),
                value => BasicValueEnum::try_from(value)
                    .ok()
                    .and_then(|v| v.as_instruction_value()),
            };
            let Some(caller) = instruction
                .and_then(|inst| inst.get_parent())
                .and_then(|block| block.get_parent())
            else {
                return true;
            };
            pending.push(caller);
        }
    }
    false
}

/// Run after runtime replacements and internalization, before LLVM inlining.
/// Only direct void calls emitted by emit_abort_site carry our attribute.
pub(in crate::llvm) fn check_program(module: &Module<'_>) -> Result<()> {
    let Some(panic) = module.get_function("verum_panic") else {
        return Ok(());
    };
    let mut usage = panic.as_global_value().as_pointer_value().get_first_use();
    while let Some(edge) = usage {
        usage = edge.get_next_use();
        let AnyValueEnum::InstructionValue(inst) = edge.get_user() else {
            continue;
        };
        let Ok(call) = CallSiteValue::try_from(inst) else {
            continue;
        };
        let Some(detail) = call.get_string_attribute(AttributeLoc::Function, MISSING_METHOD) else {
            continue;
        };
        if inst
            .get_parent()
            .and_then(|block| block.get_parent())
            .is_none_or(live)
        {
            return Err(LlvmLoweringError::unsupported(
                detail.get_string_value().to_string_lossy().into_owned(),
            ));
        }
    }
    Ok(())
}
