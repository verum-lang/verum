//! Reject incompatible native calls before the first bitcode writer.
//!
//! With opaque pointers the callee declaration and the call's function
//! type are independent. LLVM can accept a call through a mismatched
//! prototype. Conversely a builder can give a correctly typed call an
//! operand of the wrong width. Check both boundaries on the actual IR,
//! then run LLVM's structural verifier even for overloaded source names.

use super::error::{LlvmLoweringError, Result};
use verum_common::{List, Text};
use verum_llvm::{
    module::Module,
    values::{AsValueRef, FunctionValue, InstructionOpcode, InstructionValue},
};
use verum_llvm_sys::{
    core::{
        LLVMCountParamTypes, LLVMDisposeMessage, LLVMGetCalledFunctionType, LLVMGetCalledValue,
        LLVMGetFunctionCallConv, LLVMGetInstructionCallConv, LLVMGetNumArgOperands, LLVMGetOperand,
        LLVMGetParamTypes, LLVMGetReturnType, LLVMGlobalGetValueType, LLVMIsAFunction,
        LLVMIsFunctionVarArg, LLVMPrintTypeToString, LLVMTypeOf,
    },
    prelude::LLVMTypeRef,
};

pub(crate) fn verify(module: &Module<'_>) -> Result<()> {
    let mut fixed = List::new();
    for caller in module.get_functions() {
        for block in caller.get_basic_block_iter() {
            for instruction in block.get_instructions() {
                // The C API exposes the argument count and target for Call
                // and Invoke. CallBr is inline assembly, not a named ABI.
                if matches!(
                    instruction.get_opcode(),
                    InstructionOpcode::Call | InstructionOpcode::Invoke
                ) {
                    check_call(caller, instruction, &mut fixed)?;
                }
            }
        }
    }
    module
        .verify()
        .map_err(|error| LlvmLoweringError::VerificationFailed(error.to_string().into()))
}

fn check_call(
    caller: FunctionValue<'_>,
    instruction: InstructionValue<'_>,
    fixed: &mut List<LLVMTypeRef>,
) -> Result<()> {
    // SAFETY: the caller iterates live Call/Invoke instructions without
    // mutating the module. Only direct functions have a declaration. The
    // fixed prefix is sized from this site's function type, and argument
    // indices are bounded by LLVMGetNumArgOperands (not the total operands,
    // which also include bundles, invoke destinations and the callee).
    unsafe {
        let call = instruction.as_value_ref();
        let target = LLVMGetCalledValue(call);
        let site = LLVMGetCalledFunctionType(call);
        let direct = if target.is_null() || LLVMIsAFunction(target).is_null() {
            None
        } else {
            FunctionValue::new(target)
        };
        let fail = |detail: Text| {
            let name = direct
                .as_ref()
                .map(|f| f.get_name().to_string_lossy())
                .unwrap_or_else(|| "<indirect>".into());
            let location = instruction
                .get_debug_location()
                .map(|loc| format!(" at {}:{}", loc.get_line(), loc.get_column()))
                .unwrap_or_default();
            LlvmLoweringError::VerificationFailed(
                format!(
                    "native call ABI mismatch in {}{location} calling {name}: {detail}",
                    caller.get_name().to_string_lossy()
                )
                .into(),
            )
        };
        if target.is_null() || site.is_null() {
            return Err(fail("missing callee or function type".into()));
        }
        let signature = if direct.is_some() {
            let declared = LLVMGlobalGetValueType(target);
            if declared.is_null() {
                return Err(fail("missing declaration type".into()));
            }
            let expected = LLVMGetFunctionCallConv(target);
            let actual = LLVMGetInstructionCallConv(call);
            if expected != actual {
                return Err(fail(
                    format!("calling convention expected {expected}, got {actual}").into(),
                ));
            }
            declared
        } else {
            site
        };
        let expected = LLVMGetReturnType(signature);
        let actual = LLVMTypeOf(call);
        if expected != actual {
            return Err(fail(
                format!(
                    "result expected {}, got {}",
                    describe(expected),
                    describe(actual)
                )
                .into(),
            ));
        }
        let arity = LLVMCountParamTypes(signature);
        let supplied = LLVMGetNumArgOperands(call);
        let variadic = LLVMIsFunctionVarArg(signature) != 0;
        if supplied < arity || (!variadic && supplied > arity) {
            let bound = if variadic { "at least " } else { "" };
            return Err(fail(
                format!("expected {bound}{arity} arguments, got {supplied}").into(),
            ));
        }
        if arity != 0 {
            fixed.resize(arity as usize, std::ptr::null_mut());
            LLVMGetParamTypes(signature, fixed.as_mut_ptr());
            for (index, &expected) in fixed.iter().enumerate() {
                let value = LLVMGetOperand(call, index as u32);
                if value.is_null() {
                    return Err(fail(format!("missing argument {}", index + 1).into()));
                }
                let actual = LLVMTypeOf(value);
                if actual != expected {
                    return Err(fail(
                        format!(
                            "argument {} expected {}, got {}",
                            index + 1,
                            describe(expected),
                            describe(actual)
                        )
                        .into(),
                    ));
                }
            }
        }
        // Even when the current values fit, changing a variadic boundary
        // can change how an ABI passes the same arguments.
        if site != signature {
            return Err(fail(
                format!(
                    "declared {}, called as {}",
                    describe(signature),
                    describe(site)
                )
                .into(),
            ));
        }
    }
    Ok(())
}

// SAFETY: ty is either null or a live LLVM type from the inspected module.
unsafe fn describe(ty: LLVMTypeRef) -> Text {
    if ty.is_null() {
        return "<missing>".into();
    }
    // SAFETY: LLVM owns the type. Copy its newly allocated diagnostic
    // before releasing the message using the corresponding LLVM API.
    unsafe {
        let raw = LLVMPrintTypeToString(ty);
        if raw.is_null() {
            return "<unprintable>".into();
        }
        let text = std::ffi::CStr::from_ptr(raw).to_string_lossy().into_owned();
        LLVMDisposeMessage(raw);
        text.into()
    }
}
