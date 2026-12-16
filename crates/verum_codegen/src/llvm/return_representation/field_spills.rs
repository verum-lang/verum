//! A field borrow passed to a scalar method can already hold its cell address.
//! Reuse that word at the exact call. Never load through a presumed address.
use super::{ArgumentView, NativeCallReceipt};
use crate::llvm::error::{LlvmLoweringError, Result};
use verum_common::{List, Map};
use verum_llvm::values::{
    AsValueRef, BasicValue, BasicValueEnum, InstructionOpcode as Op, InstructionValue,
};

pub(super) struct Edit<'ctx> {
    call: InstructionValue<'ctx>,
    index: u32,
    original: BasicValueEnum<'ctx>,
    field: BasicValueEnum<'ctx>,
}

/// Only the native scalar spill sequence can establish this equivalence.
/// The saved word is its single input and the call is its only consumer.
fn stored_word<'ctx>(
    original: BasicValueEnum<'ctx>,
    call: InstructionValue<'ctx>,
) -> Option<BasicValueEnum<'ctx>> {
    let BasicValueEnum::IntValue(address) = original else {
        return None;
    };
    if address.get_type().get_bit_width() != 64 {
        return None;
    }
    let cast = address.as_instruction_value()?;
    if cast.get_opcode() != Op::PtrToInt
        || cast.get_parent() != call.get_parent()
        || cast.get_first_use()?.get_next_use().is_some()
    {
        return None;
    }
    let slot = cast.get_operand(0)?.value()?.as_instruction_value()?;
    let store = cast.get_previous_instruction()?;
    if slot.get_opcode() != Op::Alloca
        || slot.get_allocated_type().ok()? != address.get_type().into()
        || slot.get_next_instruction()? != store
        || store.get_opcode() != Op::Store
        || store.get_volatile().ok()?
        || store.get_operand(1)?.value()?.as_value_ref() != slot.as_value_ref()
        || slot
            .get_first_use()?
            .get_next_use()?
            .get_next_use()
            .is_some()
    {
        return None;
    }
    let field = store.get_operand(0)?.value()?;
    (field.get_type() == original.get_type()).then_some(field)
}

pub(super) fn plan<'ctx>(
    receipt: &NativeCallReceipt<'ctx>,
    sources: &Map<usize, u16>,
    edits: &mut List<Edit<'ctx>>,
) {
    // SAFETY: the call was resolved from the selected live, sealed caller.
    let call = unsafe { InstructionValue::new(receipt.call.as_value_ref()) };
    for (&index, &source) in sources {
        let Some(argument) = receipt.arguments.get(index) else {
            continue;
        };
        if argument.view != ArgumentView::TemporaryCell(source) {
            continue;
        }
        let index = index as u32;
        if let Some(original) = call.get_operand(index).and_then(|op| op.value())
            && original.as_value_ref() == argument.value.as_value_ref()
            && let Some(field) = stored_word(original, call)
        {
            edits.push(Edit {
                call,
                index,
                original,
                field,
            });
        }
    }
}

pub(super) fn apply(edits: List<Edit<'_>>) -> Result<()> {
    for Edit {
        call,
        index,
        original,
        field,
    } in edits
    {
        if call.get_operand(index).and_then(|op| op.value()) != Some(original)
            || !call.set_operand(index, field)
        {
            return Err(LlvmLoweringError::internal(
                "validated field spill operand changed",
            ));
        }
    }
    Ok(())
}
