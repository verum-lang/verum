//! Select the original borrowed field when the emitted callee uses the
//! argument exclusively as a storage address.
use super::{Analysis, ArgumentView, NativeCallReceipt, ReferenceSite, ReferenceSiteKind};
use crate::llvm::error::{BuildExt, LlvmLoweringError, Result};
use verum_common::{List, Map};
use verum_llvm::{
    IntPredicate,
    context::Context,
    values::{
        AsValueRef, BasicValue, BasicValueEnum, InstructionOpcode, InstructionValue, PointerValue,
    },
};
use verum_vbc::types::{Mutability, TypeRef};

pub(super) struct FieldArgument<'ctx> {
    call: InstructionValue<'ctx>,
    index: u32,
    original: BasicValueEnum<'ctx>,
    address_slot: PointerValue<'ctx>,
}

pub(super) fn plan<'ctx>(
    context: &'ctx Context,
    analysis: &Analysis<'_, 'ctx>,
    sites: &Map<u32, List<ReferenceSite<'ctx>>>,
    calls: &Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
) -> List<FieldArgument<'ctx>> {
    let mut plans = List::new();
    for (caller, edges) in calls {
        let slots: Map<_, _> = sites
            .get(caller)
            .into_iter()
            .flatten()
            .filter_map(|site| {
                let ReferenceSiteKind::FieldAddressSlot(reg) = site.kind else {
                    return None;
                };
                let slot = site.anchor?;
                if slot.get_opcode() != InstructionOpcode::Alloca
                    || slot.get_allocated_type().ok() != Some(context.i64_type().into())
                {
                    return None;
                }
                Some((reg, PointerValue::try_from(slot).ok()?))
            })
            .collect();
        if slots.is_empty() {
            continue;
        }
        for (target, receipt) in edges {
            let Some(body) = analysis.cache.get(target) else {
                continue;
            };
            let Some(decl) = analysis.declaration(*target) else {
                continue;
            };
            // SAFETY: the exact native call was recovered from its sealed body.
            let call = unsafe { InstructionValue::new(receipt.call.as_value_ref()) };
            for (index, arg) in receipt.arguments.iter().enumerate() {
                let ArgumentView::Register(reg) = arg.view else {
                    continue;
                };
                let Some(&address_slot) = slots.get(&reg) else {
                    continue;
                };
                let declared = decl
                    .semantic_parameter_types()
                    .and_then(|params| params.get(index)?.as_ref())
                    .or_else(|| decl.params.get(index).map(|param| &param.type_ref));
                if body.parameter_uses.get(index) != Some(&2)
                    || !matches!(
                        declared,
                        Some(TypeRef::Reference {
                            mutability: Mutability::Mutable,
                            ..
                        })
                    )
                {
                    continue;
                }
                let index = index as u32;
                let Some(original) = call.get_operand(index).and_then(|op| op.value()) else {
                    continue;
                };
                if original.as_value_ref() == arg.value.as_value_ref()
                    && (original.is_pointer_value()
                        || original.get_type() == context.i64_type().into())
                {
                    plans.push(FieldArgument {
                        call,
                        index,
                        original,
                        address_slot,
                    });
                }
            }
        }
    }
    plans
}

pub(super) fn apply<'ctx>(context: &'ctx Context, plans: List<FieldArgument<'ctx>>) -> Result<()> {
    let builder = context.create_builder();
    for FieldArgument {
        call,
        index,
        original,
        address_slot,
    } in plans
    {
        builder.position_before(&call);
        let int = context.i64_type();
        let address = builder
            .build_load(int, address_slot, "borrowed_field_address")
            .or_llvm_err()?
            .into_int_value();
        let present = builder
            .build_int_compare(
                IntPredicate::NE,
                address,
                int.const_zero(),
                "has_borrowed_field",
            )
            .or_llvm_err()?;
        let cell: BasicValueEnum = if let BasicValueEnum::PointerValue(ptr) = original {
            builder
                .build_int_to_ptr(address, ptr.get_type(), "borrowed_field_pointer")
                .or_llvm_err()?
                .into()
        } else {
            address.into()
        };
        let operand = builder
            .build_select(present, cell, original, "mutable_argument_place")
            .or_llvm_err()?;
        if !call.set_operand(index, operand) {
            return Err(LlvmLoweringError::internal(
                "validated field argument disappeared",
            ));
        }
    }
    Ok(())
}
