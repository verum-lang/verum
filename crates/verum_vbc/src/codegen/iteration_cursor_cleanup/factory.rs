//! A factory call supplies an owner only when the selected linked body
//! constructs one record and returns that allocation on its only exit.
use super::{FunctionId, Instruction, TypeId, TypeRef, TypeSubstitution, VbcModule, scalar};
use crate::types::TypeDescriptor;
use verum_common::{List, Maybe};

pub(super) fn verify(
    module: &VbcModule,
    id: FunctionId,
    count: u8,
    cursor: &TypeRef,
    record: &TypeDescriptor,
    substitution: &TypeSubstitution,
) -> Maybe<()> {
    use Instruction::*;
    let function = module.get_function(id)?;
    let params = function.semantic_params.as_deref()?;
    if function.id != id
        || crate::record_call::source_cursor(module, function)? != record.id
        || function.source_receiver.is_some()
        || function.params.len() != usize::from(count)
        || params.len() != function.params.len()
        || function.semantic_return.as_ref()? != cursor
    {
        return None;
    }
    let [before_return @ .., Ret { value }] = function.instructions.as_deref()? else {
        return None;
    };
    let (init, returned) = match before_return {
        [init @ .., Mov { dst, src }] if dst == value => (init, *src),
        _ => (before_return, *value),
    };
    // The shared recognizer rejects even unreachable publications, handlers,
    // intervening calls, copies of the shell and non-sequential field writes.
    let (root, ty, fields) = super::super::direct_registers::fresh_record_operand(init)?;
    if ty != record.id
        || fields != record.fields.len()
        || root != returned
        || root.0 < u16::from(count)
        || root.0 >= function.register_count
        || value.0 >= function.register_count
    {
        return None;
    }

    // Also prove that each field really receives an initialized scalar
    // of its substituted type. No arbitrary register is an input.
    let mut slots = List::new();
    for (parameter, declared) in function.params.iter().zip(params) {
        let ty = declared.as_ref()?;
        if !scalar(ty) || ty != &parameter.type_ref {
            return None;
        }
        slots.push(ty.base_type_id());
    }
    slots.resize(usize::from(function.register_count), None);
    for op in &init[1..] {
        let (dst, ty) = match *op {
            LoadI { dst, .. } | LoadSmallI { dst, .. } => (dst, TypeId::INT),
            LoadTrue { dst } | LoadFalse { dst } => (dst, TypeId::BOOL),
            SetF {
                field_idx, value, ..
            } => {
                let field = record.fields.get(field_idx as usize)?;
                let declared = substitution.apply(field.declaration_type.as_ref()?).ok()?;
                let stored = slots.get(usize::from(value.0)).copied().flatten()?;
                if declared != TypeRef::Concrete(stored) {
                    return None;
                }
                continue;
            }
            _ => return None,
        };
        *slots.get_mut(usize::from(dst.0))? = Some(ty);
    }
    Some(())
}
