//! Synchrony for construction of an ordinary value record from parameters.
//! The proof covers only the initial straight-line stores into a fresh
//! allocation. A later mutation or indirect call has its own obligations.
use verum_common::{List, ResourceDiscipline};
use verum_vbc::{
    FunctionDescriptor, Instruction, TypeId, TypeRef, VbcModule,
    bytecode::decode_instruction,
    drop_plan::DropPlan,
    types::{TypeDescriptor, TypeKind},
};

fn declaration(module: &VbcModule, id: TypeId) -> Option<&TypeDescriptor> {
    let record = module.get_type(id)?;
    if id.is_builtin()
        || record.id != id
        || record.kind != TypeKind::Record
        || record.drop_fn.is_some()
        || !record.type_params.is_empty()
        || record.resource_discipline != ResourceDiscipline::Unrestricted
        || record.fields.is_empty()
    {
        return None;
    }
    record
        .fields
        .iter()
        .all(|field| {
            let TypeRef::Concrete(t) = field.type_ref else {
                return false;
            };
            (t.is_numeric() || matches!(t, TypeId::TEXT | TypeId::CHAR | TypeId::BOOL))
                && field.declaration_type.as_ref() == Some(&field.type_ref)
        })
        .then_some(record)
}

pub(super) fn local_cleanup(module: &VbcModule, ty: &TypeRef, plan: &DropPlan) -> bool {
    let (
        TypeRef::Concrete(id),
        DropPlan::Record {
            owner,
            owner_args,
            fields,
        },
    ) = (ty, plan)
    else {
        return false;
    };
    id == owner
        && owner_args.is_empty()
        && declaration(module, *id).is_some_and(|record| {
            fields.len() == record.fields.len()
                && fields.iter().zip(&record.fields).all(|(drop, field)| {
                    if field.type_ref == TypeRef::Concrete(TypeId::TEXT) {
                        matches!(drop, DropPlan::Text)
                    } else {
                        matches!(drop, DropPlan::Ignore)
                    }
                })
        })
}

/// Return the number of proved instructions. Without an entry constructor,
/// all instructions still go through the normal per-operation checks.
pub(super) fn checked_prefix(
    module: &VbcModule,
    function: &FunctionDescriptor,
    body: &[Instruction],
) -> Option<usize> {
    use Instruction::*;
    let first = body
        .iter()
        .take_while(|op| matches!(op, TryBegin { .. }))
        .count();
    let Some(New {
        dst,
        type_id,
        field_count,
    }) = body.get(first)
    else {
        return Some(0);
    };
    let record = declaration(module, TypeId(*type_id))?;
    let parameters = function.semantic_parameter_types()?;
    let fresh = |reg: u16| usize::from(reg) >= parameters.len() && reg < function.register_count;
    if !fresh(dst.0) || *field_count as usize != record.fields.len() {
        return None;
    }
    let mut next = first + 1;
    for (index, field) in record.fields.iter().enumerate() {
        let copy = match body.get(next)? {
            op @ CloneTyped {
                dst: temp,
                src,
                type_ref,
            } if temp != dst
                && fresh(temp.0)
                && *type_ref == field.type_ref
                && super::local_instruction(module, op) =>
            {
                next += 1;
                Some((temp, src))
            }
            _ => None,
        };
        let SetF {
            obj,
            field_idx,
            value,
        } = body.get(next)?
        else {
            return None;
        };
        if obj != dst || *field_idx as usize != index {
            return None;
        }
        let source = match copy {
            Some((temp, src)) if temp == value => src,
            None if field.type_ref != TypeRef::Concrete(TypeId::TEXT) => value,
            _ => return None,
        };
        let slot = usize::from(source.0);
        if parameters.get(slot)?.as_ref()? != &field.type_ref
            || function.params.get(slot)?.type_ref != field.type_ref
        {
            return None;
        }
        next += 1;
    }

    // No alternate entry into a partially initialized object. Wire jumps
    // and handler offsets are relative to the end of the encoded operation.
    // Re-read exact boundaries only for constructors with control transfers.
    let displacement = |op: &Instruction| match op {
        Jmp { offset }
        | JmpNot { offset, .. }
        | TryBegin {
            handler_offset: offset,
        } => Some(*offset),
        _ => None,
    };
    if body.iter().any(|op| displacement(op).is_some()) {
        let start = function.bytecode_offset as usize;
        let bytes = module
            .bytecode
            .get(start..start.checked_add(function.bytecode_length as usize)?)?;
        let mut cursor = 0;
        let mut starts = List::with_capacity(body.len() - next);
        let mut targets = List::new();
        for (index, op) in body.iter().enumerate() {
            if index >= next {
                starts.push(cursor);
            }
            decode_instruction(bytes, &mut cursor).ok()?;
            if let Some(offset) = displacement(op) {
                targets.push(cursor.checked_add_signed(offset as isize)?);
            }
        }
        if targets
            .iter()
            .any(|target| starts.binary_search(target).is_err())
        {
            return None;
        }
    }
    Some(next)
}
