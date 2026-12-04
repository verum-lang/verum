//! Identify the storage behind a borrowed foreign record argument. The same
//! decoded control-flow graph drives this analysis and the native emitter.
use super::InstructionFlow;
use crate::llvm::Result;
use verum_common::{List, Map, Maybe, Set};
use verum_vbc::{
    FunctionId, Instruction as I, Reg, VbcModule,
    encoding::decode_reg,
    instruction::{CbgrSubOpcode, SystemSubOpcode},
    module::{CType, FfiOwnership, FfiSymbolId, FunctionDescriptor},
    types::{TypeId, TypeRef},
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::llvm) enum Storage {
    Null,
    Record {
        owner: TypeId,
        fields: u32,
        allocation: usize,
    },
}

pub(in crate::llvm) type RecordInputs = Map<(usize, Reg), Storage>;
type Slots = Map<Reg, Storage>;

fn discard(slots: &mut Slots, r: Reg) {
    if let Some(record @ Storage::Record { .. }) = slots.remove(&r) {
        slots.retain(|_, other| *other != record);
    }
}

fn copy(slots: &mut Slots, to: Reg, from: Reg) {
    let source = slots.get(&from).copied();
    slots.remove(&to);
    if let Some(source) = source {
        slots.insert(to, source);
    }
}

/// The return register must still hold the very object allocated by the
/// selected body. An opaque call or a conditional return supplies no proof.
fn fresh_result(module: &VbcModule, target: FunctionId) -> Maybe<(TypeId, u32)> {
    let func = module.get_function(target)?;
    let Some(TypeRef::Concrete(declared)) = &func.semantic_return else {
        return None;
    };
    let body = func.instructions.as_deref()?;
    if body.len() > 256 {
        return None;
    }
    let mut allocation = None;
    let mut aliases = Set::new();
    for (pc, op) in body.iter().enumerate() {
        match op {
            I::New {
                dst,
                type_id,
                field_count,
            } if allocation.is_none() && *type_id == declared.0 => {
                allocation = Some((*declared, *field_count));
                aliases.insert(*dst);
            }
            I::SetF {
                obj,
                field_idx,
                value,
            } if aliases.contains(obj)
                && !aliases.contains(value)
                && allocation.is_some_and(|(_, fields)| *field_idx < fields) => {}
            I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } | I::LoadNil { dst } => {
                aliases.remove(dst);
            }
            I::Mov { dst, src } => {
                let same = aliases.contains(src);
                aliases.remove(dst);
                if same {
                    aliases.insert(*dst);
                }
            }
            I::Ret { value } if pc + 1 == body.len() && aliases.contains(value) => {
                return allocation;
            }
            _ => return None,
        }
    }
    None
}

fn foreign_operands(op: &I) -> Maybe<(u32, Reg, List<Reg>)> {
    let I::FfiExtended { sub_op, operands } = op else {
        return None;
    };
    if *sub_op != SystemSubOpcode::CallFfiC.to_byte() {
        return None;
    }
    let symbol = u32::from_le_bytes(operands.get(..4)?.try_into().ok()?);
    let count = usize::from(*operands.get(4)?);
    let mut cursor = 5;
    let result = decode_reg(operands, &mut cursor).ok()?;
    let arguments = (0..count)
        .map(|_| decode_reg(operands, &mut cursor).ok())
        .collect::<Maybe<_>>()?;
    Some((symbol, result, arguments))
}

impl InstructionFlow {
    pub(in crate::llvm) fn foreign_record_inputs(
        &self,
        module: &VbcModule,
        body: &[I],
        caller: &FunctionDescriptor,
    ) -> Result<RecordInputs> {
        let mut inputs = RecordInputs::new();
        if body.len() > 8192 {
            return Ok(inputs);
        }
        let mut calls = Map::new();
        for (pc, op) in body.iter().enumerate() {
            let Some((id, result, args)) = foreign_operands(op) else {
                continue;
            };
            let Some(symbol) = module.get_ffi_symbol(FfiSymbolId(id)) else {
                continue;
            };
            if symbol
                .signature
                .param_layout_indices
                .iter()
                .flatten()
                .any(|id| {
                    module
                        .ffi_layouts
                        .get(usize::from(*id))
                        .is_some_and(|layout| {
                            layout
                                .fields
                                .iter()
                                .enumerate()
                                .any(|(i, f)| f.offset as usize != i * 8 || f.size != 8)
                        })
                })
            {
                let borrowed_records = (symbol.ownership == FfiOwnership::Borrow
                    && !symbol.signature.is_variadic)
                    .then(|| {
                        symbol
                            .signature
                            .param_types
                            .iter()
                            .zip(&symbol.signature.param_layout_indices)
                            .map(|(ty, index)| *ty == CType::StructPtr && index.is_some())
                            .collect::<List<_>>()
                    });
                calls.insert(pc, (result, args, borrowed_records));
            }
        }
        if calls.is_empty() {
            return Ok(inputs);
        }
        // A subsequent call can overwrite a previously borrowed register even
        // when that call does not receive the register itself. Its contents
        // cannot act as storage evidence for later foreign calls.
        let exposed: Set<_> = body
            .iter()
            .filter_map(|op| match op {
                I::Ref { src, .. }
                | I::RefMut { src, .. }
                | I::RefLocal { src, .. }
                | I::RefObj { src, .. }
                | I::RefChecked { src, .. }
                | I::RefUnsafe { src, .. } => Some(*src),
                _ => None,
            })
            .collect();
        let mut factories = Map::new();
        self.propagate(
            body,
            Slots::new(),
            &Slots::new(),
            |block, slots| {
                for pc in block {
                    if let Some((result, args, borrowed_records)) = calls.get(&pc) {
                        for &arg in args {
                            inputs.remove(&(pc, arg));
                            if let Some(&known) = slots.get(&arg) {
                                inputs.insert((pc, arg), known);
                            }
                        }
                        // The C borrow can update a record's fields. Its packed
                        // buffer cannot replace the unexposed owning register.
                        // Any other use of that object at the boundary can let
                        // it escape. Forget every alias of such an argument.
                        if let Some(borrowed) = borrowed_records {
                            for (i, &arg) in args.iter().enumerate() {
                                if borrowed.get(i) != Some(&true) {
                                    discard(slots, arg);
                                }
                            }
                        } else {
                            slots.clear();
                        }
                        slots.remove(result);
                        continue;
                    }
                    match &body[pc] {
                        I::New {
                            dst,
                            type_id,
                            field_count,
                        } if !exposed.contains(dst) => {
                            slots.insert(
                                *dst,
                                Storage::Record {
                                    owner: TypeId(*type_id),
                                    fields: *field_count,
                                    allocation: pc,
                                },
                            );
                        }
                        I::Mov { dst, src } if !exposed.contains(dst) => copy(slots, *dst, *src),
                        I::LoadI { dst, value: 0 }
                        | I::LoadSmallI { dst, value: 0 }
                        | I::LoadNil { dst }
                            if !exposed.contains(dst) =>
                        {
                            slots.insert(*dst, Storage::Null);
                        }
                        I::CbgrExtended { sub_op, operands }
                            if *sub_op == CbgrSubOpcode::ToRawPtr.to_byte() =>
                        {
                            let mut cursor = 0;
                            if let (Ok(dst), Ok(src)) = (
                                decode_reg(operands, &mut cursor),
                                decode_reg(operands, &mut cursor),
                            ) && cursor == operands.len()
                            {
                                let null = slots.get(&src) == Some(&Storage::Null);
                                slots.remove(&dst);
                                if null && !exposed.contains(&dst) {
                                    slots.insert(dst, Storage::Null);
                                }
                            } else {
                                slots.clear();
                            }
                        }
                        I::Call { dst, func_id, args } => {
                            // Passing an existing object can enable the callee to retire it.
                            for arg in args.iter() {
                                discard(slots, arg);
                            }
                            slots.remove(dst);
                            if !exposed.contains(dst)
                                && let Some(id) = caller.func_id_base.checked_add(*func_id)
                                && let Some((owner, fields)) = *factories
                                    .entry(id)
                                    .or_insert_with(|| fresh_result(module, FunctionId(id)))
                            {
                                slots.insert(
                                    *dst,
                                    Storage::Record {
                                        owner,
                                        fields,
                                        allocation: pc,
                                    },
                                );
                            }
                        }
                        I::SetF { value, .. } | I::SetVariantData { value, .. } => {
                            if matches!(slots.get(value), Some(Storage::Record { .. })) {
                                discard(slots, *value);
                            }
                        }
                        I::DropTyped { src, .. } | I::DropRef { src } => discard(slots, *src),
                        I::CloneTyped {
                            dst,
                            src,
                            type_ref: TypeRef::Concrete(ty),
                        } if ty.is_integer()
                            && ty.builtin_value_storage()
                                == Some(verum_vbc::types::BuiltinValueStorage::Immediate) =>
                        {
                            // Copying a built-in integer cannot expose a separate
                            // allocation. An object used as that integer, however,
                            // can no longer identify storage at a later C call.
                            discard(slots, *src);
                            slots.remove(dst);
                        }
                        I::LoadI { dst, .. }
                        | I::LoadSmallI { dst, .. }
                        | I::LoadK { dst, .. }
                        | I::LoadUnit { dst }
                        | I::LoadTrue { dst }
                        | I::LoadFalse { dst }
                        | I::LoadF { dst, .. }
                        | I::GetF { dst, .. }
                        | I::Bitwise { dst, .. }
                        | I::BinaryI { dst, .. }
                        | I::UnaryI { dst, .. }
                        | I::CmpI { dst, .. }
                        | I::CmpU { dst, .. }
                        | I::MakeVariantTyped { dst, .. } => {
                            slots.remove(dst);
                        }
                        I::Jmp { .. }
                        | I::JmpIf { .. }
                        | I::JmpNot { .. }
                        | I::JmpCmp { .. }
                        | I::TryBegin { .. }
                        | I::TryEnd
                        | I::Nop => {}
                        _ => slots.clear(),
                    }
                    if slots.len() > 256 {
                        slots.clear();
                    }
                }
            },
            |existing, incoming| {
                let before = existing.len();
                existing.retain(|reg, val| incoming.get(reg) == Some(val));
                before != existing.len()
            },
        )?;
        Ok(inputs)
    }
}
