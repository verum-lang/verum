//! A private constructor result borrowed through a local place, then copied
//! by value. These are *obligations*. The selected callees and native views
//! are still required, including for a copy with no subsequent readers.
use super::{
    Edges,
    parameter_fields::{LIMIT, Producer, Requirement, field_requirement, path},
};
use crate::llvm::array_storage::operands::{Assignment, Operands};
use verum_common::{List, Maybe, Set};
use verum_vbc::{
    Instruction as I, Reg, VbcModule,
    array_storage::ArrayResultFact as Fact,
    instruction::{CbgrSubOpcode as Cbgr, MemSubOpcode as Mem},
    module::FunctionDescriptor,
    types::{Mutability, TypeId, TypeRef},
};

#[derive(Debug, Clone)]
pub(in crate::llvm) struct Transfer {
    pub origin: Producer,
    pub borrow: Producer,
    pub call: usize,
    pub copy: Producer,
    pub needs: List<Requirement>,
}

impl Transfer {
    // The abstract source is usable only at the actual outgoing operand.
    pub(in crate::llvm) fn supplies(
        &self,
        body: &[I],
        site: (usize, Reg),
        need: Requirement,
    ) -> bool {
        let (end, reg) = site;
        if end <= self.copy.pc
            || end >= body.len()
            || !self.needs.iter().any(|item| {
                item.owner == need.owner
                    && item.field == need.field
                    && item.expected == need.expected
            })
        {
            return false;
        }
        let mut value = self.copy.dst;
        for op in &body[self.copy.pc + 1..end] {
            let I::Mov { dst, src } = op else {
                return false;
            };
            if *src != value {
                return false;
            }
            value = *dst;
        }
        value == reg && path(body).contains(&end)
    }
}

fn scalar(ty: &TypeRef) -> bool {
    matches!(ty, TypeRef::Concrete(id) if id.is_numeric())
}

/// Recognize one isolated allocation. Only an original, unrelated parameter
/// may accompany its exclusive place. A recovery or backedge ends this path.
pub(in crate::llvm) fn transfer(module: &VbcModule, f: &FunctionDescriptor) -> Maybe<Transfer> {
    let body = f.instructions.as_deref()?;
    if body.len() > LIMIT
        || !matches!(body.first(),Some(I::Call { args, .. }) if args.count==0)
        || !body.iter().any(|op| matches!(op, I::RefLocal { .. }))
    {
        return None;
    }
    let local = |reg: Reg| usize::from(reg.0) >= f.params.len() && reg.0 < f.register_count;
    let mut order = path(body).into_iter().enumerate();
    let mut next = || {
        let (i, pc) = order.next()?;
        (i == pc).then_some((pc, &body[pc]))
    };
    let (pc, I::Call { dst, .. }) = next()? else {
        return None;
    };
    if !local(*dst) {
        return None;
    }
    let origin = Producer { pc, dst: *dst };
    let (_, I::Mov { src, dst: place }) = next()? else {
        return None;
    };
    if *src != origin.dst || !local(*place) {
        return None;
    }
    let mut entry = next()?;
    if matches!(entry.1, I::TryBegin { .. }) {
        entry = next()?;
    }
    let (pc, I::RefLocal { dst, src }) = entry else {
        return None;
    };
    if src != place || !local(*dst) || dst == place {
        return None;
    }
    let borrow = Producer { pc, dst: *dst };
    let (_, I::Mov { src, dst: first }) = next()? else {
        return None;
    };
    if *src != borrow.dst || !local(*first) || first == place {
        return None;
    }
    let mut entry = next()?;
    let mut count = 1;
    if let I::Mov { dst, src } = entry.1 {
        if first.0.checked_add(1)? != dst.0
            || dst == place
            || !local(*dst)
            || usize::from(src.0) >= f.params.len()
        {
            return None;
        }
        count = 2;
        entry = next()?;
    }
    let (call, I::Call { dst, args, .. }) = entry else {
        return None;
    };
    if !local(*dst) || dst == place || args.start != *first || args.count != count {
        return None;
    }
    let (
        pc,
        I::CloneTyped {
            dst,
            src,
            type_ref: TypeRef::Concrete(owner),
        },
    ) = next()?
    else {
        return None;
    };
    if src != place || !local(*dst) || dst == src {
        return None;
    }
    let record = module.get_type(*owner)?;
    if record.fields.len() > 64 {
        return None;
    }
    let mut needs = List::new();
    for (i, field) in record.fields.iter().enumerate() {
        if field.declaration_type.as_ref() != Some(&field.type_ref)
            || u64::from(field.offset) != i as u64 * verum_common::layout::VALUE_SLOT_SIZE
        {
            return None;
        }
        if !scalar(&field.type_ref) {
            needs.push(field_requirement(
                module,
                *owner,
                pc,
                *src,
                i as u32,
                &field.type_ref,
            )?);
        }
    }
    (!needs.is_empty()).then_some(Transfer {
        origin,
        borrow,
        call,
        copy: Producer { pc, dst: *dst },
        needs,
    })
}

fn borrowed(f: &FunctionDescriptor, inner: &TypeRef) -> bool {
    let Some(types) = f.semantic_parameter_types() else {
        return false;
    };
    if f.params.is_empty()
        || f.params.len() > 2
        || f.params.len() != types.len()
        || f.return_type != TypeRef::Concrete(TypeId::UNIT)
        || f.semantic_return.as_ref() != Some(&f.return_type)
        || !matches!(&types[0],Some(TypeRef::Reference{inner:ty,mutability:Mutability::Mutable,..}) if ty.as_ref()==inner)
        || (Some(&f.params[0].type_ref) != types[0].as_ref() && f.params[0].type_ref != *inner)
    {
        return false;
    }
    f.params.len() == 1
        || matches!(&types[1], Some(TypeRef::Reference { inner, mutability:Mutability::Immutable,.. })
        if inner.as_ref()==&f.params[1].type_ref && matches!(inner.as_ref(),TypeRef::Slice(elem) if **elem==TypeRef::Concrete(TypeId::U8)))
}

/// A leaf may touch elements, never a field slot or a header. The retained
/// reference and selected word parameter must both agree with the projection.
pub(in crate::llvm) fn elements_only(f: &FunctionDescriptor, ty: &TypeRef) -> bool {
    let Some(body) = f.instructions.as_deref() else {
        return false;
    };
    if !borrowed(f, ty) || body.is_empty() || body.len() > LIMIT {
        return false;
    }
    let inputs: Set<_> = (0..f.params.len()).map(|i| Reg(i as u16)).collect();
    body.iter().all(|op| match op {
        I::TryBegin { .. } | I::TryEnd | I::RethrowException => true,
        I::Ret { value } => !inputs.contains(value),
        I::SetE { arr, .. } if inputs.contains(arr) && *arr != Reg(0) => false,
        I::MemExtended { sub_op, .. }
            if !matches!(
                Mem::from_byte(*sub_op),
                Some(
                    Mem::NewTypedArray
                        | Mem::TypedArrayLoad
                        | Mem::TypedArrayStore
                        | Mem::ByteArrayLoad
                )
            ) =>
        {
            false
        }
        I::LoadI { .. }
        | I::LoadK { .. }
        | I::LoadSmallI { .. }
        | I::LoadUnit { .. }
        | I::Mov { .. }
        | I::BinaryI { .. }
        | I::Bitwise { .. }
        | I::CmpI { .. }
        | I::CloneTyped { .. }
        | I::DropTyped { .. }
        | I::GetE { .. }
        | I::SetE { .. }
        | I::Call { .. }
        | I::Jmp { .. }
        | I::JmpIf { .. }
        | I::JmpNot { .. }
        | I::RetV
        | I::MemExtended { .. } => {
            Operands::decode(op).is_some_and(|ops| ops.preserves_slice_parameters(&inputs))
        }
        _ => false,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
enum Alias {
    Owner,
    Packed,
    Field(u32),
    Slice,
}

#[derive(Default, Debug)]
pub(in crate::llvm) struct Effects {
    pub fields: Set<(usize, u32)>,
    pub projections: Set<(usize, Reg)>,
    pub calls: Set<(usize, u32)>,
}

/// Follow every live alias to its overwrite on all successors. Unknown
/// operations, conflicting uses and stored addresses fail the proof. A
/// projected field sent to another function creates a separate obligation.
pub(in crate::llvm) fn preserves(
    module: &VbcModule,
    f: &FunctionDescriptor,
    owner: TypeId,
    budget: &mut usize,
) -> Maybe<Effects> {
    let body = f.instructions.as_deref()?;
    if !borrowed(f, &TypeRef::Concrete(owner)) || body.is_empty() || body.len() > LIMIT {
        return None;
    }
    let record = module.get_type(owner)?;
    let mut result = Effects::default();
    let mut work = List::from_iter([(0usize, Reg(0), Alias::Owner)]);
    let mut seen = Set::new();
    let mut slices = Set::new();
    while let Some((pc, reg, kind)) = work.pop() {
        *budget = budget.checked_sub(1)?;
        if !seen.insert((pc, reg, kind)) {
            continue;
        }
        let op = body.get(pc)?;
        let operands = Operands::for_packed_result(op)?;
        let mut produced = None;
        let mut handled = false;
        match op {
            I::GetF {
                dst,
                obj,
                field_idx,
            } if *obj == reg && kind == Alias::Owner => {
                let ty = &record.fields.get(*field_idx as usize)?.type_ref;
                result.fields.insert((pc, *field_idx));
                if !scalar(ty) {
                    if !matches!(
                        field_requirement(module, owner, pc, reg, *field_idx, ty)?.expected,
                        Fact::Packed { .. }
                    ) {
                        return None;
                    }
                    produced = Some((*dst, Alias::Packed));
                }
                handled = true;
            }
            I::SetF {
                obj,
                value,
                field_idx,
            } if *obj == reg && kind == Alias::Owner && *value != reg => {
                if !scalar(&record.fields.get(*field_idx as usize)?.type_ref) {
                    return None;
                }
                result.fields.insert((pc, *field_idx));
                handled = true;
            }
            I::CbgrExtended {
                sub_op,
                operands: bytes,
            } if *sub_op == Cbgr::RefField.to_byte() => {
                let mut cursor = 0;
                let ([dst, base], field) =
                    verum_vbc::encoding::decode_record_field_projection(bytes, &mut cursor).ok()?;
                if cursor != bytes.len() {
                    return None;
                }
                if base == reg {
                    let ty = &record.fields.get(field as usize)?.type_ref;
                    if kind != Alias::Owner
                        || field_requirement(module, owner, pc, reg, field, ty)?.expected
                            != Fact::List
                    {
                        return None;
                    }
                    result.fields.insert((pc, field));
                    result.projections.insert((pc, dst));
                    produced = Some((dst, Alias::Field(field)));
                    handled = true;
                }
            }
            I::Call { args, .. } if args.iter().any(|arg| arg == reg) => {
                match kind {
                    Alias::Field(field) if args.start == reg => {
                        result.calls.insert((pc, field));
                    }
                    Alias::Slice if args.iter().nth(1) == Some(reg) => {
                        slices.insert(pc);
                    }
                    _ => return None,
                }
                handled = true;
            }
            I::GetE { arr, .. } | I::SetE { arr, .. } if *arr == reg => return None,
            I::Len { arr, .. } if *arr == reg && kind != Alias::Packed => return None,
            I::Ret { value } if *value == reg => return None,
            I::Mov { src, dst } if *src == reg => {
                if kind == Alias::Owner {
                    return None;
                }
                produced = Some((*dst, kind));
            }
            I::CbgrExtended { sub_op, .. } if *sub_op == Cbgr::RefSlice.to_byte() => {
                if operands.projection == Some(reg) {
                    if kind != Alias::Packed {
                        return None;
                    }
                    let Assignment::Overwrite(dst) = operands.assignment else {
                        return None;
                    };
                    produced = Some((dst, Alias::Slice));
                }
            }
            I::MemExtended { sub_op, .. }
                if matches!(
                    Mem::from_byte(*sub_op),
                    Some(Mem::ByteArrayStore | Mem::ByteArrayLoad)
                ) =>
            {
                if operands.packed_base == Some(reg) && kind != Alias::Packed {
                    return None;
                }
            }
            I::LoadI { .. }
            | I::LoadSmallI { .. }
            | I::LoadUnit { .. }
            | I::Mov { .. }
            | I::GetF { .. }
            | I::SetF { .. }
            | I::BinaryI { .. }
            | I::CmpI { .. }
            | I::CloneTyped { .. }
            | I::DropTyped { .. }
            | I::CvtToI { .. }
            | I::GetE { .. }
            | I::Len { .. }
            | I::Call { .. }
            | I::CallM { .. }
            | I::SetCallWitness { .. }
            | I::Jmp { .. }
            | I::JmpIf { .. }
            | I::JmpNot { .. }
            | I::Ret { .. }
            | I::RetV => {}
            _ => return None,
        }
        if !handled && operands.escapes.contains(&reg) {
            return None;
        }
        let killed = match operands.assignment {
            Assignment::None => false,
            Assignment::Move(dst, _) | Assignment::Overwrite(dst) => dst == reg,
            _ => return None,
        };
        if killed && kind == Alias::Owner {
            return None;
        }
        Edges::of(op)
            .successors(pc, body.len(), |next| {
                if !killed {
                    work.push((next, reg, kind));
                }
                if let Some((alias, role)) = produced {
                    work.push((next, alias, role));
                }
            })
            .ok()?;
    }
    if slices
        .iter()
        .any(|pc| !result.calls.iter().any(|entry| entry.0 == *pc))
    {
        return None;
    }
    Some(result)
}

/// Only direct children of a flat record can share this plan. Validate the
/// actual node identity, extent and primitive cleanup before selecting a raw
/// child. The normal copy emitter handles every List child.
pub(in crate::llvm) fn packed_children(
    module: &VbcModule,
    plan: &verum_vbc::copy_plan::CopyPlan,
    tr: &Transfer,
) -> Maybe<verum_common::Map<usize, u64>> {
    use verum_vbc::{
        copy_plan::CopyNode,
        drop_plan::{self, DropPlan},
    };
    let CopyNode::Record { owner, fields } = plan.nodes.first()? else {
        return None;
    };
    let record = module.get_type(*owner)?;
    if fields.len() != record.fields.len() || tr.needs.is_empty() {
        return None;
    }
    let mut raw = verum_common::Map::new();
    let mut arrays = 0;
    for (index, node) in fields.iter().enumerate() {
        let ty = &record.fields[index].type_ref;
        if scalar(ty) {
            if !matches!(plan.nodes.get(node.0)?, CopyNode::Identity) {
                return None;
            }
            continue;
        }
        arrays += 1;
        let need = tr
            .needs
            .iter()
            .find(|n| n.field == index as u32 && n.owner == *owner)?;
        let TypeRef::Array { element, length } = ty else {
            return None;
        };
        let CopyNode::Array {
            element: child,
            fixed_length: Some(count),
            packed,
        } = plan.nodes.get(node.0)?
        else {
            return None;
        };
        if length != count
            || *packed != verum_vbc::array_storage::PackedElement::for_element(element)
            || !matches!(plan.nodes.get(child.0)?, CopyNode::Identity)
            || !matches!(drop_plan::build(module, ty), Ok(DropPlan::Ignore))
            || field_requirement(module, *owner, need.read, need.parameter, index as u32, ty)?
                != *need
        {
            return None;
        }
        if let Fact::Packed {
            width: 1,
            float: false,
            count,
        } = need.expected
        {
            raw.insert(node.0, count);
        }
    }
    (arrays == tr.needs.len()).then_some(raw)
}
