//! A private constructor result borrowed through a local place, then copied
//! by value. These are *obligations*. The selected callees and native views
//! are still required, including for a copy with no subsequent readers.
use super::{
    Edges,
    parameter_fields::{LIMIT, Producer, Requirement, field_requirement},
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::llvm) struct Parent {
    pub owner: TypeId,
    pub field: u32,
}

#[derive(Clone, Copy, Debug)]
pub(in crate::llvm) enum Origin {
    Constructed(Producer),
    Projected {
        parent: Parent,
        input: Reg,
        read: usize,
    },
}

#[derive(Clone, Copy, Debug)]
pub(in crate::llvm) struct Loan {
    pub borrow: Producer,
    pub call: usize,
}

#[derive(Debug, Clone)]
pub(in crate::llvm) struct Transfer {
    pub origin: Origin,
    pub loans: List<Loan>,
    pub copy: Producer,
    // Some only when the copied root contains the array-bearing record.
    pub parent: Maybe<Parent>,
    pub needs: List<Requirement>,
}

// Closed intervals of fallthrough instructions. A jump into their middle
// would bypass a constructor, a definition of the receiver or a store.
fn arrivals(body: &[I]) -> Maybe<List<u8>> {
    if body.len() > LIMIT {
        return None;
    }
    let mut count = List::from_elem(0u8, body.len() + 1);
    count[0] = 1;
    for (pc, op) in body.iter().enumerate() {
        Edges::of(op)
            .successors(pc, body.len(), |to| count[to] = count[to].saturating_add(1))
            .ok()?;
    }
    Some(count)
}

impl Transfer {
    pub(in crate::llvm) fn reaches(&self, body: &[I], site: (usize, Reg)) -> bool {
        let (end, reg) = site;
        if end <= self.copy.pc
            || end >= body.len()
            || !matches!(body[end], I::Call { .. })
            || arrivals(body)
                .is_none_or(|n| n.as_slice()[self.copy.pc + 1..=end].iter().any(|&x| x != 1))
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
        value == reg
    }

    pub(in crate::llvm) fn supplies(
        &self,
        body: &[I],
        site: (usize, Reg),
        need: Requirement,
    ) -> bool {
        self.parent.is_none()
            && self.needs.iter().any(|item| {
                item.owner == need.owner
                    && item.field == need.field
                    && item.expected == need.expected
            })
            && self.reaches(body, site)
    }
}

fn scalar(ty: &TypeRef) -> bool {
    matches!(ty, TypeRef::Concrete(id) if id.is_numeric())
}

fn list(module: &VbcModule, ty: &TypeRef) -> bool {
    use verum_common::well_known_types::{RuntimeCopyStorage, WellKnownType};
    matches!(ty, TypeRef::Instantiated {base, args}
        if args.len()==1 && scalar(&args[0])
            && module.declared_runtime_carrier(*base).and_then(WellKnownType::runtime_copy_storage)==Some(RuntimeCopyStorage::List))
}

fn parent_field(module: &VbcModule, owner: TypeId) -> Maybe<(Parent, TypeId)> {
    let record = module.get_type(owner)?;
    if owner.is_builtin()
        || record.id != owner
        || record.kind != verum_vbc::types::TypeKind::Record
        || !record.type_params.is_empty()
        || record.is_transparent_wrapper
        || record.fields.len() > 64
        || record.declared_layout.as_ref().is_some_and(|layout| {
            let slot = verum_common::layout::VALUE_SLOT_SIZE;
            layout.alignment != slot || layout.size != record.fields.len() as u64 * slot
        })
    {
        return None;
    }
    let mut result = None;
    for (index, field) in record.fields.iter().enumerate() {
        if field.declaration_type.as_ref() != Some(&field.type_ref)
            || u64::from(field.offset) != index as u64 * verum_common::layout::VALUE_SLOT_SIZE
        {
            return None;
        }
        if scalar(&field.type_ref) || list(module, &field.type_ref) {
            continue;
        }
        let TypeRef::Concrete(child) = field.type_ref else {
            return None;
        };
        if result.is_some() || child.is_builtin() || child == owner {
            return None;
        }
        result = Some((
            Parent {
                owner,
                field: index as u32,
            },
            child,
        ));
    }
    result
}

fn needs(module: &VbcModule, owner: TypeId, copy: Producer, src: Reg) -> Maybe<List<Requirement>> {
    let record = module.get_type(owner)?;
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
                owner,
                copy.pc,
                src,
                i as u32,
                &field.type_ref,
            )?);
        }
    }
    (!needs.is_empty()).then_some(needs)
}

// A locally constructed object cannot alias the inputs used to prepare a
// slice. Keep that separation through the last loan, including dead copies of
// a cell address. An opaque use or overwrite of the selected place ends it.
fn constructed(
    module: &VbcModule,
    f: &FunctionDescriptor,
    count: &[u8],
    start: usize,
) -> Maybe<Transfer> {
    let body = f.instructions.as_deref()?;
    let local = |reg: Reg| usize::from(reg.0) >= f.params.len() && reg.0 < f.register_count;
    let I::Call { dst, args, .. } = &body[start] else {
        return None;
    };
    if !local(*dst) || args.count > 1 {
        return None;
    }
    let origin = Producer {
        pc: start,
        dst: *dst,
    };
    let I::Mov { src, dst: place } = *body.get(start + 1)? else {
        return None;
    };
    if count[start + 1] != 1 || src != origin.dst || !local(place) || place == src {
        return None;
    }
    let mut held = Set::from_iter([place, origin.dst]);
    let mut loans = List::new();
    let mut pending = None;
    let mut slice = None;
    let mut pc = start + 2;
    while pc < body.len() && pc - start <= 128 && count[pc] == 1 {
        match &body[pc] {
            I::TryBegin { .. } if pc == start + 2 => {}
            I::RefLocal { dst, src }
                if pending.is_none() && *src == place && local(*dst) && *dst != place =>
            {
                pending = Some(Producer { pc, dst: *dst });
                slice = None;
                held.insert(*dst);
            }
            I::Mov { dst: first, src } if pending.is_some_and(|borrow| borrow.dst == *src) => {
                if !local(*first) || *first == place {
                    return None;
                }
                held.insert(*first);
                pc += 1;
                let mut len = 1;
                if let I::Mov { dst, src } = *body.get(pc)? {
                    if count[pc] != 1
                        || dst.0 != first.0.checked_add(1)?
                        || !local(dst)
                        || dst == place
                        || held.contains(&src)
                        || src.0 >= f.register_count
                    {
                        return None;
                    }
                    // A sibling temporary is admissible only as the live
                    // result of this loan's independent slice preparation.
                    if !matches!(slice,Some(reg) if reg==src)
                        && usize::from(src.0) >= f.params.len()
                    {
                        return None;
                    }
                    held.remove(&dst);
                    pc += 1;
                    len = 2;
                }
                let I::Call { dst, args, .. } = body.get(pc)? else {
                    return None;
                };
                if count[pc] != 1
                    || !local(*dst)
                    || *dst == place
                    || args.start != *first
                    || args.count != len
                    || loans.len() >= 16
                {
                    return None;
                }
                held.remove(dst);
                loans.push(Loan {
                    borrow: pending.take()?,
                    call: pc,
                });
            }
            I::New { dst, .. }
                if !loans.is_empty() && pending.is_none() && local(*dst) && *dst != place =>
            {
                held.remove(dst);
            }
            I::CloneTyped {
                dst,
                src,
                type_ref: TypeRef::Concrete(root),
            } if !loans.is_empty()
                && pending.is_none()
                && *src == place
                && local(*dst)
                && *dst != place =>
            {
                let copy = Producer { pc, dst: *dst };
                let (parent, owner) = if let Some((parent, child)) = parent_field(module, *root) {
                    (Some(parent), child)
                } else {
                    (None, *root)
                };
                if parent.is_none() && args.count != 0 {
                    return None;
                }
                // Reusing a register that was address-taken before construction
                // can make a seemingly unrelated receiver alias the same cell.
                for (at, op) in body.iter().enumerate() {
                    match op {
                        I::RefLocal { src, .. }
                            if *src == place && loans.iter().any(|loan| loan.borrow.pc == at) => {}
                        I::RefLocal { src, .. }
                        | I::Ref { src, .. }
                        | I::RefMut { src, .. }
                        | I::RefObj { src, .. }
                        | I::RefChecked { src, .. }
                        | I::RefUnsafe { src, .. }
                        | I::LocalStorage { local: src, .. }
                            if *src == place =>
                        {
                            return None;
                        }
                        _ => {}
                    }
                }
                return Some(Transfer {
                    origin: Origin::Constructed(origin),
                    loans,
                    copy,
                    parent,
                    needs: needs(module, owner, copy, place)?,
                });
            }
            // Only instructions preparing the independent second argument
            // may intervene. No receiver argument is passed to those calls.
            op @ (I::LoadI { .. }
            | I::LoadSmallI { .. }
            | I::BinaryI { .. }
            | I::GetF { .. }
            | I::CallM { .. }
            | I::SetCallWitness { .. }
            | I::CbgrExtended { .. })
                if pending.is_some() =>
            {
                if let I::CbgrExtended { sub_op, .. } = op
                    && !matches!(
                        Cbgr::from_byte(*sub_op),
                        Some(Cbgr::RefField | Cbgr::RefSlice | Cbgr::CapAttenuate)
                    )
                {
                    return None;
                }
                let ops = Operands::for_packed_result(op)?;
                if ops.escapes.iter().any(|r| held.contains(r))
                    || ops.projection.is_some_and(|r| held.contains(&r))
                {
                    return None;
                }
                match ops.assignment {
                    Assignment::None => {}
                    Assignment::Overwrite(dst)
                        if local(dst) && dst != place && Some(dst) != pending.map(|b| b.dst) =>
                    {
                        held.remove(&dst);
                        if matches!(op, I::CallM { .. }) || ops.projection.is_some() {
                            slice = Some(dst);
                        } else if slice == Some(dst) {
                            slice = None;
                        }
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
        pc += 1;
    }
    None
}

fn projected(module: &VbcModule, f: &FunctionDescriptor, count: &[u8]) -> Maybe<Transfer> {
    let body = f.instructions.as_deref()?;
    let read = body
        .iter()
        .take_while(|op| matches!(op, I::TryBegin { .. }))
        .count();
    let I::GetF {
        dst: raw,
        obj: input,
        field_idx,
    } = *body.get(read)?
    else {
        return None;
    };
    let I::CloneTyped {
        dst,
        src,
        type_ref: TypeRef::Concrete(child),
    } = *body.get(read + 1)?
    else {
        return None;
    };
    let owner = super::parameter_fields::parameter(f, input)?;
    let (parent, expected) = parent_field(module, owner)?;
    let local = |r: Reg| usize::from(r.0) >= f.params.len() && r.0 < f.register_count;
    if child != expected
        || field_idx != parent.field
        || src != raw
        || !local(dst)
        || !local(raw)
        || count[..=read + 1].iter().any(|&n| n != 1)
    {
        return None;
    }
    let copy = Producer { pc: read + 1, dst };
    Some(Transfer {
        origin: Origin::Projected {
            parent,
            input,
            read,
        },
        loans: List::new(),
        copy,
        parent: None,
        needs: needs(module, child, copy, src)?,
    })
}

pub(in crate::llvm) fn transfers(module: &VbcModule, f: &FunctionDescriptor) -> List<Transfer> {
    let mut found = List::new();
    let Some(body) = f.instructions.as_deref() else {
        return found;
    };
    if body.len() > LIMIT
        || !body.iter().any(|op| {
            matches!(
                op,
                I::CloneTyped {
                    type_ref: TypeRef::Concrete(_),
                    ..
                }
            )
        })
    {
        return found;
    }
    let Some(count) = arrivals(body) else {
        return found;
    };
    if let Some(tr) = projected(module, f, &count) {
        found.push(tr);
    }
    for (pc, op) in body.iter().enumerate() {
        if matches!(op, I::Call { .. })
            && let Some(tr) = constructed(module, f, &count, pc)
        {
            found.push(tr);
        }
    }
    found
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

/// The only normal return must publish an entirely initialized, fresh parent.
/// Its nested field is exactly the independently checked structural copy.
pub(in crate::llvm) struct Installation {
    pub allocation: usize,
    pub object: Reg,
    pub stores: List<(usize, u32)>,
}

pub(in crate::llvm) fn installation(
    module: &VbcModule,
    f: &FunctionDescriptor,
    parent: Parent,
    child: TypeId,
    tr: &Transfer,
) -> Maybe<Installation> {
    let body = f.instructions.as_deref()?;
    if !matches!(tr.origin, Origin::Constructed(_))
        || tr.parent.is_some()
        || tr.needs.first()?.owner != child
        || parent_field(module, parent.owner)? != (parent, child)
        || f.return_type != TypeRef::Concrete(parent.owner)
        || f.semantic_return.as_ref() != Some(&f.return_type)
        || body
            .iter()
            .filter(|op| matches!(op, I::Ret { .. } | I::RetV | I::TailCall { .. }))
            .count()
            != 1
    {
        return None;
    }
    let count = arrivals(body)?;
    if count[body.len()] != 0 {
        return None;
    }
    let allocation = tr.copy.pc.checked_sub(1)?;
    let I::New {
        dst: object,
        type_id,
        field_count,
    } = body[allocation]
    else {
        return None;
    };
    let record = module.get_type(parent.owner)?;
    if type_id != parent.owner.0
        || field_count as usize != record.fields.len()
        || object == tr.copy.dst
    {
        return None;
    }
    let mut stores = List::new();
    let mut seen = Set::new();
    let mut pc = tr.copy.pc + 1;
    let mut value = tr.copy.dst;
    while stores.len() < record.fields.len() {
        if count[pc] != 1 {
            return None;
        }
        let I::SetF {
            obj,
            field_idx,
            value: stored,
        } = *body.get(pc)?
        else {
            return None;
        };
        if obj != object
            || stored != value
            || !seen.insert(field_idx)
            || stores.is_empty() && field_idx != parent.field
        {
            return None;
        }
        record.fields.get(field_idx as usize)?;
        stores.push((pc, field_idx));
        pc += 1;
        if stores.len() == record.fields.len() {
            break;
        }
        // Sibling copies cannot touch or share the parent or its freshly
        // installed child. The source shape excludes custom copying code.
        let I::CloneTyped { dst, src, type_ref } = body.get(pc)? else {
            return None;
        };
        let I::SetF {
            field_idx: next, ..
        } = body.get(pc + 1)?
        else {
            return None;
        };
        if count[pc] != 1
            || *src == object
            || *dst == object
            || *src == tr.copy.dst
            || *src == tr.needs.first()?.parameter
            || (!scalar(type_ref) && !list(module, type_ref))
            || record.fields.get(*next as usize)?.type_ref != *type_ref
        {
            return None;
        }
        value = *dst;
        pc += 1;
    }
    let mut result = object;
    let mut aliases = Set::from_iter([object, tr.copy.dst]);
    for _ in 0..body.len() {
        if count[pc] != 1 {
            return None;
        }
        match body.get(pc)? {
            I::Mov { dst, src } if *src == result => {
                result = *dst;
                aliases.insert(*dst);
            }
            I::DropTyped { src, type_ref }
                if !aliases.contains(src)
                    && (scalar(type_ref)
                        || list(module, type_ref)
                        || *src == tr.needs.first()?.parameter
                            && *type_ref == TypeRef::Concrete(child)) => {}
            I::TryEnd => {}
            I::Jmp { offset } => {
                pc = pc.checked_add_signed(*offset as isize)?;
                continue;
            }
            I::Ret { value } if *value == result => {
                return Some(Installation {
                    allocation,
                    object,
                    stores,
                });
            }
            _ => return None,
        }
        pc += 1;
    }
    None
}

/// A field reference already supplies the loaded child word. Only a direct,
/// unmodified handoff of that word and the independent slice can use it.
pub(in crate::llvm) fn forwarded(f: &FunctionDescriptor, parent: Parent) -> Maybe<Loan> {
    if !borrowed(f, &TypeRef::Concrete(parent.owner)) || f.params.len() != 2 {
        return None;
    }
    let body = f.instructions.as_deref()?;
    if body.len() > LIMIT {
        return None;
    }
    let I::CbgrExtended { sub_op, operands } = body.first()? else {
        return None;
    };
    let mut cursor = 0;
    let ([dst, base], field) =
        verum_vbc::encoding::decode_record_field_projection(operands, &mut cursor).ok()?;
    let local = |r: Reg| r.0 >= 2 && r.0 < f.register_count;
    if *sub_op != Cbgr::RefField.to_byte()
        || cursor != operands.len()
        || base != Reg(0)
        || field != parent.field
        || !local(dst)
    {
        return None;
    }
    let mut pc = 1;
    let mut receiver = dst;
    while let Some(I::Mov { dst, src }) = body.get(pc) {
        if *src != receiver {
            break;
        }
        if !local(*dst) {
            return None;
        }
        receiver = *dst;
        pc += 1;
    }
    let I::Mov {
        dst: slice,
        src: Reg(1),
    } = *body.get(pc)?
    else {
        return None;
    };
    if !local(slice) || slice.0 != receiver.0.checked_add(1)? {
        return None;
    }
    let call = pc + 1;
    let I::Call {
        dst: result, args, ..
    } = body.get(call)?
    else {
        return None;
    };
    if !local(*result) || args.start != receiver || args.count != 2 {
        return None;
    }
    match &body[call + 1..] {
        [I::RetV] => {}
        [I::Mov { src, dst }, I::RetV] if src == result && local(*dst) => {}
        _ => return None,
    }
    Some(Loan {
        borrow: Producer { pc: 0, dst },
        call,
    })
}

pub(in crate::llvm) fn packed_children(
    module: &VbcModule,
    plan: &verum_vbc::copy_plan::CopyPlan,
    tr: &Transfer,
) -> Maybe<verum_common::Map<usize, u64>> {
    use verum_vbc::{
        copy_plan::CopyNode,
        drop_plan::{self, DropPlan},
    };
    // Follow one checked parent slot. Every other child must be a scalar or
    // a list of scalars; no sibling can share a packed node or invoke glue.
    let index = if let Some(parent) = tr.parent {
        let CopyNode::Record { owner, fields } = plan.nodes.first()? else {
            return None;
        };
        let (declared, child) = parent_field(module, *owner)?;
        if parent != declared || child != tr.needs.first()?.owner {
            return None;
        }
        let record = module.get_type(*owner)?;
        if fields.len() != record.fields.len() {
            return None;
        }
        for (i, node) in fields.iter().enumerate() {
            if i == parent.field as usize {
                continue;
            }
            let ty = &record.fields[i].type_ref;
            match plan.nodes.get(node.0)? {
                CopyNode::Identity if scalar(ty) => {}
                CopyNode::List { owner, element }
                    if list(module, ty)
                        && matches!(ty,TypeRef::Instantiated{base,..} if base==owner)
                        && matches!(plan.nodes.get(element.0)?, CopyNode::Identity) => {}
                _ => return None,
            }
        }
        fields.get(parent.field as usize)?.0
    } else {
        0
    };
    let CopyNode::Record { owner, fields } = plan.nodes.get(index)? else {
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
