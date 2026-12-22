//! A field declaration states the representation required at a copy. A
//! requirement is discharged only by the actual stores on every native edge.
use super::{Edges, InstructionFlow, unwind_cleanup_ranges};
use crate::llvm::array_storage::ContainerInputs;
use verum_common::{List, Map, Maybe, Set};
use verum_vbc::{
    Instruction as I, Reg, VbcModule,
    array_storage::{ArrayResultFact as Fact, ArrayResultFacts, PackedElement},
    encoding::PackedArrayLayout,
    instruction::MemSubOpcode as Mem,
    module::FunctionDescriptor,
    types::{TypeId, TypeKind, TypeRef},
};

pub(in crate::llvm) const LIMIT: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::llvm) struct Requirement {
    pub read: usize,
    pub parameter: Reg,
    pub owner: TypeId,
    pub field: u32,
    pub expected: Fact,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::llvm) struct Producer {
    pub pc: usize,
    pub dst: Reg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::llvm) enum Source {
    Parameter(Reg),
    Constructor(Producer),
    Stored {
        allocation: usize,
        pc: usize,
        object: Reg,
        array: Maybe<Producer>,
    },
}

/// Follow only a deterministic normal prefix. The only permitted exceptional
/// successor runs its cleanup and rethrows. No loop grants an initial value.
pub(super) fn path(body: &[I]) -> List<usize> {
    let mut order = List::new();
    if body.len() > LIMIT {
        return order;
    }
    let mut arrivals = List::from_elem(0_u8, body.len() + 1);
    arrivals[0] = 1;
    for (pc, op) in body.iter().enumerate() {
        if Edges::of(op)
            .successors(pc, body.len(), |to| {
                arrivals[to] = arrivals[to].saturating_add(1);
            })
            .is_err()
        {
            return order;
        }
    }
    let cleanup = unwind_cleanup_ranges(body);
    let mut seen = Set::new();
    let mut pc = 0;
    while let Some(op) = body.get(pc) {
        if arrivals[pc] != 1 || !seen.insert(pc) {
            break;
        }
        order.push(pc);
        match op {
            I::Jmp { offset } => {
                let Some(target) = pc.checked_add_signed(*offset as isize) else {
                    break;
                };
                pc = target;
            }
            I::TryBegin { handler_offset }
                if !pc
                    .checked_add_signed(*handler_offset as isize)
                    .is_some_and(|entry| cleanup.contains_key(&entry)) =>
            {
                break;
            }
            // The two consumers explicitly stop at every unsupported op.
            _ => pc += 1,
        }
    }
    order
}

pub(in crate::llvm) fn parameter(f: &FunctionDescriptor, reg: Reg) -> Maybe<TypeId> {
    let index = usize::from(reg.0);
    let physical = &f.params.get(index)?.type_ref;
    let TypeRef::Concrete(id) = physical else {
        return None;
    };
    let retained = f.semantic_parameter_types()?.get(index)?.as_ref()?;
    (retained == physical && !id.is_builtin()).then_some(*id)
}

fn requirement(
    module: &VbcModule,
    f: &FunctionDescriptor,
    read: usize,
    parameter_reg: Reg,
    field: u32,
    ty: &TypeRef,
) -> Maybe<Requirement> {
    let owner = parameter(f, parameter_reg)?;
    field_requirement(module, owner, read, parameter_reg, field, ty)
}
pub(super) fn field_requirement(
    module: &VbcModule,
    owner: TypeId,
    read: usize,
    parameter_reg: Reg,
    field: u32,
    ty: &TypeRef,
) -> Maybe<Requirement> {
    let declaration = module.get_type(owner)?;
    if declaration.id != owner
        || declaration.kind != TypeKind::Record
        || !declaration.type_params.is_empty()
        || declaration.is_transparent_wrapper
        || declaration.fields.len() > 64
        || declaration.declared_layout.as_ref().is_some_and(|layout| {
            let slot = verum_common::layout::VALUE_SLOT_SIZE;
            layout.alignment != slot || layout.size != declaration.fields.len() as u64 * slot
        })
    {
        return None;
    }
    let declared = declaration.fields.get(field as usize)?;
    let norm_ty = crate::llvm::array_storage::normalize_byte_array(Some(module), ty);
    let TypeRef::Array { element, length } = norm_ty.as_ref() else {
        return None;
    };
    let format = PackedElement::for_element(element)?;
    let norm_decl_ref =
        crate::llvm::array_storage::normalize_byte_array(Some(module), &declared.type_ref);
    let norm_decl_ty = declared
        .declaration_type
        .as_ref()
        .map(|d| crate::llvm::array_storage::normalize_byte_array(Some(module), d));
    if norm_decl_ref.as_ref() != norm_ty.as_ref()
        || norm_decl_ty.as_deref() != Some(norm_ty.as_ref())
        || u64::from(declared.offset) != u64::from(field) * verum_common::layout::VALUE_SLOT_SIZE
        || *length == 0
    {
        return None;
    }
    let expected = if **element == TypeRef::Concrete(TypeId::U8) {
        Fact::Packed {
            width: 1,
            float: false,
            count: *length,
        }
    } else if format.width > 1 {
        Fact::List
    } else {
        return None;
    };
    Some(Requirement {
        read,
        parameter: parameter_reg,
        owner,
        field,
        expected,
    })
}

/// A borrowed tensor handle is not an IndexTensor fact. Its rank and dtype
/// are checked at run time. Prove only that the operand came from the same
/// declared ownership path that would retain a native tensor on a typed copy.
pub(in crate::llvm) fn tensor_storage_reads(
    module: &VbcModule,
    f: &FunctionDescriptor,
    body: &[I],
    flow: &InstructionFlow,
    reads: &mut Map<usize, Reg>,
) {
    use verum_vbc::instruction::TensorSubOpcode;
    // Observe the same analysis bound as other parameter field proofs.
    // A jump back to entry would invalidate the incoming parameter identity.
    if f.params.is_empty() || body.len() > LIMIT || flow.entry_is_target {
        return;
    }
    for (pc, op) in body.iter().enumerate() {
        let I::TensorExtended { sub_op, operands } = op else {
            continue;
        };
        if *sub_op != TensorSubOpcode::IndexValue.to_byte() || !flow.reachable[pc] {
            continue;
        }
        let Ok([dst, source, _]) = crate::llvm::instruction::exact_operand_registers(operands)
        else {
            continue;
        };
        let block = flow.starts.partition_point(|&start| start <= pc);
        let Some(&start) = block.checked_sub(1).and_then(|i| flow.starts.get(i)) else {
            continue;
        };
        if borrowed_tensor_field(module, f, body, start, pc, dst, source).is_some() {
            reads.insert(pc, source);
        }
    }
}

fn borrowed_tensor_field(
    module: &VbcModule,
    f: &FunctionDescriptor,
    body: &[I],
    start: usize,
    pc: usize,
    dst: Reg,
    mut source: Reg,
) -> Maybe<()> {
    use verum_vbc::{
        copy_plan::{self, CopyNode},
        types::{CbgrTier, Mutability},
    };

    // Trace actual reads back to a shared parameter, without crossing
    // a branch target, call or intervening write to a temporary.
    let mut fields = List::new();
    for op in body.get(start..pc)?.iter().rev() {
        if usize::from(source.0) < f.params.len() {
            break;
        }
        match op {
            I::Mov { dst, src } if *dst == source => source = *src,
            I::GetF {
                dst,
                obj,
                field_idx,
            } if *dst == source => {
                fields.push(*field_idx);
                source = *obj;
            }
            _ => return None,
        }
    }
    let index = usize::from(source.0);
    let physical = &f.params.get(index)?.type_ref;
    let declared = f.semantic_parameter_types()?.get(index)?.as_ref()?;
    let TypeRef::Reference {
        inner,
        mutability: Mutability::Immutable,
        tier: CbgrTier::Tier0 | CbgrTier::Tier1,
    } = declared
    else {
        return None;
    };
    // Source parameters can carry the referent directly. Archive signatures
    // can retain the reference wrapper. Both must name the exact same record.
    if fields.is_empty() || source == dst || (physical != declared && physical != inner.as_ref()) {
        return None;
    }

    // No register reuse (including a backedge), address-taking or writes
    // through aliases. Unknown operations cannot establish this proof.
    for (site, op) in body.iter().enumerate() {
        if site == pc {
            continue;
        }
        match op {
            I::DropTyped { src, .. } | I::DropRef { src } if *src == source => return None,
            I::SetF { .. }
            | I::SetFieldNamed { .. }
            | I::SetE { .. }
            | I::SetVariantData { .. }
            | I::AtomicStore { .. }
            | I::AtomicCas { .. }
            | I::MemExtended { .. } => return None,
            I::Call { .. } | I::CallG { .. } => {}
            _ if crate::llvm::array_storage::operands::Operands::decode(op)?.takes_places => {
                return None;
            }
            _ => {}
        }
        if super::overwrites_register(op, source) {
            return None;
        }
    }
    let plan = copy_plan::build(module, inner).ok()?;
    let mut node = plan.nodes.first()?;
    for field in fields.into_iter().rev() {
        let CopyNode::Record { owner, fields } = node else {
            return None;
        };
        let declared = module.get_type(*owner)?.fields.get(field as usize)?;
        if declared.declaration_type.as_ref()? != &declared.type_ref
            || u64::from(declared.offset)
                != u64::from(field) * verum_common::layout::VALUE_SLOT_SIZE
        {
            return None;
        }
        node = plan.nodes.get(fields.get(field as usize)?.0)?;
    }
    matches!(node, CopyNode::TensorStorage).then_some(())
}

pub(in crate::llvm) fn requirements(
    module: &VbcModule,
    f: &FunctionDescriptor,
    body: &[I],
    flow: &InstructionFlow,
    inputs: &mut ContainerInputs,
) -> List<Requirement> {
    let mut result = List::new();
    let has_clone_array = body.iter().any(|op| {
        matches!(
            op,
            I::CloneTyped {
                type_ref: TypeRef::Array { .. },
                ..
            }
        )
    });
    let has_ref_slice = body.iter().any(|op| {
        matches!(
            op,
            I::CbgrExtended { sub_op, .. }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefSlice.to_byte()
        )
    });
    if body.len() > LIMIT
        || flow.entry_is_target
        || (!has_clone_array && !has_ref_slice)
    {
        return result;
    }
    let local = |r: Reg| usize::from(r.0) >= f.params.len() && r.0 < f.register_count;
    // Track deterministic record owners for local New/Call/Mov values on the
    // entry prefix so `let r = make_box(); &r.proof[..]` and `let r = Box { ... }; &r.proof[..]`
    // can submit a `GetF -> RefSlice` requirement for full interprocedural verification (T5574).
    let mut record_owners: Map<Reg, TypeId> = Map::new();
    for i in 0..f.params.len().min(64) {
        let reg = Reg(i as u16);
        if let Some(owner) = parameter(f, reg) {
            record_owners.insert(reg, owner);
        }
    }
    let mut prefix_broken_for_clone = false;
    for pc in path(body) {
        match &body[pc] {
            I::TryBegin { .. } | I::TryEnd | I::Jmp { .. } => {}
            I::LoadUnit { dst } if local(*dst) => {
                record_owners.remove(dst);
            }
            I::Mov { dst, src } if local(*dst) => {
                let owner = record_owners.get(src).copied();
                record_owners.remove(dst);
                if let Some(owner) = owner {
                    record_owners.insert(*dst, owner);
                }
            }
            I::New { dst, type_id, .. } if has_ref_slice && local(*dst) => {
                prefix_broken_for_clone = true;
                record_owners.insert(*dst, TypeId(*type_id));
            }
            I::Call { dst, func_id, .. } if has_ref_slice && local(*dst) => {
                prefix_broken_for_clone = true;
                record_owners.remove(dst);
                if let Ok(callee) = crate::llvm::context::FunctionContext::resolve_call_in(
                    module,
                    f.func_id_base,
                    *func_id,
                ) && let TypeRef::Concrete(owner) = callee.return_type
                    && !owner.is_builtin()
                {
                    record_owners.insert(*dst, owner);
                }
            }
            I::GetF {
                dst,
                obj,
                field_idx,
            } if local(*dst) => {
                record_owners.remove(dst);
                let copy = pc + 1;
                if !prefix_broken_for_clone
                    && !f.params.is_empty()
                    && let Some(I::CloneTyped {
                        dst: output,
                        src,
                        type_ref,
                    }) = body.get(copy)
                {
                    if *src != *dst
                        || !local(*output)
                        || !flow.reachable[copy]
                        || flow.starts.binary_search(&copy).is_ok()
                        || inputs.contains_key(&copy)
                        || result.len() >= 64
                    {
                        break;
                    }
                    let Some(needed) = requirement(module, f, pc, *obj, *field_idx, type_ref) else {
                        break;
                    };
                    inputs.insert(copy, (*src, Some(needed.expected)));
                    result.push(needed);
                    continue;
                }
                if !has_ref_slice {
                    break;
                }
                // T5574: direct `GetF` of a packed `[Byte; N]` (or transparent alias) field
                // whose destination feeds a `RefSlice` in the same body. Only record a
                // requirement when the destination register is actually consumed by a
                // reachable `RefSlice`, so unrelated field reads stay untouched.
                let feeds_ref_slice = body.iter().enumerate().any(|(rpc, rop)| {
                    flow.reachable[rpc]
                        && matches!(
                            rop,
                            I::CbgrExtended { sub_op, operands }
                                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefSlice.to_byte()
                                    && verum_vbc::encoding::SliceProjectionLayout::decode(operands, &mut 0)
                                        .is_ok_and(|([_, source, _, _], _)| source == *dst)
                        )
                });
                if feeds_ref_slice
                    && !inputs.contains_key(&pc)
                    && result.len() < 64
                    && let Some(&owner) = record_owners.get(obj)
                    && let Some(field_desc) = module
                        .get_type(owner)
                        .and_then(|t| t.fields.get(*field_idx as usize))
                    && let Some(norm) = crate::llvm::array_storage::resolve_transparent_byte_array(
                        module,
                        &field_desc.type_ref,
                    )
                    && let Some(needed) = field_requirement(module, owner, pc, *obj, *field_idx, &norm)
                {
                    inputs.insert(pc, (*dst, Some(needed.expected)));
                    result.push(needed);
                }
                prefix_broken_for_clone = true;
            }
            I::CloneTyped { .. } if result.last().is_some_and(|item| item.read + 1 == pc) => {}
            I::LoadI { dst, .. }
            | I::LoadSmallI { dst, .. }
            | I::LoadTrue { dst }
            | I::LoadFalse { dst }
            | I::BinaryI { dst, .. }
            | I::Bitwise { dst, .. }
            | I::CmpI { dst, .. }
            | I::UnaryI { dst, .. }
            | I::CvtBI { dst, .. }
                if has_ref_slice && local(*dst) =>
            {
                prefix_broken_for_clone = true;
                record_owners.remove(dst);
            }
            I::SetF { .. }
            | I::MemExtended { .. }
            | I::CbgrExtended { .. }
            | I::DropRef { .. }
            | I::DropTyped { .. }
                if has_ref_slice =>
            {
                prefix_broken_for_clone = true;
            }
            _ => break,
        }
    }
    result
}

#[derive(Clone, Copy)]
enum Value {
    Fresh(usize),
    Argument(Reg),
    Call(Producer),
}

/// Resolve a selected argument or a constructor's sole normal return. A
/// writable borrow, opaque operation or structural record copy ends the proof.
/// No payload address is inferred from the nominal type.
pub(in crate::llvm) fn source(
    module: &VbcModule,
    f: &FunctionDescriptor,
    site: Maybe<(usize, Reg)>,
    needed: Requirement,
) -> Maybe<Source> {
    let body = f.instructions.as_deref()?;
    let field_count = module.get_type(needed.owner)?.fields.len();
    let mut facts = ArrayResultFacts::default();
    let mut values = Map::new();
    let mut written: Map<usize, Set<u32>> = Map::new();
    let mut installed: Map<usize, Source> = Map::new();
    if f.params.len() > 64 {
        return None;
    }
    for i in 0..f.params.len() {
        let reg = Reg(i as u16);
        if parameter(f, reg) == Some(needed.owner) {
            values.insert(reg, Value::Argument(reg));
        }
    }
    for pc in path(body) {
        let op = &body[pc];
        let observed = match (site, op) {
            (Some((call, reg)), I::Call { .. }) if call == pc => Some(reg),
            (Some((read_pc, reg)), I::GetF { obj, .. }) if read_pc == pc && *obj == reg => {
                Some(reg)
            }
            (None, I::Ret { value })
                if f.return_type == TypeRef::Concrete(needed.owner)
                    && f.semantic_return.as_ref() == Some(&f.return_type) =>
            {
                Some(*value)
            }
            _ => None,
        };
        if let Some(reg) = observed {
            return match *values.get(&reg)? {
                Value::Fresh(alloc)
                    if written.get(&alloc).is_some_and(|w| w.len() == field_count) =>
                {
                    installed.get(&alloc).copied()
                }
                Value::Fresh(_) => None,
                Value::Call(edge) => Some(Source::Constructor(edge)),
                Value::Argument(input) => Some(Source::Parameter(input)),
            };
        }
        match op {
            I::TryBegin { .. } | I::TryEnd | I::Jmp { .. } => {}
            I::New {
                dst,
                type_id,
                field_count: count,
            } if *type_id == needed.owner.0 && *count as usize == field_count => {
                facts.forget(*dst);
                values.insert(*dst, Value::Fresh(pc));
                written.insert(pc, Set::new());
            }
            I::New { dst, .. } => {
                facts.forget(*dst);
                values.remove(dst);
            }
            I::Call { dst, args, .. }
                if !args
                    .iter()
                    .any(|arg| matches!(values.get(&arg), Some(Value::Fresh(_)))) =>
            {
                // Neither an unescaped allocation nor its fields are passed
                // to this function. Its result requires an exact native edge.
                facts.forget(*dst);
                values.insert(*dst, Value::Call(Producer { pc, dst: *dst }));
            }
            I::Mov { dst, src } => {
                let value = values.get(src).copied();
                values.remove(dst);
                if let Some(value) = value {
                    values.insert(*dst, value);
                }
                facts.observe(op);
            }
            I::LoadI { dst, .. }
            | I::LoadSmallI { dst, .. }
            | I::LoadUnit { dst }
            | I::LoadTrue { dst }
            | I::LoadFalse { dst }
            | I::NewList { dst, .. } => {
                values.remove(dst);
                facts.observe(op);
            }
            I::BinaryI { dst, a, b, .. }
            | I::Bitwise { dst, a, b, .. }
            | I::CmpI { dst, a, b, .. }
                if !matches!(values.get(a), Some(Value::Fresh(_)))
                    && !matches!(values.get(b), Some(Value::Fresh(_))) =>
            {
                values.remove(dst);
                facts.observe(op);
            }
            I::UnaryI { dst, src, .. }
            | I::CvtBI { dst, src }
            | I::CvtToI { dst, src }
                if !matches!(values.get(src), Some(Value::Fresh(_))) =>
            {
                values.remove(dst);
                facts.observe(op);
            }
            I::GetF { dst, obj, .. } => {
                // Reading a field does not mutate the record or expose its interior
                // storage; only a `SetF` or escape into a `Call` invalidates `Fresh`.
                let _ = obj;
                values.remove(dst);
                facts.forget(*dst);
            }
            I::CbgrExtended { sub_op, operands }
                if *sub_op == verum_vbc::instruction::CbgrSubOpcode::RefSlice.to_byte() =>
            {
                let ([dst, src, _, _], _) =
                    verum_vbc::encoding::SliceProjectionLayout::decode(operands, &mut 0).ok()?;
                if matches!(values.get(&src), Some(Value::Fresh(_))) {
                    return None;
                }
                values.remove(&dst);
                facts.forget(dst);
            }
            I::DropTyped { src, .. } | I::DropRef { src }
                if !matches!(values.get(src), Some(Value::Fresh(_))) => {}
            I::ListPush { list, val }
                if facts.get(*list) == Some(Fact::List)
                    && matches!(facts.get(*val), Some(Fact::Integer(_))) =>
            {
                facts.observe(op);
            }
            I::MemExtended { sub_op, operands } if *sub_op == Mem::NewByteArray.to_byte() => {
                let [dst, _, seed] = PackedArrayLayout::for_subopcode(*sub_op)?
                    .decode(operands, &mut 0)
                    .ok()?
                    .regs;
                if !matches!(facts.get(seed), Some(Fact::Integer(0..=255))) {
                    return None;
                }
                values.remove(&dst);
                if !facts.observe(op) {
                    return None;
                }
            }
            I::MemExtended { sub_op, .. } if *sub_op == Mem::ByteArrayStore.to_byte() => {
                if !facts.observe(op) {
                    return None;
                }
            }
            I::SetF {
                obj,
                field_idx,
                value,
            } if matches!(values.get(obj), Some(Value::Fresh(_)))
                && (*field_idx as usize) < field_count =>
            {
                let Some(Value::Fresh(alloc)) = values.get(obj).copied() else {
                    return None;
                };
                let stored = module
                    .get_type(needed.owner)?
                    .fields
                    .get(*field_idx as usize)?;
                let norm_stored_ref =
                    crate::llvm::array_storage::normalize_byte_array(Some(module), &stored.type_ref);
                let norm_stored_decl = stored
                    .declaration_type
                    .as_ref()
                    .map(|d| crate::llvm::array_storage::normalize_byte_array(Some(module), d));
                if !written.entry(alloc).or_default().insert(*field_idx)
                    || norm_stored_decl.as_deref() != Some(norm_stored_ref.as_ref())
                    || matches!(stored.type_ref, TypeRef::Concrete(id) if id.is_numeric())
                        && !matches!(facts.get(*value), Some(Fact::Integer(_)))
                    || matches!(values.get(value), Some(Value::Fresh(_) | Value::Argument(_)))
                {
                    return None;
                }
                if *field_idx == needed.field {
                    if installed.contains_key(&alloc) {
                        return None;
                    }
                    let array = match values.get(value) {
                        Some(Value::Call(edge)) => Some(*edge),
                        None if facts.get(*value) == Some(needed.expected) => None,
                        _ => return None,
                    };
                    installed.insert(
                        alloc,
                        Source::Stored {
                            allocation: alloc,
                            pc,
                            object: *obj,
                            array,
                        },
                    );
                }
            }
            _ => return None,
        }
    }
    None
}
