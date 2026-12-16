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
    let TypeRef::Array { element, length } = ty else {
        return None;
    };
    let format = PackedElement::for_element(element)?;
    if declared.type_ref != *ty
        || declared.declaration_type.as_ref() != Some(ty)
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

pub(in crate::llvm) fn requirements(
    module: &VbcModule,
    f: &FunctionDescriptor,
    body: &[I],
    flow: &InstructionFlow,
    inputs: &mut ContainerInputs,
) -> List<Requirement> {
    let mut result = List::new();
    if body.len() > LIMIT
        || flow.entry_is_target
        || f.params.is_empty()
        || !body.iter().any(|op| {
            matches!(
                op,
                I::CloneTyped {
                    type_ref: TypeRef::Array { .. },
                    ..
                }
            )
        })
    {
        return result;
    }
    let local = |r: Reg| usize::from(r.0) >= f.params.len() && r.0 < f.register_count;
    for pc in path(body) {
        match &body[pc] {
            I::TryBegin { .. } | I::TryEnd | I::Jmp { .. } => {}
            I::LoadUnit { dst } | I::Mov { dst, .. } if local(*dst) => {}
            I::GetF {
                dst,
                obj,
                field_idx,
            } if local(*dst) => {
                let copy = pc + 1;
                let Some(I::CloneTyped {
                    dst: output,
                    src,
                    type_ref,
                }) = body.get(copy)
                else {
                    break;
                };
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
            }
            I::CloneTyped { .. } if result.last().is_some_and(|item| item.read + 1 == pc) => {}
            _ => break,
        }
    }
    result
}

#[derive(Clone, Copy)]
enum Value {
    Fresh,
    Argument(Reg),
    Call(Producer),
}

/// Resolve a selected argument or a constructor's sole normal return. A second
/// allocation, writable borrow, opaque operation or structural record copy
/// ends the proof. No payload address is inferred from the nominal type.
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
    let mut allocated = None;
    let mut written = Set::new();
    let mut installed = None;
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
                Value::Fresh if written.len() == field_count => installed,
                Value::Fresh => None,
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
            } if allocated.is_none()
                && *type_id == needed.owner.0
                && *count as usize == field_count =>
            {
                allocated = Some(pc);
                facts.forget(*dst);
                values.insert(*dst, Value::Fresh);
            }
            I::Call { dst, args, .. } if args.count == 0 => {
                // Neither the unescaped allocation nor its fields are passed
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
            | I::NewList { dst, .. } => {
                values.remove(dst);
                facts.observe(op);
            }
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
            I::SetF {
                obj,
                field_idx,
                value,
            } if matches!(values.get(obj), Some(Value::Fresh))
                && (*field_idx as usize) < field_count =>
            {
                let stored = module
                    .get_type(needed.owner)?
                    .fields
                    .get(*field_idx as usize)?;
                if !written.insert(*field_idx)
                    || stored.declaration_type.as_ref() != Some(&stored.type_ref)
                    || matches!(stored.type_ref,TypeRef::Concrete(id) if id.is_numeric())
                        && !matches!(facts.get(*value), Some(Fact::Integer(_)))
                    || matches!(values.get(value), Some(Value::Fresh | Value::Argument(_)))
                {
                    return None;
                }
                if *field_idx == needed.field {
                    if installed.is_some() {
                        return None;
                    }
                    let array = match values.get(value) {
                        Some(Value::Call(edge)) => Some(*edge),
                        None if facts.get(*value) == Some(needed.expected) => None,
                        _ => return None,
                    };
                    installed = Some(Source::Stored {
                        allocation: allocated?,
                        pc,
                        object: *obj,
                        array,
                    });
                }
            }
            _ => return None,
        }
    }
    None
}
