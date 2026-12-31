//! Evidence for one observed protocol return, evaluated by the heap census.
//! This proves the producer boundary and identifies the two projection edges.
//! It does NOT prove the absence of later reads, slot aliases, active handlers
//! or observers in the caller, and confers no permission to destroy a value.
use super::{isolated_step, scalar};
use crate::{
    bytecode::{decode_instruction, encode_instruction},
    drop_plan::{self, DropPlan},
    instruction::{Instruction as I, Reg},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    mono::TypeSubstitution,
    types::{StringId, TypeId, TypeRef},
};
use verum_common::{
    List, Maybe,
    well_known_types::{maybe_none_tag, maybe_success_tag},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, serde::Serialize)]
pub(crate) struct FreshStep {
    pub none_target: u32,
    pub after_projection: u32,
}

pub(super) fn wire<'a>(module: &'a VbcModule, f: &FunctionDescriptor) -> Maybe<&'a [u8]> {
    let start = f.bytecode_offset as usize;
    let len = f.bytecode_length as usize;
    (len <= 16384).then_some(())?;
    module.bytecode.get(start..start.checked_add(len)?)
}

/// Recompute dispatch using the final wire selector and compare with the
/// actual frame. Cached IR indices and source names are not wire identities.
#[cfg(feature = "heap_census")]
pub(crate) fn inspect(
    module: &VbcModule,
    caller: FunctionId,
    resume: u32,
    producer: FunctionId,
    after_make: u32,
    shape: (TypeId, u32, u32),
) -> Maybe<FreshStep> {
    certify(module, caller, resume, producer, Some((after_make, shape)))
}

type Observation = (u32, (TypeId, u32, u32));

/// Every returning path must issue a new scalar sum. For an observed
/// allocation, also require the exact allocation instruction on a path.
pub(super) fn certify(
    module: &VbcModule,
    caller: FunctionId,
    resume: u32,
    producer: FunctionId,
    observation: Maybe<Observation>,
) -> Maybe<FreshStep> {
    let f = module.get_function(caller)?;
    let step = module.get_function(producer)?;
    if f.id != caller
        || step.id != producer
        || step.params.len() != 1
        || step.is_generator
        || !step.contexts.is_empty()
        || step.closure_capture_count.is_some()
    {
        return None;
    }
    let body = wire(module, f)?;
    let mut pc = 0;
    let mut bound = None;
    // The shared decoder narrows some operands to u32. Compare only the
    // witnessed call and projection, never re-encode unrelated caller code.
    let mut scratch = Default::default();
    let mut check = |start: usize, end: usize, op: &I| {
        encode_instruction(op, &mut scratch);
        let exact = scratch.as_slice() == body.get(start..end)?;
        scratch.clear();
        exact.then_some(())
    };
    let (cursor, slot, owner_slot) = loop {
        let start = pc;
        let op = decode_instruction(body, &mut pc).ok()?;
        if pc == resume as usize {
            let I::CallM {
                method_id,
                args,
                receiver,
                dst,
            } = op
            else {
                return None;
            };
            check(start, pc, &op)?;
            let (at, binding) = bound?;
            check(at, start, &binding)?;
            let I::BindMethodReceiver { type_ref: ty } = binding else {
                return None;
            };
            let selector = StringId(method_id);
            if args.count != 0
                || receiver == dst
                || receiver.0 >= f.register_count
                || dst.0 >= f.register_count
                || !crate::mono::is_concrete_type(&ty)
                || module.object_method_receiver(&ty, selector).is_some()
                || step.source_receiver.as_ref() != Some(&ty)
            {
                return None;
            }
            let (selected, _) = module
                .bound_protocol_method(
                    &ty,
                    selector,
                    0,
                    None,
                    &[],
                    &mut |head, qualifier, member, static_only| {
                        if static_only
                            || member != "next"
                            || !qualifier.is_some_and(|q| q.contains('.'))
                        {
                            return Ok(None);
                        }
                        module.protocol_member_owner(head, qualifier, member, false)
                    },
                )
                .ok()??;
            if selected != producer {
                return None;
            }
            break (ty, dst, receiver);
        }
        if pc > resume as usize {
            return None;
        }
        bound = matches!(op, I::BindMethodReceiver { .. }).then_some((start, op));
    };
    let mut edge = |pc: &mut usize| {
        let start = *pc;
        let op = decode_instruction(body, pc).ok()?;
        if !matches!(
            op,
            I::IsVar { .. }
                | I::JmpIf { .. }
                | I::GetVariantData { .. }
                | I::DropRef { .. }
                | I::DropTyped { .. }
        ) {
            return None;
        }
        check(start, *pc, &op)?;
        Some(op)
    };
    let I::IsVar {
        dst: test,
        value,
        tag,
    } = edge(&mut pc)?
    else {
        return None;
    };
    let I::JmpIf { cond, offset } = edge(&mut pc)? else {
        return None;
    };
    let target = pc.checked_add_signed(offset as isize)?;
    let I::GetVariantData {
        dst,
        variant,
        field: 0,
    } = edge(&mut pc)?
    else {
        return None;
    };
    if value != slot
        || test == slot
        || test.0 >= f.register_count
        || tag != maybe_none_tag()
        || cond != test
        || variant != slot
        || dst == slot
        || dst.0 >= f.register_count
        || target < pc
        || target >= body.len()
    {
        return None;
    }
    let mut boundary = pc;
    while boundary < target {
        decode_instruction(body, &mut boundary).ok()?;
    }
    if boundary != target {
        return None;
    }

    // A boundary alone may denote an unrelated operation or invalid bytes.
    // The hidden local must enter the cleanup of this exact cursor.
    match edge(&mut boundary)? {
        I::DropRef { src } if src == owner_slot => {}
        I::DropTyped { src, type_ref } if src == owner_slot && type_ref == cursor => {}
        _ => return None,
    }
    let DropPlan::Sum { owner, variants } = drop_plan::build(module, &step.return_type).ok()?
    else {
        return None;
    };
    if observation.is_some_and(|(_, shape)| owner != shape.0)
        || variants.len() != 2
        || !variants
            .iter()
            .any(|(t, v)| *t == maybe_none_tag() && v.is_empty())
        || !variants
            .iter()
            .any(|(t, v)| *t == maybe_success_tag() && matches!(v.as_slice(), [DropPlan::Ignore]))
    {
        return None;
    }
    // Ignore also describes borrowed references. Check the declared payload
    // itself after substitution, not just the absence of a destructor.
    let sum = module.get_type(owner)?;
    let args = match &step.return_type {
        TypeRef::Instantiated { base, args } if *base == owner => args.as_slice(),
        TypeRef::Concrete(base) if *base == owner => &[][..],
        _ => return None,
    };
    let field = sum
        .variants
        .iter()
        .find(|v| v.tag == maybe_success_tag())?
        .fields
        .first()?
        .declaration_type
        .as_ref()?;
    if sum.drop_fn.is_some()
        || sum.is_transparent_wrapper
        || !scalar(
            &TypeSubstitution::new(&sum.type_params, args)
                .apply(field)
                .ok()?,
        )
    {
        return None;
    }
    let DropPlan::Record {
        owner: base,
        owner_args,
        fields,
        ..
    } = drop_plan::build(module, &cursor).ok()?
    else {
        return None;
    };
    let record = module.get_type(base)?;
    let subst = TypeSubstitution::new(&record.type_params, &owner_args);
    if record.drop_fn.is_some()
        || record.is_transparent_wrapper
        || record.fields.len() != fields.len()
        || !record.fields.iter().all(|field| {
            field
                .declaration_type
                .as_ref()
                .and_then(|ty| subst.apply(ty).ok())
                .is_some_and(|ty| scalar(&ty))
        })
    {
        return None;
    }
    prove_returns(
        wire(module, step)?,
        step.register_count,
        fields.len(),
        owner,
        observation,
    )?;
    Some(FreshStep {
        none_target: target as u32,
        after_projection: pc as u32,
    })
}

// For each path, a scalar slot is initialized and contains no alias. The
// sole live shell moves linearly. Its old slot becomes unreadable even on
// an untaken branch. Forward-only edges and a common budget bound all paths.
#[derive(Clone, Copy, Default)]
struct Path {
    scalars: u128,
    shell: Maybe<Reg>,
    pending: bool,
}

fn prove_returns(
    body: &[u8],
    width: u16,
    fields: usize,
    owner: TypeId,
    observation: Maybe<Observation>,
) -> Maybe<()> {
    if !(1..=128).contains(&width) || body.len() > 4096 {
        return None;
    }
    let mut boundaries = List::new();
    let mut encoded = Default::default();
    let mut pc = 0;
    while pc < body.len() {
        if boundaries.len() >= 512 {
            return None;
        }
        let start = pc;
        boundaries.push(pc);
        let op = decode_instruction(body, &mut pc).ok()?;
        if !isolated_step(&op, fields) {
            return None;
        }
        // Once per isolated instruction, not once per visited path.
        encode_instruction(&op, &mut encoded);
        if encoded.as_slice() != body.get(start..pc)? {
            return None;
        }
        encoded.clear();
    }
    let bit = |r: Reg| (r.0 != 0 && r.0 < width).then(|| 1u128 << r.0);
    let mut stack = List::new();
    stack.push((0usize, Path::default()));
    let mut fuel = 1024usize;
    let mut seen = observation.is_none();
    while let Some((mut pc, mut path)) = stack.pop() {
        loop {
            fuel = fuel.checked_sub(1)?;
            let op = decode_instruction(body, &mut pc).ok()?;
            let read = |r| ((path.scalars & bit(r)?) != 0).then_some(());
            let written = match op {
                I::GetF { dst, .. }
                | I::LoadI { dst, .. }
                | I::LoadSmallI { dst, .. }
                | I::LoadTrue { dst }
                | I::LoadFalse { dst } => Some(dst),
                I::SetF { value, .. } => {
                    read(value)?;
                    None
                }
                I::CloneTyped { src, dst, .. } => {
                    read(src)?;
                    Some(dst)
                }
                I::BinaryI { dst, a, b, .. } | I::CmpI { dst, a, b, .. } => {
                    read(a)?;
                    read(b)?;
                    Some(dst)
                }
                I::DropTyped { src, .. } => {
                    read(src)?;
                    path.scalars &= !bit(src)?;
                    None
                }
                I::Mov { dst, src } if path.shell == Some(src) => {
                    if path.pending || dst == src {
                        return None;
                    }
                    path.scalars &= !bit(dst)?;
                    path.shell = Some(dst);
                    None
                }
                I::Mov { dst, src } => {
                    read(src)?;
                    Some(dst)
                }
                I::MakeVariantTyped {
                    dst,
                    type_id,
                    tag,
                    field_count,
                } => {
                    if path.shell.is_some()
                        || TypeId(type_id) != owner
                        || !((tag == maybe_none_tag() && field_count == 0)
                            || (tag == maybe_success_tag() && field_count == 1))
                    {
                        return None;
                    }
                    seen |= observation == Some((pc as u32, (owner, tag, field_count)));
                    path.scalars &= !bit(dst)?;
                    path.shell = Some(dst);
                    path.pending = field_count == 1;
                    None
                }
                I::SetVariantData {
                    variant,
                    field: 0,
                    value,
                } if path.pending && path.shell == Some(variant) => {
                    read(value)?;
                    path.pending = false;
                    None
                }
                I::Jmp { offset } | I::JmpIf { offset, .. } | I::JmpNot { offset, .. } => {
                    let target = pc.checked_add_signed(offset as isize)?;
                    if target < pc || boundaries.as_slice().binary_search(&target).is_err() {
                        return None;
                    }
                    if let I::JmpIf { cond, .. } | I::JmpNot { cond, .. } = op {
                        read(cond)?;
                        if stack.len() >= 64 {
                            return None;
                        }
                        stack.push((target, path));
                    } else {
                        pc = target;
                    }
                    None
                }
                I::Ret { value } if path.shell == Some(value) && !path.pending => break,
                I::Nop => None,
                _ => return None,
            };
            if let Some(dst) = written {
                if path.shell == Some(dst) {
                    return None;
                }
                path.scalars |= bit(dst)?;
            }
        }
    }
    seen.then_some(())
}
