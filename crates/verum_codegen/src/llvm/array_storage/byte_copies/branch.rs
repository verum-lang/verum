//! A guarded byte copy may meet another constructor at a common return.
//! Only the tested tag can supply packed storage to a caller. Prove that
//! every path carrying that tag executes the checked copy, and neither arm
//! can replace or release its result on the way out.
use super::{FunctionDescriptor, I, Reg, TypeId, TypeRef, VbcModule, payload_matches};
use crate::llvm::vbc_lowering::instruction_flow::unwind_cleanup_ranges;
use verum_common::{List, Maybe, Set};
use verum_vbc::module::{ConstId, Constant};

/// A fresh constructor with an independent scalar or text payload, possibly
/// wrapped inside other single-field constructors. Check each installation
/// against the declaration. No register in this arm can refer to an incoming
/// value or to a shell constructed by an earlier iteration.
fn other_arm(
    module: &VbcModule,
    f: &FunctionDescriptor,
    arm: &[I],
    (owner, tag): (TypeId, u32),
    protected: &mut Set<Reg>,
) -> Maybe<Reg> {
    let local = |r: Reg| r.0 != 0 && r.0 < f.register_count;
    let mut constructors = List::new();
    let mut pending = arm;
    let mut fresh = Set::new();
    while let [
        I::MakeVariantTyped {
            dst,
            type_id,
            tag: other,
            field_count: 1,
        },
        rest @ ..,
    ] = pending
    {
        if !local(*dst) || !fresh.insert(*dst) || constructors.len() >= 8 {
            return None;
        }
        if constructors.is_empty() && (TypeId(*type_id) != owner || *other == tag) {
            return None;
        }
        constructors.push((*dst, TypeId(*type_id), *other));
        pending = rest;
    }
    if constructors.is_empty() {
        return None;
    }
    let (init, rest) = pending.split_first()?;
    let (mut src, mut field) = match *init {
        I::LoadK { dst, const_id }
            if matches!(
                module.get_constant(ConstId(const_id)),
                Some(Constant::String(_))
            ) =>
        {
            (dst, TypeRef::Concrete(TypeId::TEXT))
        }
        I::LoadI { dst, .. } => (dst, TypeRef::Concrete(TypeId::INT)),
        _ => return None,
    };
    if !local(src) || !fresh.insert(src) {
        return None;
    }
    protected.extend(fresh);
    pending = rest;
    while let Some((shell, ty, choice)) = constructors.pop() {
        let [
            I::SetVariantData {
                variant,
                field: 0,
                value,
            },
            rest @ ..,
        ] = pending
        else {
            return None;
        };
        if *variant != shell || *value != src {
            return None;
        }
        let inner = TypeRef::Concrete(ty);
        let declared = if constructors.is_empty() {
            &f.return_type
        } else {
            &inner
        };
        payload_matches(module, declared, ty, choice, &field)?;
        src = shell;
        field = inner;
        pending = rest;
    }
    for op in pending {
        let I::Mov { dst, src: from } = *op else {
            return None;
        };
        if !local(dst) || from != src {
            return None;
        }
        protected.insert(dst);
        src = dst;
    }
    Some(src)
}

pub(super) fn joined(
    module: &VbcModule,
    f: &FunctionDescriptor,
    body: &[I],
    success: usize,
    alternate: &[I],
    variant: (TypeId, u32),
    mut owner: Reg,
) -> Maybe<()> {
    let branch = success.checked_sub(1)?;
    let jump = body.len().checked_sub(alternate.len() + 1)?;
    let (I::JmpIf { offset, .. } | I::JmpNot { offset, .. }) = body[branch] else {
        return None;
    };
    if branch.checked_add_signed(offset as isize)? != jump + 1 {
        return None;
    }
    let I::Jmp { offset } = alternate[0] else {
        return None;
    };
    let join = jump.checked_add_signed(offset as isize)?;
    let failure = body.get(jump + 1..join)?;
    super::super::byte_borrows::required(Some(module), &body[..success], &f.params)?;

    // Prefix loops and local cleanup handlers are disjoint from both arms.
    // A handler after the join must terminate with an unconditional rethrow.
    let cleanups = unwind_cleanup_ranges(body);
    for (pc, op) in body[..branch].iter().enumerate() {
        match op {
            I::Jmp { offset } | I::JmpIf { offset, .. } | I::JmpNot { offset, .. }
                if pc.checked_add_signed(*offset as isize)? >= success =>
            {
                return None;
            }
            I::TryBegin { handler_offset } => {
                let entry = pc.checked_add_signed(*handler_offset as isize)?;
                let end = *cleanups.get(&entry)?;
                if entry <= pc || (end >= success && entry < join) {
                    return None;
                }
            }
            I::Ret { .. } | I::RetV => return None,
            _ => {}
        }
    }
    let mut protected = Set::from_iter([Reg(0)]);
    for op in &body[success..jump] {
        if let I::MakeVariantTyped { dst, .. }
        | I::Deref { dst, .. }
        | I::CloneTyped { dst, .. }
        | I::Mov { dst, .. } = op
        {
            protected.insert(*dst);
        }
    }
    if other_arm(module, f, failure, variant, &mut protected)? != owner {
        return None;
    }

    // No further branching except the exact normal skip of an unwind
    // handler. Drops may retire unrelated workspace, never a result alias.
    let mut pc = join;
    let end = body.len() - 1;
    while pc < end {
        match body[pc] {
            I::Mov { dst, src } if src == owner && dst.0 > 0 && dst.0 < f.register_count => {
                protected.insert(dst);
                owner = dst;
            }
            I::DropTyped { src, .. } if !protected.contains(&src) => {}
            I::TryEnd => {
                let I::Jmp { offset } = body[pc + 1] else {
                    return None;
                };
                let resume = (pc + 1).checked_add_signed(offset as isize)?;
                if resume > end || resume != *cleanups.get(&(pc + 2))? + 1 {
                    return None;
                }
                pc = resume;
                continue;
            }
            _ => return None,
        }
        pc += 1;
    }
    matches!(body[end], I::Ret { value } if value == owner).then_some(())
}
