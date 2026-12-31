//! A direct producer hands one freshly allocated list to a local binding.
//! No proof here retires storage. The entry guard must still authenticate
//! both slots, every intervening method dispatch and the completed Drop.
use super::{
    Body, DetachedSlots, FunctionId, I, Maybe, Reg, VbcModule, Vocabulary, decode_instruction,
};
use crate::{TypeId, TypeRef, instruction::TextSubOpcode};

fn text_list(module: &VbcModule, ty: &TypeRef) -> bool {
    matches!(ty, TypeRef::Instantiated { base, args }
    if *base != TypeId::ARRAY
        && matches!(args.as_slice(), [TypeRef::Concrete(TypeId::TEXT)])
        && crate::drop_plan::build(module, ty).is_ok_and(|plan| {
            matches!(plan.list_element(module), Ok(Some(TypeRef::Concrete(TypeId::TEXT))))
        }))
}

impl DetachedSlots {
    /// Returns the protected slots, sole owning binding and wire PC just
    /// after its normal destructor. An unwind never authorizes retirement.
    pub(in crate::interpreter) fn split(
        module: &VbcModule,
        id: FunctionId,
        resume: u32,
        root: Reg,
    ) -> Maybe<(Self, Reg, u32)> {
        let f = module.get_function(id)?;
        if f.id != id
            || !f.params.is_empty()
            || !f.contexts.is_empty()
            || f.closure_capture_count.is_some()
            || f.is_generator
            || f.register_count > 64
            || f.bytecode_length > 4096
            || module.header.version_minor < crate::format::TEXT_SPLIT_HASH_OPS_VERSION
        {
            return None;
        }
        let body = Body::read_with(module, f, Vocabulary::Append, None)?;
        let steps = &body.steps;
        let op = |i: usize| {
            let mut pc = steps.get(i)?.pc;
            decode_instruction(body.wire, &mut pc).ok()
        };
        let start = body.index(resume as usize)?;
        let producer = start.checked_sub(1)?;
        if steps[producer].writes != Some(root)
            || !matches!(op(producer)?, I::TextExtended { sub_op, .. }
                if sub_op == TextSubOpcode::Split as u8)
        {
            return None;
        }

        // Independent input temporaries can be destroyed before the move.
        // No call, borrow, alternative entry or implicit dispatch is legal.
        let mut handoff = start;
        let binding = loop {
            match op(handoff)? {
                I::Mov { dst, src } if src == root && dst != root => break dst,
                I::Nop => {}
                I::DropTyped { type_ref, .. } if Body::inert_drop(&type_ref) => {}
                _ => return None,
            }
            handoff += 1;
        };
        let mut slots = Self::from_table((1u64 << root.0) | (1u64 << binding.0), root)?;
        if slots.contains(Reg(0)) {
            return None;
        }
        slots.requires_entry = true;
        slots.has_plain_arguments = true;
        let before = Self::prefix(&body, producer)?;
        let mut staged = vec![false; steps.len()];
        for (i, s) in steps.iter().enumerate() {
            // No address, even one hidden by a subsequent LoadUnit, may
            // ever refer to either slot. Only explicit full-range method
            // operands can be submitted to the live dispatch check.
            if s.borrow.is_some_and(|r| slots.contains(r))
                || s.receiver
                    .is_some_and(|r| !s.plain_method || slots.contains(r))
                || s.args.is_some_and(|a| {
                    !slots.disjoint(a) || slots.contains(a.start) || !before[i] && a.count == 0
                })
                || s.target.is_some_and(|t| {
                    (start..=handoff).contains(&t) || before[t] && (!before[i] || s.handler)
                })
                || !before[i] && s.fallthrough && before[i + 1]
            {
                return None;
            }
            let instr = op(i)?;
            if let I::SetCallWitness { ref type_args } = instr {
                if type_args.is_empty()
                    || !type_args.iter().all(crate::mono::is_concrete_type)
                    || !steps.get(i + 1)?.plain_method
                {
                    return None;
                }
                staged[i + 1] = true;
            }
            if before[i] || (start..handoff).contains(&i) {
                if s.reads.iter().flatten().any(|&r| slots.contains(r))
                    || i != producer
                        && s.writes.is_some_and(|r| slots.contains(r))
                        && !matches!(instr, I::LoadUnit { .. })
                {
                    return None;
                }
                if i != producer {
                    match instr {
                        I::Nop
                        | I::LoadUnit { .. }
                        | I::LoadK { .. }
                        | I::LoadI { .. }
                        | I::Mov { .. }
                        | I::Jmp { .. }
                        | I::TryBegin { .. }
                        | I::Ref { .. }
                        | I::SetCallWitness { .. }
                        | I::Call { .. }
                        | I::CallM { .. } => {}
                        I::DropTyped { type_ref, .. } if Body::inert_drop(&type_ref) => {}
                        _ => return None,
                    }
                }
                continue;
            }
            match instr {
                I::DropTyped { src, ref type_ref } if slots.contains(src) => {
                    if src != binding || !text_list(module, type_ref) {
                        return None;
                    }
                }
                I::DropTyped { ref type_ref, .. }
                    if !Body::inert_drop(type_ref) && !text_list(module, type_ref) =>
                {
                    return None;
                }
                I::Deref { .. } | I::ChkRef { .. } => return None,
                _ => {}
            }
        }
        if steps.iter().any(|s| s.target.is_some_and(|t| staged[t])) {
            return None;
        }

        // Exceptions can originate before or after the handoff. Only
        // cleanup and rethrow are valid, never an observer or a rejoin.
        body.walk_from([], true, None, |s| {
            let mut pc = s.pc;
            match decode_instruction(body.wire, &mut pc).ok()? {
                I::DropTyped { .. } => Some(true),
                I::RethrowException => Some(false),
                _ => None,
            }
        })?;
        let drop_pc = slots.read_until_drop(&body, handoff + 1, binding, true)?;
        Some((slots, binding, drop_pc))
    }
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/split_slots.rs"]
mod tests;
