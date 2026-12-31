//! Transfer from a private append to one selected, read-only observer.
//! Validate the actual caller continuation and every possible instruction
//! of the reader. Dynamic dispatch and raw address exports remain separate
//! runtime obligations.
use super::{
    Body, DetachedSlots, FunctionId, I, List, Maybe, Reg, RegRange, VbcModule, Vocabulary,
    decode_instruction,
};
use crate::encoding::{ElementProjectionAccess, decode_element_projection};

impl DetachedSlots {
    pub(in crate::interpreter) fn reader(m: &VbcModule, id: FunctionId) -> Maybe<()> {
        let f = m.get_function(id)?;
        if f.id != id
            || f.bytecode_length > 4096
            || f.register_count > 64
            || f.params.is_empty()
            || f.params.len() > usize::from(f.register_count)
            || f.requires_intrinsic_implementation()
            || f.is_generator
            || f.closure_capture_count.is_some()
            || !f.contexts.is_empty()
        {
            return None;
        }
        let body = Body::read_with(m, f, Vocabulary::LastUse, None)?;
        for s in &body.steps {
            let mut pc = s.pc;
            let op = decode_instruction(body.wire, &mut pc).ok()?;
            if s.writes == Some(Reg(0)) || s.args.is_some_and(|a| a.count != 0 && a.start == Reg(0))
            {
                return None;
            }
            // r0 may be used only as the source of the length or of a
            // checked, explicitly shared element projection. In particular
            // the backing field, a copy of r0 or its address cannot escape.
            if s.reads.iter().flatten().any(|&r| r == Reg(0)) {
                match op {
                    I::GetF {
                        obj: Reg(0),
                        field_idx: 0,
                        ..
                    }
                    | I::Len { arr: Reg(0), .. } => {}
                    I::CbgrExtended { operands, .. } => {
                        let mut cursor = 0;
                        let ([_, source, index], access) =
                            decode_element_projection(&operands, &mut cursor).ok()?;
                        if source != Reg(0)
                            || index == Reg(0)
                            || access != ElementProjectionAccess::Shared
                            || cursor != operands.len()
                        {
                            return None;
                        }
                    }
                    _ => return None,
                }
            } else {
                match op {
                    I::Nop | I::TryBegin { .. } | I::TryEnd | I::RethrowException
                    | I::Jmp { .. } | I::JmpIf { .. } | I::JmpNot { .. }
                    | I::LoadI { .. } | I::LoadUnit { .. } | I::LoadK { .. }
                    | I::LoadTrue { .. } | I::LoadFalse { .. }
                    | I::IsVar { .. } | I::GetVariantData { .. }
                    | I::CmpI { .. } | I::BinaryI { .. } | I::Mov { .. }
                    // Both operands were checked above. A private cursor can
                    // advance without exposing the list or replacing r0.
                    | I::UnaryI { op: crate::instruction::UnaryIntOp::Inc, .. }
                    | I::Ref { .. } | I::RefLocal { .. } | I::CloneTyped { .. }
                    | I::DropTyped { .. } | I::DropRef { .. } | I::RetV | I::Ret { .. }
                    // The decoder verifies CallG's exact closed body. The
                    // other two calls require a real frame at dispatch.
                    | I::CallG { .. } | I::Call { .. } | I::CallM { .. } => {}
                    I::BindMethodReceiver { .. } if s.exact_call.is_some() => {}
                    _ => return None,
                }
            }
        }
        Some(())
    }

    pub(in crate::interpreter) fn after_append(
        m: &VbcModule,
        id: FunctionId,
        last: u32,
        resume: u32,
        root: Reg,
        binding: Reg,
        protected: u64,
        args: Maybe<RegRange>,
    ) -> Maybe<(Self, u32)> {
        let f = m.get_function(id)?;
        if f.id != id
            || f.bytecode_length > 4096
            || f.register_count > 64
            || binding.0 >= f.register_count
            || root.0 >= f.register_count
            || root == binding
        {
            return None;
        }
        let body = Body::read_with(m, f, Vocabulary::Append, None)?;
        let steps = &body.steps;
        let start = body.index(last as usize)?;
        let after = body.index(resume as usize)?;
        let observer = after.checked_sub(1)?;
        let fixed = (1u64 << root.0) | (1u64 << binding.0);
        if fixed & protected != fixed
            || args.is_some_and(|a| {
                !steps[observer].plain_method
                    || steps[observer].receiver != Some(binding)
                    || steps[observer].args != Some(a)
            })
        {
            return None;
        }
        let op = |i: usize| {
            let mut pc = steps.get(i)?.pc;
            decode_instruction(body.wire, &mut pc).ok()
        };
        // Handler entry may occur from anywhere in the protected interval.
        // It must never rejoin the consumer or export a surviving operand.
        let mut budget = 2048usize;
        for s in steps.iter().filter(|s| s.handler) {
            let mut j = s.target?;
            loop {
                budget = budget.checked_sub(1)?;
                match op(j)? {
                    I::RethrowException => break,
                    I::DropTyped { src, .. }
                        if src == binding || protected & (1u64 << src.0) == 0 =>
                    {
                        j += 1
                    }
                    _ => return None,
                }
            }
        }
        let mut marks = List::from(vec![0u64; steps.len()]);
        let mut work = List::new();
        marks[start] = protected;
        work.push(start);
        while let Some(i) = work.pop() {
            budget = budget.checked_sub(1)?;
            let step = &steps[i];
            let mut mask = marks[i];
            let marked = |r: Reg| mask & (1u64 << r.0) != 0;
            let instr = op(i)?;
            // The append plan proves each such borrow starts a sealed
            // sequence. At runtime a failed or ambiguous push consumes the
            // ticket, and a successful push starts this analysis anew.
            if matches!(instr, I::RefLocal { src, .. } if src == binding) {
                continue;
            }
            if step.writes.is_some_and(|r| fixed & (1u64 << r.0) != 0)
                || step
                    .args
                    .is_some_and(|a| (0..u16::from(a.count)).any(|k| marked(Reg(a.start.0 + k))))
                || i != observer && step.reads.iter().flatten().any(|r| marked(*r))
            {
                return None;
            }
            if i == observer {
                continue;
            }
            match instr {
                I::Nop
                | I::LoadSmallI { .. }
                | I::LoadI { .. }
                | I::LoadUnit { .. }
                | I::LoadK { .. }
                | I::LoadTrue { .. }
                | I::LoadFalse { .. }
                | I::Mov { .. }
                | I::BinaryI { .. }
                | I::CmpI { .. }
                | I::CmpG { .. }
                | I::Not { .. }
                | I::Jmp { .. }
                | I::JmpIf { .. }
                | I::JmpNot { .. }
                | I::TryBegin { .. }
                | I::TryEnd
                | I::DropTyped { .. }
                | I::Ref { .. }
                | I::RefLocal { .. }
                | I::ChkRef { .. }
                | I::Deref { .. }
                | I::Len { .. }
                | I::GetE { .. }
                | I::CloneTyped { .. }
                | I::Concat { .. }
                | I::TextExtended { .. }
                | I::SetCallWitness { .. }
                | I::Call { .. }
                | I::CallM { .. } => {}
                _ => return None,
            }
            if let Some(r) = step.writes {
                mask &= !(1u64 << r.0);
            }
            for j in [
                step.target.filter(|_| !step.handler),
                step.fallthrough.then_some(i + 1),
            ]
            .into_iter()
            .flatten()
            {
                if mask & !marks[j] != 0 {
                    marks[j] |= mask;
                    work.push(j);
                }
            }
        }
        if marks[observer] == 0 {
            return None;
        }
        if args.is_none() {
            // The complete prefix up to the *next* constructor is sealed.
            // Require every temporary address to have been killed. Only the
            // old header slots can now denote the previous list.
            if marks[observer] != fixed
                || !matches!(op(observer)?, I::NewList { dst, .. } if fixed & (1 << dst.0) == 0)
            {
                return None;
            }
            let mut slots = Self {
                requires_entry: true,
                constructor: Some(root),
                ..Self::default()
            };
            slots.words[0] = fixed;
            let drop_pc = slots.read_until_drop(&body, after, binding, false)?;
            return Some((slots, drop_pc));
        }
        let mut mask = marks[observer] & !(1u64 << steps[observer].writes?.0);
        let mut drop_pc = None;
        let mut i = after;
        loop {
            budget = budget.checked_sub(1)?;
            let step = steps.get(i)?;
            let instr = op(i)?;
            if matches!(instr, I::DropTyped { src, .. } if src == binding) {
                if drop_pc.replace(steps.get(i + 1)?.pc as u32).is_some() {
                    return None;
                }
            } else if step
                .reads
                .iter()
                .flatten()
                .any(|r| mask & (1u64 << r.0) != 0)
            {
                return None;
            }
            match instr {
                I::Ret { .. } | I::RetV => break,
                I::Jmp { .. } => {
                    i = step.target?;
                    continue;
                }
                I::Nop
                | I::TryEnd
                | I::DropTyped { .. }
                | I::DebugPrint { .. }
                | I::Mov { .. }
                | I::LoadUnit { .. } => {}
                _ => return None,
            }
            if let Some(r) = step.writes {
                if fixed & (1u64 << r.0) != 0 {
                    return None;
                }
                mask &= !(1u64 << r.0);
            }
            i += 1;
        }
        let mut slots = Self::default();
        slots.words[0] = fixed;
        Some((slots, drop_pc?))
    }
}
