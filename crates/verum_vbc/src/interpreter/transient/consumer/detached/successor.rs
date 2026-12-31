//! After another list takes the append slot the preceding owner can
//! only be read by value. No further append, address or copy is legal.
//! Plain methods remain subject to the live disjoint-operand guard.
use super::{Body, DetachedSlots, I, List, Maybe, Reg, decode_instruction};

impl DetachedSlots {
    pub(super) fn read_until_drop(
        &self,
        body: &Body<'_>,
        start: usize,
        binding: Reg,
        direct: bool,
    ) -> Maybe<u32> {
        let mut seen = List::from(vec![false; body.steps.len()]);
        let mut pending = List::new();
        pending.push(start);
        let mut drop = None;
        while let Some(i) = pending.pop() {
            if i < start {
                return None;
            }
            if std::mem::replace(seen.get_mut(i)?, true) {
                continue;
            }
            let s = body.steps.get(i)?;
            let mut pc = s.pc;
            let op = decode_instruction(body.wire, &mut pc).ok()?;
            if s.writes.is_some_and(|r| self.contains(r))
                || s.args.is_some_and(|args| !self.disjoint(args))
                || s.borrow.is_some_and(|r| self.contains(r))
            {
                return None;
            }
            match op {
                I::Len { arr, .. } if arr == binding => {}
                I::GetE { arr, idx, .. } if arr == binding && !self.contains(idx) => {}
                I::DropTyped { src, .. } if src == binding => {
                    if drop.replace(i).is_some() {
                        return None;
                    }
                    continue;
                }
                _ if s.reads.iter().flatten().any(|&r| self.contains(r)) => return None,
                I::LoadSmallI { .. } | I::CmpG { .. } | I::Not { .. } if direct => {}
                I::Nop
                | I::Mov { .. }
                | I::NewList { .. }
                | I::LoadI { .. }
                | I::LoadUnit { .. }
                | I::LoadK { .. }
                | I::LoadTrue { .. }
                | I::LoadFalse { .. }
                | I::TryBegin { .. }
                | I::TryEnd
                | I::Jmp { .. }
                | I::JmpIf { .. }
                | I::JmpNot { .. }
                | I::CmpI { .. }
                | I::BinaryI { .. }
                | I::Ref { .. }
                | I::RefLocal { .. }
                | I::ChkRef { .. }
                | I::Deref { .. }
                | I::CloneTyped { .. }
                | I::DropTyped { .. }
                | I::TextExtended { .. }
                | I::Concat { .. }
                | I::DebugPrint { .. }
                | I::SetCallWitness { .. } => {}
                I::CallM { .. } if s.plain_method => {}
                _ => return None,
            }
            // Every handler was independently checked to drop and rethrow.
            if !s.handler
                && let Some(to) = s.target
            {
                pending.push(to);
            }
            if s.fallthrough {
                pending.push(i + 1);
            }
        }
        // Neither a stale owner nor a scratch slot can be read after
        // destruction. No implicit call operand is permitted on this tail.
        let mut i = drop? + 1;
        let resume = body.steps.get(i)?.pc as u32;
        loop {
            let s = body.steps.get(i)?;
            let mut pc = s.pc;
            if s.reads.iter().flatten().any(|&r| self.contains(r))
                || s.writes.is_some_and(|r| self.contains(r))
            {
                return None;
            }
            match decode_instruction(body.wire, &mut pc).ok()? {
                I::Ret { .. } | I::RetV => return Some(resume),
                I::Nop | I::TryEnd | I::DropTyped { .. } | I::Mov { .. } | I::LoadUnit { .. } => {
                    i += 1
                }
                I::Jmp { .. } if s.target? > i => i = s.target?,
                _ => return None,
            }
        }
    }
}
