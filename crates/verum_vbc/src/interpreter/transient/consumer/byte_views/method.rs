//! A descriptor lent to a method remains owned by the caller. The selector
//! alone says nothing about publication, even when the method returns Unit.
//! Prove the *selected* frame on entry. No admission on an intercept, an
//! implicit argument, a call out, an escaping store or an exceptional exit.
use super::super::{Function, FunctionId, I, Reg, VbcModule, decode_instruction, decode_reg};
use super::{Maybe, Transfer, WIDTH};
use crate::instruction::{ArithSubOpcode, CbgrSubOpcode, RegRange};

pub(super) struct Loan {
    pub end: u16,
    pub argument: Reg,
    pub receiver: Reg,
    pub destination: Reg,
    // Only for this immutable image. A polymorphic site must reprove a
    // different target. A failure never inherits the previous grant.
    pub proven: Maybe<(FunctionId, u16)>,
}

impl Loan {
    pub(super) fn window(
        &mut self,
        m: &VbcModule,
        target: FunctionId,
        pc: u32,
        receiver: Reg,
        args: RegRange,
        dst: Reg,
    ) -> Maybe<u16> {
        if pc != u32::from(self.end)
            || args.count != 1
            || args.start != self.argument
            || receiver != self.receiver
            || dst != self.destination
        {
            return None;
        }
        if let Some((id, n)) = self.proven
            && id == target
        {
            return Some(n);
        }
        let n = prove(m, target)?;
        self.proven = Some((target, n));
        Some(n)
    }
}

// Restrict the lender to straight-line, closed operands. This is an
// obligation on the reachable call, not a promise by the source signature.
pub(super) fn lender(f: &Function, ops: &[(Transfer, u16)]) -> bool {
    let mut calls = 0;
    for (op, _) in ops {
        match op {
            Transfer::Method => calls += 1,
            Transfer::Bytes
            | Transfer::Copy
            | Transfer::Constant(_)
            | Transfer::Index
            | Transfer::DropView
            | Transfer::DropInt
            | Transfer::Arithmetic
            | Transfer::Comparison
            | Transfer::Return
            | Transfer::ReturnUnit => {}
            _ => return false,
        }
    }
    calls == 1 && !f.is_generator && f.closure_capture_count.is_none() && f.contexts.is_empty()
}

#[derive(Clone, Copy, PartialEq)]
enum Slot {
    Unknown,
    Receiver,
    View,
    Field,
    Word,
}

// Fields may supply a machine word only after the consuming operation has
// checked their representation. Only the resulting numbers can be stored.
// Load/copy order, field indices, destinations and count of folds are free.
fn prove(m: &VbcModule, target: FunctionId) -> Maybe<u16> {
    let f = m.get_function(target)?;
    if f.id != target
        || f.params.len() != 2
        || f.is_generator
        || f.closure_capture_count.is_some()
        || !f.contexts.is_empty()
        || f.requires_intrinsic_implementation()
        || !(2..=WIDTH).contains(&(f.register_count as usize))
        || !(1..=512).contains(&f.bytecode_length)
    {
        return None;
    }
    let start = f.bytecode_offset as usize;
    let wire = m
        .bytecode
        .get(start..start.checked_add(f.bytecode_length as usize)?)?;
    let mut slots = [Slot::Unknown; WIDTH];
    let slots = &mut slots[..f.register_count as usize];
    slots[0] = Slot::Receiver;
    slots[1] = Slot::View;
    let mut pc = 0;
    let mut consumed = false;
    for _ in 0..64 {
        let read = |r: Reg| slots.get(r.0 as usize).copied();
        let (dst, fact) = match decode_instruction(wire, &mut pc).ok()? {
            I::Mov { dst, src } => (dst, read(src)?),
            I::LoadI { dst, .. } => (dst, Slot::Word),
            I::GetF { dst, obj, .. } if read(obj)? == Slot::Receiver => (dst, Slot::Field),
            I::ArithExtended { sub_op, operands }
                if sub_op == ArithSubOpcode::FxHashBytes as u8 =>
            {
                let mut cursor = 0;
                let dst = decode_reg(&operands, &mut cursor).ok()?;
                let seed = decode_reg(&operands, &mut cursor).ok()?;
                let bytes = decode_reg(&operands, &mut cursor).ok()?;
                if cursor != operands.len()
                    || !matches!(read(seed)?, Slot::Field | Slot::Word)
                    || read(bytes)? != Slot::View
                {
                    return None;
                }
                consumed = true;
                (dst, Slot::Word)
            }
            I::CbgrExtended { sub_op, operands } if sub_op == CbgrSubOpcode::SliceLen as u8 => {
                let mut cursor = 0;
                let dst = decode_reg(&operands, &mut cursor).ok()?;
                let src = decode_reg(&operands, &mut cursor).ok()?;
                if cursor != operands.len() || read(src)? != Slot::View {
                    return None;
                }
                consumed = true;
                (dst, Slot::Word)
            }
            I::SetF { obj, value, .. }
                if read(obj)? == Slot::Receiver && read(value)? == Slot::Word =>
            {
                continue;
            }
            I::RetV if consumed && pc == wire.len() => return Some(f.register_count),
            _ => return None,
        };
        *slots.get_mut(dst.0 as usize)? = fact;
    }
    None
}
