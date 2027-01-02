//! Bounded proofs over the selected wire bodies. None of the proof inputs
//! are method names, nominal return types or application identifiers.
use super::{FunctionId, Maybe, Reg};
use crate::{
    TypeId, TypeRef,
    bytecode::decode_instruction,
    instruction::{Instruction as I, MemSubOpcode, RegRange, SystemSubOpcode},
    module::VbcModule,
};
use verum_common::List;

const WIDTH: usize = 64;

#[cfg(test)]
#[path = "../../../../../../../../tests/interpreter/temporary_text.rs"]
mod tests;

fn wire(m: &VbcModule, id: FunctionId) -> Maybe<&[u8]> {
    let f = m.get_function(id)?;
    if id != f.id
        || f.is_generator
        || f.closure_capture_count.is_some()
        || !f.contexts.is_empty()
        || !(1..=4096).contains(&f.bytecode_length)
    {
        return None;
    }
    let start = f.bytecode_offset as usize;
    m.bytecode
        .get(start..start.checked_add(f.bytecode_length as usize)?)
}

fn includes(args: RegRange, reg: Reg) -> bool {
    reg.0
        .checked_sub(args.start.0)
        .is_some_and(|i| i < u16::from(args.count))
}

#[derive(Clone, Copy)]
pub(super) struct Site {
    pub variant: Reg,
    pub owner: Reg,
    pub output: Reg,
    pub extract: u32,
    pub observe: u32,
    pub overwrite: u32,
    pub call: bool,
}

// A live register scan cannot see a reference hidden earlier in a field.
// Trace the only admissible prefix from the original entry. Constructor
// setup may jump over cleanup blocks. Do not speculate across a branch,
// handler, earlier borrow or unknown publication. The runtime also requires
// the original closed entry and an unborrowed, uninitialised owner slot.
fn untouched(body: &[u8], resume: u32, owner: Reg) -> Maybe<()> {
    let mut pc = 0;
    for _ in 0..64 {
        let op = decode_instruction(body, &mut pc).ok()?;
        if pc == resume as usize {
            return matches!(op, I::Call { args, .. } if !includes(args, owner)).then_some(());
        }
        match op {
            I::TryBegin { .. } | I::Nop => {}
            I::Jmp { offset } => pc = pc.checked_add_signed(offset as isize)?,
            I::LoadK { dst, .. } | I::LoadI { dst, .. } | I::LoadUnit { dst } if dst != owner => {}
            I::Ref { dst, src } | I::Mov { dst, src } if dst != owner && src != owner => {}
            I::CallM {
                dst,
                receiver,
                args,
                ..
            } if dst != owner && receiver != owner && !includes(args, owner) => {}
            _ => return None,
        }
    }
    None
}

// The producer issued a fresh variant at the current PC. Require an
// uninterrupted handoff to a consuming projection, followed by a loan
// and an overwrite of its slot. A throw may skip the overwrite, so this
// only designates a site. The actual successful store must still be seen.
pub(super) fn caller(m: &VbcModule, id: FunctionId, resume: u32) -> Maybe<Site> {
    let body = wire(m, id)?;
    let mut pc = 0;
    let mut next = || {
        let op = decode_instruction(body, &mut pc).ok()?;
        Some((op, pc as u32))
    };
    let variant = loop {
        let (op, end) = next()?;
        if end == resume {
            let I::Call { dst, .. } = op else { return None };
            break dst;
        }
        if end > resume {
            return None;
        }
    };
    let (owner, extract) = loop {
        match next()? {
            (I::SetCallWitness { .. }, _) => {}
            (
                I::CallM {
                    dst,
                    receiver,
                    args,
                    ..
                },
                end,
            ) if receiver == variant && dst != variant && args.count == 0 => break (dst, end),
            _ => return None,
        }
    };
    untouched(body, resume, owner)?;
    let mut reset = false;
    let (output, observe) = loop {
        match next()? {
            (I::LoadK { dst, .. } | I::LoadI { dst, .. } | I::LoadUnit { dst }, _)
                if dst != owner =>
            {
                reset |= dst == variant;
            }
            (I::Mov { dst, src } | I::Ref { dst, src }, _)
                if dst != owner && src != owner && (src != variant || reset) => {}
            (
                I::CallM {
                    dst,
                    receiver,
                    args,
                    ..
                },
                end,
            ) if receiver == owner
                && dst != owner
                && args.count == 1
                && reset
                && !includes(args, owner) =>
            {
                break (dst, end);
            }
            _ => return None,
        }
    };
    let (overwrite, call) = loop {
        let (op, end) = next()?;
        match op {
            I::Mov { dst, src } if src != owner && dst != owner => {}
            I::CallG { dst, args, .. } if dst == owner && args.count == 0 => break (end, true),
            I::NewList { dst, .. } if dst == owner => break (end, false),
            _ => return None,
        }
    };
    Some(Site {
        variant,
        owner,
        output,
        extract,
        observe,
        overwrite,
        call,
    })
}

// Follow only branches decided by the fresh tag and unconditional jumps.
// The caller must still verify the actual normal return, moved value and
// retirement of the original variant. Exceptions destroy the whole loan.
pub(super) fn projection(m: &VbcModule, id: FunctionId) -> Maybe<u32> {
    #[derive(PartialEq, Clone, Copy)]
    enum Fact {
        Unknown,
        Tag(bool),
        Text,
        Unit,
    }
    let body = wire(m, id)?;
    let f = m.get_function(id)?;
    if f.params.len() != 1 || f.register_count as usize > WIDTH {
        return None;
    }
    let mut regs = [Fact::Unknown; WIDTH];
    let mut pc = 0;
    let (mut moved, mut cleared, mut dropped) = (false, false, false);
    for _ in 0..64 {
        let op = decode_instruction(body, &mut pc).ok()?;
        let at = |r: Reg| regs.get(r.0 as usize).copied();
        let (r, val) = match op {
            I::TryBegin { .. } | I::TryEnd | I::Nop => continue,
            I::IsVar {
                dst,
                value: Reg(0),
                tag,
            } if !dropped => (dst, Fact::Tag(tag == 0)),
            I::JmpNot { cond, offset } | I::JmpIf { cond, offset } => {
                let Fact::Tag(test) = at(cond)? else {
                    return None;
                };
                if test == matches!(op, I::JmpIf { .. }) {
                    pc = pc.checked_add_signed(offset as isize)?;
                }
                continue;
            }
            I::Jmp { offset } => {
                pc = pc.checked_add_signed(offset as isize)?;
                continue;
            }
            I::GetVariantData {
                dst,
                variant: Reg(0),
                field: 0,
            } if !moved => {
                moved = true;
                (dst, Fact::Text)
            }
            I::Mov { dst, src } if src != Reg(0) => (dst, at(src)?),
            I::LoadUnit { dst } => (dst, Fact::Unit),
            I::SetVariantData {
                variant: Reg(0),
                field: 0,
                value,
            } if moved && !cleared && at(value)? == Fact::Unit => {
                cleared = true;
                continue;
            }
            I::DropTyped {
                src: Reg(0),
                type_ref:
                    TypeRef::Instantiated {
                        base: TypeId::RESULT,
                        ..
                    },
            } if cleared && !dropped => {
                dropped = true;
                continue;
            }
            I::Ret { value } if dropped && at(value)? == Fact::Text => return Some(pc as u32),
            _ => return None,
        };
        if r == Reg(0) {
            return None;
        }
        *regs.get_mut(r.0 as usize)? = val;
    }
    None
}

// Taint follows a register reference and the raw address obtained from it
// even through conversion to a machine integer. Check all reachable paths
// of each short leaf, including both sides of a size guard. Edges are
// forward-only and joins union the set of possible source aliases.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Role {
    Copy,
    Getter,
    Offset,
    Span,
}

pub(super) fn raw(m: &VbcModule, id: FunctionId, role: Role) -> Maybe<()> {
    let body = wire(m, id)?;
    let f = m.get_function(id)?;
    let arity = match role {
        Role::Copy => 5,
        Role::Getter => 1,
        Role::Offset => 2,
        Role::Span => 3,
    };
    if f.params.len() != arity || f.register_count as usize > WIDTH || body.len() > 384 {
        return None;
    }
    if role == Role::Getter {
        // Returning the original &Text would also return a tainted value,
        // but must never be mistaken for a field projection.
        let mut pc = 0;
        let I::GetF {
            obj: Reg(0),
            field_idx: 0,
            dst,
        } = decode_instruction(body, &mut pc).ok()?
        else {
            return None;
        };
        if dst == Reg(0) {
            return None;
        }
        let mut slot = dst;
        for _ in 0..8 {
            match decode_instruction(body, &mut pc).ok()? {
                I::Mov { dst, src } if src == slot && dst != Reg(0) => slot = dst,
                I::Ret { value } if value == slot && pc == body.len() => return Some(()),
                _ => return None,
            }
        }
        return None;
    }
    let mut ops = List::new();
    let mut pc = 0;
    while pc < body.len() {
        if ops.len() >= 48 {
            return None;
        }
        let at = pc;
        let op = decode_instruction(body, &mut pc).ok()?;
        ops.push((at, pc, op));
    }
    let mut masks = [None; 49];
    masks[0] = Some(match role {
        Role::Copy => 4u64,
        Role::Getter | Role::Offset => 1,
        Role::Span => 2,
    });
    let mut returned = false;
    for (i, (_, end, op)) in ops.iter().enumerate() {
        let Some(mut mask) = masks[i] else { continue };
        let tainted = |r: Reg| r.0 >= 64 || mask & (1u64 << r.0) != 0;
        let mut write = None;
        match *op {
            I::LoadI { dst, .. } | I::LoadUnit { dst } | I::TypeLayout { dst, .. } => {
                write = Some((dst, false))
            }
            I::Mov { dst, src } => write = Some((dst, tainted(src))),
            I::DropTyped {
                src,
                type_ref: TypeRef::Concrete(TypeId::INT),
            } if !tainted(src) => {}
            I::BinaryI { dst, a, b, .. } | I::CmpI { dst, a, b, .. }
                if !tainted(a) && !tainted(b) =>
            {
                write = Some((dst, false))
            }
            I::CvtToI { dst, src } if role == Role::Copy => write = Some((dst, tainted(src))),
            I::CallM {
                dst,
                receiver: Reg(2),
                args,
                ..
            } if role == Role::Copy && args.count == 0 => write = Some((dst, true)),
            I::CallG { dst, args, .. }
                if role == Role::Copy
                    && args.count == 2
                    && !tainted(Reg(args.start.0.checked_add(1)?)) =>
            {
                write = Some((dst, tainted(args.start)))
            }
            I::Call { dst, args, .. }
                if role == Role::Copy
                    && args.count == 3
                    && !tainted(args.start)
                    && !tainted(Reg(args.start.0.checked_add(2)?)) =>
            {
                write = Some((dst, false))
            }
            I::MemExtended {
                sub_op,
                ref operands,
            } if role == Role::Offset && sub_op == MemSubOpcode::PtrAddT as u8 => {
                let [dst, src, index, _stride] = operands.as_slice() else {
                    return None;
                };
                if tainted(Reg((*index).into())) {
                    return None;
                }
                write = Some((Reg((*dst).into()), tainted(Reg((*src).into()))));
            }
            I::FfiExtended {
                sub_op,
                ref operands,
            } if role == Role::Span
                && sub_op == SystemSubOpcode::CMemcpy as u8
                && operands.as_slice() == [0, 1, 2]
                && !tainted(Reg(0))
                && !tainted(Reg(2)) => {}
            I::Jmp { offset } | I::JmpNot { offset, .. } | I::JmpIf { offset, .. }
                if offset >= 0 =>
            {
                if matches!(*op,I::JmpNot{cond,..}|I::JmpIf{cond,..} if tainted(cond)) {
                    return None;
                }
                let target = end.checked_add(offset as usize)?;
                let j = ops.binary_search_by_key(&target, |op| op.0).ok()?;
                masks[j] = Some(masks[j].unwrap_or(0) | mask);
                if matches!(op, I::Jmp { .. }) {
                    continue;
                }
            }
            I::Ret { value } if tainted(value) == (role == Role::Offset) => {
                returned = true;
                continue;
            }
            _ => return None,
        }
        if let Some((reg, alias)) = write {
            let bit = 1u64.checked_shl(reg.0.into())?;
            mask = if alias { mask | bit } else { mask & !bit };
        }
        masks[i + 1] = Some(masks[i + 1].unwrap_or(0) | mask);
    }
    (returned && masks[ops.len()].is_none()).then_some(())
}
