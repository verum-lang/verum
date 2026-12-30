//! Interprocedural read-only borrowing. The producer is at entry so the
//! dynamic guards on its argument slots precede all control flow. Only
//! a proven reader may receive a copy. No direct call sees
//! the address of a local, even via a branch or handler.
use super::super::{Function, FunctionId, I, Step, VbcModule, decode_instruction, decode_reg};
use super::{Fact, Maybe, Row, Transfer, ViewPlan, WIDTH};
use crate::instruction::CbgrSubOpcode;
use crate::interpreter::dispatch_table::handlers::wrapper_name_matches;

pub(super) fn verify(
    f: &Function,
    steps: &[Step],
    ops: &[(Transfer, u16)],
    plan: &mut ViewPlan,
) -> Maybe<()> {
    let first = steps.first()?;
    let input = first.reads[0]?;
    if !matches!(ops[0].0, Transfer::Bytes)
        || plan.producers.len() != 1
        || input.0 as usize >= f.params.len()
        || f.closure_capture_count.is_some()
        || !f.contexts.is_empty()
        || !ops
            .iter()
            .any(|(op, _)| matches!(op, Transfer::Generic(_) | Transfer::Direct(_)))
        || steps.iter().any(|step| {
            step.target == Some(0)
                || step
                    .writes
                    .is_some_and(|dst| (dst.0 as usize) < f.params.len())
        })
    {
        return None;
    }
    // A length loan reads no index supplied by the caller. Keep every
    // parameter opaque. Prove the exact identities at every exit, without
    // deriving any scalar facts from the other arguments. The consumer may
    // make unrelated calls, but only on their confirmed explicit operands.
    plan.length_only = !f.is_generator
        && ops.iter().any(|(op, _)| matches!(op, Transfer::Generic(_)))
        && steps
            .iter()
            .zip(ops)
            .enumerate()
            .all(|(i, (step, (op, _)))| {
                !step.handler
                    && step.target.is_none_or(|next| next > i)
                    && matches!(
                        op,
                        Transfer::Bytes
                            | Transfer::Copy
                            | Transfer::Constant(_)
                            | Transfer::DropInt
                            | Transfer::Arithmetic
                            | Transfer::Comparison
                            | Transfer::Method
                            | Transfer::Generic(_)
                            | Transfer::Direct(_)
                            | Transfer::CloneInt
                            | Transfer::Disjoint
                            | Transfer::Jump
                            | Transfer::Branch
                            | Transfer::ReturnUnit
                    )
            });
    if !plan.length_only {
        plan.arguments = Some(input);
    }
    Some(())
}

/// Every descriptor use is either another local copy or a single argument
/// subjected to the complete length proof by the shared transfer function.
/// A cleared copy remains reserved, including on the cold side of a branch.
pub(super) fn disjoint(m: &VbcModule, step: &Step, op: Transfer, row: &Row) -> Maybe<()> {
    let mut loan = false;
    for (i, fact) in row.iter().enumerate() {
        if fact.owned() && step.operand(crate::instruction::Reg(i as u16)) {
            if !matches!(fact, Fact::View(_))
                || !matches!(op, Transfer::Copy | Transfer::Generic(_))
            {
                return None;
            }
            loan = true;
        }
    }
    match op {
        Transfer::Method if !step.plain_method => None,
        Transfer::Generic(target) if !loan => {
            // Unlike ordinary Call, CallG has no transient miss callback.
            // Exclude wrappers and possible intercepts at proof construction.
            let id = m.resolve_band_id(target).unwrap_or(FunctionId(target));
            let f = m.get_function(id)?;
            (f.id == id
                && f.bytecode_length != 0
                && !f.is_generator
                && f.closure_capture_count.is_none()
                && f.contexts.is_empty()
                && f.params.len() == usize::from(step.args?.count)
                && !f.requires_intrinsic_implementation()
                && !wrapper_name_matches(m.strings.get(f.name)?))
            .then_some(())
        }
        _ => Some(()),
    }
}

// Summarize a chain from its one argument to a mandatory SliceLen. No
// recursive descent or names as evidence. Every intermediate return value
// is precisely the numeric projection. Dispatch must select the body.
pub(super) fn length(module: &VbcModule, mut id: u32, remaining: u8) -> Maybe<u16> {
    let mut window = 0u16;
    for _ in 0..remaining {
        let id_now = module.resolve_band_id(id).unwrap_or(FunctionId(id));
        let f = module.get_function(id_now)?;
        let count = usize::from(f.register_count);
        if f.id != id_now
            || count > WIDTH
            || f.params.len() != 1
            || count < 1
            || f.is_generator
            || f.closure_capture_count.is_some()
            || !f.contexts.is_empty()
            || f.requires_intrinsic_implementation()
            || wrapper_name_matches(module.strings.get(f.name)?)
            || !(1..=128).contains(&f.bytecode_length)
        {
            return None;
        }
        window = window.checked_add(f.register_count)?;
        let offset = f.bytecode_offset as usize;
        let wire = module
            .bytecode
            .get(offset..offset.checked_add(f.bytecode_length as usize)?)?;
        let mut pc = 0;
        let mut projected = false;
        let mut child = None;
        let mut slots = [false; WIDTH];
        let slots = &mut slots[..count];
        slots[0] = true;
        loop {
            let op = decode_instruction(wire, &mut pc).ok()?;
            let (dst, src) = match op {
                I::Mov { dst, src } => {
                    let copy = *slots.get(src.0 as usize)?;
                    *slots.get_mut(dst.0 as usize)? = copy;
                    continue;
                }
                I::CbgrExtended { sub_op, operands } if sub_op == CbgrSubOpcode::SliceLen as u8 => {
                    let mut cursor = 0;
                    let dst = decode_reg(&operands, &mut cursor).ok()?;
                    let src = decode_reg(&operands, &mut cursor).ok()?;
                    if cursor != operands.len() {
                        return None;
                    }
                    (dst, src)
                }
                I::CallG {
                    dst, func_id, args, ..
                } if args.count == 1 => {
                    child = Some(func_id);
                    (dst, args.start)
                }
                I::Ret { value }
                    if projected && pc == wire.len() && *slots.get(value.0 as usize)? =>
                {
                    match child {
                        None => return Some(window),
                        Some(next) => {
                            id = next;
                            break;
                        }
                    }
                }
                _ => return None,
            };
            if projected || !*slots.get(src.0 as usize)? {
                return None;
            }
            projected = true;
            slots.fill(false);
            *slots.get_mut(dst.0 as usize)? = true;
        }
    }
    None
}

// TryBegin records the handler entry, not the full abstract state at each
// exceptional edge. In particular copies created after TryBegin are absent
// from its row. Allow only bounded, non-observing cleanup ending in rethrow,
// checked against the union of view slots across the entire function.
pub(super) fn unwind_slots(steps: &[Step], ops: &[(Transfer, u16)], closed: bool) -> Maybe<u64> {
    let mut mask = 0;
    for begin in steps.iter().filter(|s| s.handler) {
        let mut at = begin.target?;
        loop {
            match ops.get(at)?.0 {
                Transfer::Rethrow => break,
                Transfer::DropInt => {}
                Transfer::DropText if !closed => {}
                Transfer::DropAggregate(_) if closed => {}
                _ => return None,
            }
            mask |= 1u64 << steps[at].reads[0]?.0;
            at += 1;
        }
    }
    Some(mask)
}
