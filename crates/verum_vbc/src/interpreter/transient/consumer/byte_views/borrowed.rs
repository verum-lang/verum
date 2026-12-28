//! Interprocedural read-only borrowing. The producer is at entry so the
//! dynamic guards on its argument slots precede all control flow. Only
//! a proven reader may receive a copy. No direct call sees
//! the address of a local, even via a branch or handler.
use super::super::{Function, FunctionId, I, Step, VbcModule, decode_instruction, decode_reg};
use super::{Maybe, Transfer, ViewPlan, WIDTH};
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
    plan.arguments = Some(input);
    Some(())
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
pub(super) fn check_unwind(steps: &[Step], ops: &[(Transfer, u16)], plan: &ViewPlan) -> Maybe<()> {
    for begin in steps.iter().filter(|s| s.handler) {
        let mut at = begin.target?;
        loop {
            match ops.get(at)?.0 {
                Transfer::Rethrow => break,
                Transfer::DropText | Transfer::DropInt
                    if !plan.slots.contains(&steps[at].reads[0]?) =>
                {
                    at += 1
                }
                _ => return None,
            }
        }
    }
    Some(())
}
