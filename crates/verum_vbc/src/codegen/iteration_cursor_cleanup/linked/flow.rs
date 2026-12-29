//! Re-establish the local allocator's negative facts over the whole
//! relocated caller. Reject any unknown operation, even if unreachable.
use super::{CursorSite, FunctionId, I, StringId, VbcModule};
use crate::{
    instruction::Reg,
    iteration_step::flow::{Step, Vocabulary},
    module::FunctionDescriptor,
};
use verum_common::{List, Maybe};

pub(super) fn private(
    module: &VbcModule,
    caller: &FunctionDescriptor,
    site: &CursorSite,
    handler: usize,
) -> Maybe<()> {
    let code = caller.instructions.as_deref()?;
    let entry = site.entry;
    let [I::Call { dst: root, .. }, I::Mov { dst: stage, src }, ..] = code.get(site.start..)?
    else {
        return None;
    };
    let owner = site.owner;
    let slots = [*root, *stage, owner];
    if src != root
        || root == stage
        || slots
            .iter()
            .any(|r| r.0 == 0 || usize::from(r.0) < caller.params.len())
    {
        return None;
    }
    let normal = handler.checked_sub(3)?;
    if normal <= entry + 2
        || !matches!(code.get(normal - 1), Some(I::Jmp { offset })
        if (normal - 1).checked_add_signed(*offset as isize) == Some(entry + 1))
    {
        return None;
    }

    let mut steps = List::with_capacity(code.len());
    for (pc, op) in code.iter().enumerate() {
        // The selected prefix consumes no value operand. The following
        // CallM is not a separate legal target. IR deltas are relative to
        // the current ordinal, not the byte after the encoded instruction.
        let op = if pc == entry + 1 { &I::Nop } else { op };
        let step = Step::decode(pc, pc, op, caller.register_count, Vocabulary::LastUse)?;
        // invalid_witness consults the instruction preceding each target.
        // Imported branch ordinals have not yet been validated by the VM.
        if step.target.is_some_and(|t| t >= code.len())
            || step.borrow.is_some_and(|r| slots.contains(&r))
            || (pc != entry + 2 && step.receiver.is_some_and(|r| slots.contains(&r)))
            || (pc + 3 != entry && step.writes == Some(*stage))
            || (pc + 2 != entry && step.reads_explicitly(*stage))
        {
            return None;
        }
        if pc < handler + 2 {
            if (pc + 1 != entry && step.writes == Some(owner))
                || (pc != entry + 2
                    && pc != normal
                    && pc != handler
                    && step.reads_explicitly(owner))
            {
                return None;
            }
        }
        if step.args.is_some() && ![site.start, entry - 2, entry + 2].contains(&pc) {
            side_call(module, code, pc, &slots)?;
        }
        steps.push(step);
    }
    if Step::invalid_witness(&steps).is_some() {
        return None;
    }
    boundaries(code, &steps, &slots, site, handler)?;

    // Only forward edges are admitted after cleanup. A reused owner
    // needs a definite write before any read on every incoming path.
    // Exceptional exits use the independent rethrow-only check below.
    let mut live = List::new();
    live.resize(code.len(), false);
    *live.get_mut(handler + 2)? = true;
    for step in steps.iter().skip(handler + 2) {
        if !live[step.pc] {
            continue;
        }
        if step.reads_explicitly(owner) {
            return None;
        }
        if step.writes == Some(owner) {
            continue;
        }
        if step.fallthrough {
            *live.get_mut(step.pc + 1)? = true;
        }
        if let Some(target) = step.target {
            *live.get_mut(target)? = true;
        }
    }
    Some(())
}

// A sibling call may borrow its receiver and ordinary arguments. Require
// the entire argument tail above the protected slots, an exact declaration
// and no implicit context, capture, suspension or alternative ABI.
fn side_call(module: &VbcModule, code: &[I], pc: usize, slots: &[Reg]) -> Maybe<()> {
    let (target, count, args) = match &code[pc] {
        I::CallM {
            method_id, args, ..
        } => {
            let selector = StringId(*method_id);
            if args.count == 0 {
                return None;
            }
            let target = if let Some(I::SetCallWitness { type_args }) =
                pc.checked_sub(1).and_then(|i| code.get(i))
            {
                let (id, function) = module
                    .witnessed_source_declaration(selector, args.count)
                    .ok()??;
                if type_args.len() != function.type_params.len() {
                    return None;
                }
                id
            } else {
                module.source_instance_method(module.get_string(selector)?, args.count)?
            };
            (target, 1 + usize::from(args.count), args)
        }
        I::Call { func_id, args, .. } | I::CallG { func_id, args, .. } => {
            if module.resolved_function_id(*func_id) != FunctionId(*func_id) {
                return None;
            }
            (FunctionId(*func_id), usize::from(args.count), args)
        }
        _ => return None,
    };
    let f = module.get_function(target)?;
    if f.id != target
        || !f.has_definition()
        || !f.has_source_body
        || f.intrinsic_name.is_some()
        || f.closure_capture_count.is_some()
        || !f.contexts.is_empty()
        || f.is_generator
        || f.params.len() != count
        || usize::from(f.register_count) < count
        || f.source_signature
            .as_ref()
            .is_none_or(|s| s.is_async || s.extern_abi.is_some())
        || (args.count != 0 && slots.iter().any(|r| r.0 >= args.start.0))
    {
        return None;
    }
    Some(())
}

// Require structured try intervals. Only DropTyped* + Rethrow is allowed
// on exceptional edges, with no observation of the temporary result that
// might still hold the cursor when the first step threw before returning.
fn boundaries(
    code: &[I],
    steps: &[Step],
    slots: &[Reg],
    site: &CursorSite,
    handler: usize,
) -> Maybe<()> {
    let mut scopes = List::new();
    let mut stack = List::new();
    let mut forbidden = List::new();
    forbidden.resize(steps.len(), false);
    let mut cleanup_end = 0;
    for (pc, op) in code.iter().enumerate() {
        scopes.push(stack.last().copied());
        if pc < cleanup_end {
            forbidden[pc] = true;
            if pc > 0 && matches!(code[pc - 1], I::TryEnd) {
                // Only fallthrough from the matching TryEnd may take
                // this jump (or return) around its handler.
                if matches!(op, I::Ret { value } if slots[1..].contains(value)) {
                    return None;
                }
                continue;
            }
            if pc + 1 == cleanup_end {
                if !matches!(op, I::RethrowException) {
                    return None;
                }
            } else if !matches!(op, I::DropTyped { src, .. } if pc == handler || !slots.contains(src))
            {
                return None;
            }
            continue;
        }
        match op {
            I::TryBegin { .. } => stack.push(steps[pc].target?),
            I::TryEnd => {
                if stack.pop()? != pc + 2 {
                    return None;
                }
                cleanup_end = match code.get(pc + 1)? {
                    I::Jmp { .. } => steps[pc + 1].target?,
                    I::Ret { .. } | I::RetV if stack.is_empty() => code.len(),
                    _ => return None,
                };
                if cleanup_end <= pc + 2 || cleanup_end > code.len() {
                    return None;
                }
            }
            I::RethrowException | I::Throw { .. } => return None,
            I::Ret { .. } | I::RetV if !stack.is_empty() => return None,
            _ => {}
        }
    }
    if !stack.is_empty() {
        return None;
    }
    for step in steps {
        let Some(target) = step.target else { continue };
        if step.handler {
            continue;
        }
        if *scopes.get(target)? != scopes[step.pc]
            || forbidden[target]
            || target == handler - 2
            || (site.start..=site.entry).contains(&target)
            || target == site.entry + 2
            || (target <= step.pc && !(target == site.entry + 1 && step.pc == handler - 4))
        {
            return None;
        }
    }
    Some(())
}
