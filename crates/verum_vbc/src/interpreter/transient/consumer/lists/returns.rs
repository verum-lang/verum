//! A fresh array crosses exactly one direct return. Keep the proof about
//! wire operands separate from the grants for a particular pair of frames.
use super::{
    Body, FunctionId, I, InterpreterState, Maybe, Reg, TypeRef, VbcModule, borrowed,
    decode_instruction, direct_calls,
};

pub(in crate::interpreter) struct ReturnPlan {
    // Only an independent producer binding has a proved, restricted set
    // of uses. The caller's binding lives in a different register window.
    pub producer_local: Maybe<Reg>,
    pub binding: Reg,
    pub after_ret: u32,
    pub after_cleanup: Maybe<u32>,
    pub length: usize,
    producer_calls: [u16; 16],
    caller_calls: [u16; 48],
}

impl ReturnPlan {
    pub fn permitted(
        &self,
        state: &InterpreterState,
        caller: FunctionId,
        producer: FunctionId,
    ) -> bool {
        let allowed = |id, sites: &[u16]| {
            sites
                .iter()
                .copied()
                .take_while(|&pc| pc != 0)
                .all(|pc| direct_calls::Sites::reads_only_arguments(state, id, pc))
        };
        allowed(caller, &self.caller_calls) && allowed(producer, &self.producer_calls)
    }

    pub fn prove(
        module: &VbcModule,
        producer: FunctionId,
        root: Reg,
        after_new: u32,
        caller: FunctionId,
        resume: u32,
        output: Reg,
    ) -> Maybe<Self> {
        let f = module.get_function(producer)?;
        let ty = &f.return_type;
        let TypeRef::Array { element, length } = ty else {
            return None;
        };
        if !(1..=1024).contains(length)
            || !matches!(element.as_ref(), TypeRef::Concrete(id) if id.is_numeric())
            || f.semantic_return.as_ref().is_some_and(|decl| decl != ty)
            || usize::from(root.0) < f.params.len()
            || !matches!(
                crate::drop_plan::build(module, ty).ok()?,
                crate::drop_plan::DropPlan::Ignore
            )
        {
            return None;
        }
        let make = Body::read(module, f)?;
        let (after_ret, producer_local) = produced(&make, root, after_new, ty)?;
        let parent = module.get_function(caller)?;
        let consume = Body::read(module, parent)?;
        let start = consume.index(resume as usize)?;
        let call = consume.steps.get(start.checked_sub(1)?)?;
        let mut pc = call.pc;
        let I::Call { dst, func_id, .. } = decode_instruction(consume.wire, &mut pc).ok()? else {
            return None;
        };
        if output != dst
            || pc != resume as usize
            || module
                .resolve_band_id(func_id)
                .unwrap_or(FunctionId(func_id))
                != producer
        {
            return None;
        }
        let I::Mov { dst: binding, src } = decode_instruction(consume.wire, &mut pc).ok()? else {
            return None;
        };
        if src != output
            || binding == output
            || usize::from(binding.0.min(output.0)) < parent.params.len()
        {
            return None;
        }
        let mut drop_seen = false;
        for step in &consume.steps {
            // Every visit to this binding must follow its own successful
            // return. Re-entering the Mov can rebind a dropped array.
            if step.target == Some(start) {
                return None;
            }
            // Even an earlier reference can still point into the reused slot.
            for slot in [output, binding] {
                if step.borrow == Some(slot) || step.receiver == Some(slot) {
                    return None;
                }
            }
        }
        // Only the first matching DropTyped ends this binding. A slot may
        // then be reused for a completely different value. Seed handler
        // entries too: an exceptional reader must never gain permission.
        consume.walk(start + 1, None, |step| {
            if !step.operand(binding) && step.writes != Some(binding) {
                return Some(true);
            }
            let mut at = step.pc;
            match decode_instruction(consume.wire, &mut at).ok()? {
                I::GetE { arr, idx, dst } if arr == binding && idx != binding && dst != binding => {
                    Some(true)
                }
                I::LoadUnit { dst } if dst == binding => Some(false),
                I::DropTyped { src, type_ref } if src == binding && type_ref == *ty => {
                    drop_seen = true;
                    Some(false)
                }
                _ => None,
            }
        })?;
        // First store after the initial Mov ends the temporary's lifetime.
        // On an exception the dynamic grant is always revoked before re-entry.
        consume.walk_edges(start, false, None, |step| {
            if step.operand(output) && step.pc != resume as usize {
                return None;
            }
            Some(step.writes != Some(output))
        })?;
        drop_seen.then_some(Self {
            producer_local,
            binding,
            after_ret,
            after_cleanup: consume.terminal_cleanup(output),
            length: *length as usize,
            producer_calls: borrowed::calls(&make, false)?,
            caller_calls: caller_history(&consume, start)?,
        })
    }
}

// Require the ordinary ABI at every direct site which can precede this
// return. A later cache miss revokes the caller's live grants *before*
// implicit operands can be inspected. Follow actual reverse edges: a
// backward jump in an out-of-line prologue need not be a loop.
fn caller_history(body: &Body<'_>, start: usize) -> Maybe<[u16; 48]> {
    let calls = borrowed::calls::<48>(body, true)?;
    let mut heads = vec![None; body.steps.len()];
    let mut links = vec![None; body.steps.len()];
    for (i, step) in body.steps.iter().enumerate() {
        if let Some(target) = step.target {
            links[i] = heads[target].replace(i);
        }
    }
    let mut seen = vec![false; body.steps.len()];
    let mut pending = verum_common::List::from(vec![start]);
    seen[start] = true;
    while let Some(i) = pending.pop() {
        let mut enqueue = |from: usize| {
            if !seen[from] {
                seen[from] = true;
                pending.push(from);
            }
        };
        if i > 0 && body.steps[i - 1].fallthrough {
            enqueue(i - 1);
        }
        let mut edge = heads[i];
        while let Some(from) = edge {
            // An exceptional predecessor can be any faulting instruction.
            if body.steps[from].handler {
                return Some(calls);
            }
            enqueue(from);
            edge = links[from];
        }
    }
    let mut history = [0; 48];
    let mut next = history.iter_mut();
    for pc in calls.into_iter().take_while(|pc| *pc != 0) {
        if seen[body.index(usize::from(pc) - 1)?] {
            *next.next()? = pc;
        }
    }
    Some(history)
}

// Only the original list, one optional local binding and a terminal move
// to the result may name the owner. A scratch register used earlier in the
// computation may serve as the final output, but no outstanding loan may
// read that slot and no operation may consume it before the return.
fn produced(body: &Body<'_>, root: Reg, after_new: u32, ty: &TypeRef) -> Maybe<(u32, Maybe<Reg>)> {
    let mut returned = None;
    let mut binding = None;
    let mut new_seen = false;
    for step in &body.steps {
        let mut pc = step.pc;
        let op = decode_instruction(body.wire, &mut pc).ok()?;
        if let I::Ret { value } = op
            && returned.replace((value, pc)).is_some()
        {
            return None;
        }
        if step.writes != Some(root) && !step.operand(root) {
            continue;
        }
        match op {
            I::NewList { dst, .. } if dst == root && pc == after_new as usize => new_seen = true,
            I::ListPush { list, val } if list == root && val != root => {}
            I::Mov { src, dst } if src == root && dst != root && binding.is_none() => {
                binding = Some(dst)
            }
            _ => return None,
        }
    }
    let (out, after_ret) = returned?;
    let local = binding?;
    if !new_seen || out == root {
        return None;
    }
    let mut moved = None;
    for (i, step) in body.steps.iter().enumerate() {
        if step.receiver == Some(out) || step.borrow == Some(out) {
            return None;
        }
        if step.writes != Some(local) && !step.operand(local) {
            continue;
        }
        let mut pc = step.pc;
        match decode_instruction(body.wire, &mut pc).ok()? {
            I::Mov { src, dst }
                if dst == out
                    && src == (if local == out { root } else { local })
                    && moved.is_none() =>
            {
                moved = Some(i)
            }
            _ if local == out => {}
            I::Mov { src, dst } if dst == local && src == root => {}
            I::GetE { arr, idx, dst } if arr == local && idx != local && dst != local => {}
            I::SetE { arr, idx, value } if arr == local && idx != local && value != local => {}
            I::DropTyped { src, type_ref } if src == local && type_ref == *ty => {}
            _ => return None,
        }
    }
    body.walk_edges(moved? + 1, false, None, |step| {
        let mut pc = step.pc;
        match decode_instruction(body.wire, &mut pc).ok()? {
            I::TryEnd | I::Jmp { offset: 0.. } => Some(true),
            I::Ret { value } if value == out => Some(false),
            _ => None,
        }
    })?;
    Some((after_ret.try_into().ok()?, (local != out).then_some(local)))
}
