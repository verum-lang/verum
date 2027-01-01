//! A fresh array crosses exactly one direct return. Keep the proof about
//! wire operands separate from the grants for a particular pair of frames.
use super::{
    Body, FunctionId, I, InterpreterState, Maybe, ReaderGuard, Reg, TypeRef, VbcModule, borrowed,
    call_guard, decode_instruction, private_calls,
};

use std::cell::OnceCell;

pub(in crate::interpreter) struct ReturnPlan {
    // Only an independent producer binding has a proved, restricted set
    // of uses. The caller's binding lives in a different register window.
    pub producer_local: Maybe<Reg>,
    pub binding: Reg,
    // A conditional copy may keep an earlier allocation across another
    // handoff. The runtime must track its actual identity until overwrite
    // or frame exit, independently of the binding's DropTyped.
    pub reader: Maybe<Reg>,
    pub after_ret: u32,
    pub after_cleanup: Maybe<u32>,
    pub length: usize,
    producer_calls: ReaderGuard,
    caller_calls: ReaderGuard,
}

impl ReturnPlan {
    pub fn permitted(&self, state: &InterpreterState) -> bool {
        use crate::interpreter::transient::verified_return;
        self.caller_calls.permitted_with(state, verified_return)
            && self.producer_calls.permitted_with(state, verified_return)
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
        Self::prove_site(
            module,
            producer,
            Some((root, after_new)),
            caller,
            resume,
            output,
            &OnceCell::new(),
        )
    }

    // One cold OSR scan borrows one immutable image and a fixed caller.
    // Reuse only its validated ArrayOwner body (including decode failure).
    // Every handoff still has its own producer, CFG walks and call guards.
    pub(in crate::interpreter) fn binding_prover(
        module: &VbcModule,
        caller: FunctionId,
    ) -> impl Fn(FunctionId, u32, Reg) -> Maybe<Reg> + '_ {
        let owner = OnceCell::new();
        move |producer, resume, output| {
            if matches!(owner.get(), Some(None)) {
                return None;
            }
            Self::prove_site(module, producer, None, caller, resume, output, &owner)
                .map(|plan| plan.binding)
        }
    }

    // A live allocation supplies its exact constructor. Cold OSR planning
    // has no allocation and therefore needs one unambiguous constructor
    // and coverage of every read of this register across all lifetimes.
    fn prove_site<'a>(
        module: &'a VbcModule,
        producer: FunctionId,
        site: Maybe<(Reg, u32)>,
        caller: FunctionId,
        resume: u32,
        output: Reg,
        owner: &OnceCell<Maybe<Body<'a>>>,
    ) -> Maybe<Self> {
        let f = module.get_function(producer)?;
        let ty = &f.return_type;
        let TypeRef::Array { element, length } = ty else {
            return None;
        };
        if !(1..=1024).contains(length)
            || !matches!(element.as_ref(), TypeRef::Concrete(id) if id.is_numeric())
            || f.semantic_return.as_ref().is_some_and(|decl| decl != ty)
            || site.is_some_and(|(root, _)| usize::from(root.0) < f.params.len())
            || !matches!(
                crate::drop_plan::build(module, ty).ok()?,
                crate::drop_plan::DropPlan::Ignore
            )
        {
            return None;
        }
        let make = Body::read(module, f)?;
        let (root, after_new) = match site {
            Some(site) => site,
            None => {
                let mut new = make.steps.iter().enumerate().filter(|(_, step)| {
                    make.wire[step.pc] == crate::instruction::Opcode::NewList.to_byte()
                });
                let (i, step) = new.next()?;
                let root = step.writes?;
                if new.next().is_some() || usize::from(root.0) < f.params.len() {
                    return None;
                }
                (root, make.steps.get(i + 1)?.pc.try_into().ok()?)
            }
        };
        let (after_ret, producer_local) = produced(&make, root, after_new, ty)?;
        let parent = module.get_function(caller)?;
        let consume = owner
            .get_or_init(|| super::owner_body(module, parent))
            .as_ref()?;
        let start = consume.index(resume as usize)?;
        let call = consume.steps.get(start.checked_sub(1)?)?;
        let mut pc = call.pc;
        let I::Call { dst, func_id, args } = decode_instruction(consume.wire, &mut pc).ok()? else {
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
        let mut reader = None;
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
                I::Mov { src, dst }
                    if site.is_some()
                        && reader.is_none()
                        && src == binding
                        && dst != output
                        && dst != binding
                        && usize::from(dst.0) >= parent.params.len() =>
                {
                    reader = Some((dst, step.pc));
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
        if site.is_none() {
            covers_return(&make, root, producer_local?)?;
            covers_reads(consume, start, binding, ty, None)?;
        } else if let Some((slot, store)) = reader {
            if super::positional_target(module, func_id, args.count) != Some(producer)
                || !crate::interpreter::dispatch_table::handlers::permits_native_body(
                    module, parent,
                )
            {
                return None;
            }
            closed_frame(&make, None)?;
            closed_frame(consume, Some(call.pc))?;
            covers_reads(consume, start, binding, ty, Some(store))?;
            confined_reader(consume, store, [output, binding, slot])?;
        }
        drop_seen.then_some(Self {
            producer_local,
            binding,
            reader: reader.map(|(slot, _)| slot),
            after_ret,
            after_cleanup: consume.terminal_cleanup(output),
            length: *length as usize,
            producer_calls: private_calls(module, producer, &make)?,
            caller_calls: call_guard(
                module,
                caller,
                consume,
                &caller_history(consume, start)?,
                Some((call.pc + 1).try_into().ok()?),
            )?,
        })
    }
}

// A live ticket observes the concrete stores in the producer. With no
// ticket require the constructor, local and terminal move to dominate
// their respective consumers. The output may have other uses earlier.
// Treat a handler entry and a retired local as fresh, unknown paths.
fn covers_return(body: &Body<'_>, root: Reg, local: Reg) -> Maybe<()> {
    let mut entry = verum_common::List::from_single(0);
    let mut stores = [None; 3];
    let mut ret = None;
    for (index, step) in body.steps.iter().enumerate() {
        let mut pc = step.pc;
        match decode_instruction(body.wire, &mut pc).ok()? {
            I::NewList { dst, .. } if dst == root => stores[0] = Some(step.pc),
            I::Mov { src, dst } if src == root && dst == local => stores[1] = Some(step.pc),
            I::Mov { src, .. } if src == local => stores[2] = Some(step.pc),
            I::DropTyped { src, .. } if src == local => entry.push(index + 1),
            I::Ret { .. } => ret = Some(step.pc),
            _ => {}
        }
    }
    let mut target = ret?;
    for store in stores.into_iter().rev() {
        let at = store?;
        body.walk_from(entry.iter().copied(), true, None, |step| {
            (step.pc != target).then_some(step.pc != at)
        })?;
        target = at;
    }
    Some(())
}

// A reader can remain live across any later visit to the handoff. Keep
// both frames free of observers, loans, handlers and other calls, including
// implicit destructor calls. ArrayOwner already checks all operand ranges.
fn closed_frame(body: &Body<'_>, handoff: Maybe<usize>) -> Maybe<()> {
    for step in &body.steps {
        if step.handler
            || step.borrow.is_some()
            || step.receiver.is_some()
            || (step.args.is_some() && Some(step.pc) != handoff)
            || matches!(step.prefix, super::super::Prefix::Observer)
        {
            return None;
        }
        let mut pc = step.pc;
        match decode_instruction(body.wire, &mut pc).ok()? {
            I::DropTyped { type_ref, .. } if !Body::inert_drop(&type_ref) => return None,
            I::CloneTyped { .. } | I::TryEnd | I::GetException { .. } | I::RethrowException => {
                return None;
            }
            _ => {}
        }
    }
    Some(())
}

// Check every lifetime of this slot, including cold paths. The unique
// transfer was decoded on a live edge of the binding. Only the reader
// may be the array operand, never an index or a projection destination.
fn confined_reader(body: &Body<'_>, store: usize, slots: [Reg; 3]) -> Maybe<()> {
    let reader = slots[2];
    for step in &body.steps {
        if step.pc == store || (!step.operand(reader) && step.writes != Some(reader)) {
            continue;
        }
        let mut pc = step.pc;
        match decode_instruction(body.wire, &mut pc).ok()? {
            I::LoadUnit { dst } if dst == reader => {}
            I::GetE { arr, idx, dst }
                if arr == reader && !slots.contains(&idx) && !slots.contains(&dst) => {}
            _ => return None,
        }
    }
    // The transfer can be conditional. Allow a prior Unit initialization
    // on a skipped arm but no incoming frame contents. Require a real read
    // reachable from the copy before its next overwrite.
    body.walk(0, None, |step| {
        (!step.operand(reader)).then_some(step.writes != Some(reader))
    })?;
    let mut read = false;
    body.walk(body.index(store)? + 1, None, |step| {
        read |= step.operand(reader);
        Some(step.writes != Some(reader))
    })?;
    read.then_some(())
}

// Exclude reads reached without the handoff, including reads reached
// from a handler or after retirement. A cleanup may drop a slot which
// was initialized to Unit before entering a protected region. A valid
// Drop alone is never evidence that the producer actually returned.
fn covers_reads(
    body: &Body<'_>,
    start: usize,
    binding: Reg,
    ty: &TypeRef,
    reader_store: Maybe<usize>,
) -> Maybe<()> {
    let mut roots = verum_common::List::from_single(0);
    for (i, step) in body.steps.iter().enumerate() {
        // The transfer is a permitted read, subject to the same dominance
        // check below as a direct projection.
        if i == start
            || Some(step.pc) == reader_store
            || (!step.operand(binding) && step.writes != Some(binding))
        {
            continue;
        }
        let mut pc = step.pc;
        match decode_instruction(body.wire, &mut pc).ok()? {
            I::GetE { arr, idx, dst } if arr == binding && idx != binding && dst != binding => {}
            I::DropTyped { src, type_ref } if src == binding && type_ref == *ty => {
                roots.push(i + 1)
            }
            I::LoadUnit { dst } if dst == binding => roots.push(i + 1),
            _ => return None,
        }
    }
    let bound = body.steps.get(start)?.pc;
    body.walk_from(roots, true, None, |step| {
        if step.pc == bound {
            return Some(false);
        }
        if step.operand(binding) {
            let mut pc = step.pc;
            if !matches!(
                decode_instruction(body.wire, &mut pc).ok()?,
                I::DropTyped { .. }
            ) {
                return None;
            }
        }
        Some(true)
    })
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
