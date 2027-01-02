//! A repeated scalar array may stay private to its allocating frame.
//! Prove confinement of both the constructor temporary and the binding
//! over every ordinary continuation. Unwinding revokes all live grants.

use super::{
    Body, FunctionId, I, Maybe, Reg, TypeRef, VbcModule, decode_instruction, private_slots,
    receiver_cleanup,
    record_readers::{ReaderGuard, RecordReaders, positional_target},
};
use crate::interpreter::InterpreterState;
pub(super) mod borrowed;
mod returns;
pub(in crate::interpreter) use returns::ReturnPlan;

pub(in crate::interpreter) struct ListPlan {
    pub(in crate::interpreter) binding: Reg,
    length: u64,
    calls: ReaderGuard,
    borrowed: Maybe<borrowed::Reader>,
}

// A caller may hold a local array, an outstanding loan and an array
// returned into a second binding. Use identical operand and CFG boundaries
// for those proofs, even on cold paths outside the individual lifetimes.
fn owner_body<'a>(module: &'a VbcModule, f: &super::Function) -> Maybe<Body<'a>> {
    Body::read_with(module, f, super::Vocabulary::ArrayOwner, None)
}

// An OSR loop can execute a nested Call without ever visiting its table
// handler. Use the same positional ABI proof as a record reader. Unresolved
// routes still require an observed selection at the exact operand PC.
fn private_calls(module: &VbcModule, function: FunctionId, body: &Body<'_>) -> Maybe<ReaderGuard> {
    let sites = borrowed::calls::<16>(body, false)?;
    call_guard(module, function, body, &sites, None)
}

// The handoff PC, when supplied, is the call borrowing the binding or
// returning the owned array. It always retains its runtime check.
fn call_guard(
    module: &VbcModule,
    function: FunctionId,
    body: &Body<'_>,
    sites: &[u16],
    mut handoff: Maybe<u16>,
) -> Maybe<ReaderGuard> {
    let mut checks = RecordReaders::default();
    checks.require_verified(function);
    for pc in sites.iter().copied().take_while(|pc| *pc != 0) {
        if handoff == Some(pc) {
            checks.require_observed(function, pc)?;
            handoff = None;
            continue;
        }
        let mut at = usize::from(pc) - 1;
        let I::Call { func_id, args, .. } = decode_instruction(body.wire, &mut at).ok()? else {
            return None;
        };
        if let Some(id) = positional_target(module, func_id, args.count) {
            checks.require_verified(id);
        } else {
            checks.require_observed(function, pc)?;
        }
    }
    if handoff.is_some() {
        return None;
    }
    checks.finish()
}

impl ListPlan {
    pub(in crate::interpreter) fn loan(&self) -> Maybe<(Reg, Maybe<u32>)> {
        self.borrowed
            .as_ref()
            .map(|b| (b.argument, b.after_cleanup.map(u32::from)))
    }

    pub(in crate::interpreter) fn permitted(
        &self,
        state: &InterpreterState,
        caller: FunctionId,
        len: usize,
    ) -> bool {
        self.length == len as u64
            && self
                .borrowed
                .as_ref()
                .is_none_or(|reader| reader.caller == caller)
            && self.calls.permitted(state)
    }

    pub(in crate::interpreter) fn prove(
        module: &VbcModule,
        function: FunctionId,
        root: Reg,
        after_push: u32,
    ) -> Maybe<Self> {
        let f = module.get_function(function)?;
        let body = owner_body(module, f)?;
        let start = body.index(after_push as usize)?;
        Self::frame_local(module, function, &body, root, start, after_push)
            .or_else(|| borrowed::prove(module, function, &body, root, after_push))
    }

    fn frame_local(
        module: &VbcModule,
        function: FunctionId,
        body: &Body<'_>,
        root: Reg,
        start: usize,
        after_push: u32,
    ) -> Maybe<Self> {
        let mut alias = None;
        let calls = private_calls(module, function, body)?;
        body.walk_edges(start, false, None, |step| {
            if step.reads_explicitly(root) {
                let mut pc = step.pc;
                match decode_instruction(body.wire, &mut pc).ok()? {
                    I::Mov { dst, src } if src == root && dst != root && alias.is_none() => {
                        alias = Some(dst);
                    }
                    I::ListPush { list, val }
                        if list == root && val != root && pc == after_push as usize => {}
                    _ => return None,
                }
            }
            (step.writes != Some(root)).then_some(true)
        })?;
        let binding = alias?;
        let local = |r| r == root || r == binding;
        // An earlier use as a receiver can leave an implicit register
        // borrow. Only a body proven isolated for that operand can precede
        // reuse. Explicit address-taking anywhere disqualifies both slots.
        for slot in [root, binding] {
            for step in &body.steps {
                if step.borrow == Some(slot) {
                    return None;
                }
                if step.receiver == Some(slot) {
                    let target = module.get_function(step.exact_call?)?;
                    if !private_slots(module, target) {
                        return None;
                    }
                    if !matches!(
                        receiver_cleanup(module, body, target, slot)?,
                        super::ReceiverHistory::Isolated { .. }
                    ) {
                        return None;
                    }
                    break;
                }
            }
        }
        let mut shape = None;
        let mut has_drop = false;
        body.walk_edges(start, false, None, |step| {
            if step.reads_explicitly(binding) || step.writes == Some(binding) {
                let mut pc = step.pc;
                match decode_instruction(body.wire, &mut pc).ok()? {
                    I::Mov { dst, src } if src == root && dst == binding => {}
                    I::LoadUnit { dst } if dst == binding => {}
                    I::GetE { arr, idx, dst } if arr == binding && !local(idx) && !local(dst) => {}
                    I::SetE { arr, idx, value }
                        if arr == binding && !local(idx) && !local(value) => {}
                    I::CloneTyped { src, type_ref, .. } | I::DropTyped { src, type_ref }
                        if src == binding && step.writes != Some(binding) =>
                    {
                        // The numeric array copy plan allocates independent
                        // storage. Scalar identity copies would leak the owner.
                        let TypeRef::Array { element, length } = type_ref else {
                            return None;
                        };
                        let TypeRef::Concrete(id) = *element else {
                            return None;
                        };
                        if !id.is_numeric() || shape.is_some_and(|s| s != (id, length)) {
                            return None;
                        }
                        shape = Some((id, length));
                        has_drop |= step.writes.is_none();
                    }
                    _ => return None,
                }
            }
            Some(true)
        })?;
        has_drop.then_some(Self {
            binding,
            length: shape?.1,
            calls,
            borrowed: None,
        })
    }
}
