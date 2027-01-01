//! A returned or locally built aggregate may release its private array storage
//! at typed drop. Prove the path of the handle and each loan separately.
//! A parameter type or a successful return alone cannot prove confinement.

use super::{
    Body, FunctionId, I, Maybe, Opcode, ReceiverHistory, Reg, RegRange, TypeRef, VbcModule,
    Vocabulary, decode_instruction,
    record_readers::{FieldStores, ReaderGuard, RecordReaders},
};
use crate::{TypeId, interpreter::InterpreterState};

mod local;

pub(in crate::interpreter) const MAX_RECORD_FIELDS: usize = 4;
// Includes the positional Call. No control flow or nested dispatch is
// permitted in either form of the argument shuffle.
const MAX_SHUFFLE: usize = 8;

pub(in crate::interpreter) struct RecordPlan {
    pub binding: Reg,
    caller: FunctionId,
    loans: ReaderGuard,
    // Static summary for this image only. Neither storage identity nor
    // permission to retire a particular record follows from it.
    stores: FieldStores,
    // A cleanup for a previous receiver may name the output slot. Only
    // the live handler stack at retirement can discharge this obligation.
    absent_handler: Maybe<u16>,
    // On entry a previous implicit receiver loan must not address any of
    // the slots that will contain the result, a temporary or an argument.
    check: verum_common::List<Reg>,
}

impl RecordPlan {
    // Only used for a transferred field after the ordinary per-ticket
    // checks, including the verified prefix of this exact image.
    pub fn fields_unchanged(&self) -> bool {
        self.stores == FieldStores::Absent
    }

    pub fn handler_absent(&self, state: &InterpreterState) -> bool {
        self.absent_handler.is_none_or(|pc| {
            state.exception_handlers.excludes_target(
                &state.call_stack,
                state.call_stack.depth(),
                pc,
            )
        })
    }

    pub fn permitted(&self, state: &InterpreterState, caller: FunctionId) -> bool {
        self.caller == caller && self.loans.permitted(state)
    }

    pub fn private(&self, stack: &crate::interpreter::stack::CallStack) -> bool {
        !self
            .check
            .iter()
            .any(|&slot| stack.parent_receiver_may_be_borrowed(slot))
    }

    pub fn prove(
        module: &VbcModule,
        producer: FunctionId,
        caller: FunctionId,
        resume: u32,
        output: Reg,
        owner: TypeId,
    ) -> Maybe<Self> {
        let f = module.get_function(producer)?;
        let ty = TypeRef::Concrete(owner);
        if f.id != producer
            || f.return_type != ty
            || f.semantic_return.as_ref().is_some_and(|t| *t != ty)
        {
            return None;
        }
        let parent = module.get_function(caller)?;
        if parent.id != caller || parent.arity() > usize::from(parent.register_count) {
            return None;
        }
        let body = Body::read_with(module, parent, Vocabulary::RecordCaller, None)?;
        let start = body.index(resume as usize)?;
        // Body indices are consecutive wire boundaries, so the preceding
        // instruction must end exactly at this frame's return PC.
        let (target, dst, _) = direct_call(module, &body, start.checked_sub(1)?)?;
        if dst != output || target != producer {
            return None;
        }
        Self::consumer(module, parent, body, start, output, owner, None)
    }

    // Both producers leave a private handle immediately before the binding
    // move. Only a local construction proves every field's declaration.
    fn consumer(
        module: &VbcModule,
        parent: &super::Function,
        body: Body<'_>,
        start: usize,
        output: Reg,
        owner: TypeId,
        local_fields: Maybe<usize>,
    ) -> Maybe<Self> {
        let caller = parent.id;
        let ty = TypeRef::Concrete(owner);
        let mut pc = body.steps.get(start)?.pc;
        let I::Mov { src, dst: binding } = decode_instruction(body.wire, &mut pc).ok()? else {
            return None;
        };
        if src != output
            || binding == output
            || usize::from(binding.0.min(output.0)) < parent.params.len()
        {
            return None;
        }
        if local_fields.is_some() {
            local::lifetime(&body, start, binding)?;
        }
        // Cover the whole caller, including earlier slot lifetimes, cold
        // branches and handlers. Keep the original site bound and method
        // restrictions. A resolved band alone never proves a positional ABI.
        let mut loans = RecordReaders::default();
        loans.require_verified(caller);
        for pc in super::lists::borrowed::calls::<48>(&body, true)?
            .into_iter()
            .take_while(|pc| *pc != 0)
        {
            let index = body.index(usize::from(pc) - 1)?;
            if body.steps[index].exact_call.is_none() {
                loans.require_observed(caller, pc)?;
            }
            loans.require_verified(direct_call(module, &body, index)?.0);
        }
        let mut plan = Self {
            binding,
            caller,
            loans: ReaderGuard::default(),
            stores: FieldStores::Absent,
            absent_handler: None,
            check: Default::default(),
        };
        // The raw result remains in its original slot until overwritten.
        // Neither it nor the binding may be addressable through an old loan.
        let absent = match plan.private_temp(module, &body, output)? {
            // Even an output never used as a method receiver can be a
            // previous loop's cleanup slot. Retirement checks its absence.
            ReceiverHistory::Isolated { absent: None } if local_fields.is_none() => {
                super::cleanup_candidate(&body, output)
            }
            ReceiverHistory::Isolated { absent } => absent,
            ReceiverHistory::CheckFrame => None,
        };
        // Suppress only one initial handler seed. An ordinary branch or
        // registration in this lifetime must still visit its target. Any
        // actual unwind before retirement revokes the whole field ticket.
        dead(&body, start + 1, output, absent)?;
        if let Some(target) = absent {
            plan.absent_handler = Some(body.steps.get(target)?.pc.try_into().ok()?);
        }
        let mut drop_seen = false;
        for (i, step) in body.steps.iter().enumerate() {
            // Keep the second scan for addressable slots, methods and
            // implicit inputs, even if dispatch ultimately selects a scalar.
            if step.borrow.is_some()
                || step.receiver.is_some()
                || matches!(step.prefix, super::Prefix::Observer)
            {
                plan.stores = plan.stores.max(FieldStores::Unresolved);
            }
            if step.receiver.is_some()
                && let Some(target) = step.exact_call
            {
                loans.require_verified(target);
            }
            if i == start || !step.operand(binding) && step.writes != Some(binding) {
                continue;
            }
            let mut at = step.pc;
            match decode_instruction(body.wire, &mut at).ok()? {
                I::LoadUnit { dst } if dst == binding && local_fields.is_none() => {}
                I::DropTyped { src, type_ref } if src == binding && type_ref == ty => {
                    drop_seen = true
                }
                I::GetF {
                    dst,
                    obj,
                    field_idx,
                } if obj == binding
                    && dst != output
                    && local_fields.is_some_and(|n| (field_idx as usize) < n) =>
                {
                    local::field_loan(&body, i, binding, dst, &mut plan.stores)?
                }
                I::Ref { src, .. } if src == binding => {
                    plan.loan(module, &body, i, owner, false, &mut loans)?
                }
                I::RefLocal { src, .. } if src == binding => {
                    plan.loan(module, &body, i, owner, true, &mut loans)?
                }
                I::Mov { src, dst }
                    if src == binding
                        && dst != binding
                        && dst != output
                        && usize::from(dst.0) >= parent.arity() =>
                {
                    plan.direct_loan(module, &body, i, dst, owner, &mut loans)?
                }
                _ => return None,
            }
        }
        plan.stores = plan.stores.max(loans.field_stores());
        plan.loans = loans.finish()?;
        drop_seen.then_some(plan)
    }

    fn private_temp(
        &mut self,
        module: &VbcModule,
        body: &Body<'_>,
        slot: Reg,
    ) -> Maybe<ReceiverHistory> {
        if slot == self.binding || self.check.len() >= 65 {
            return None;
        }
        let mut receiver = false;
        for step in &body.steps {
            if step.borrow == Some(slot) {
                return None;
            }
            if step.receiver == Some(slot) {
                if !step.plain_method {
                    let target = module.get_function(step.exact_call?)?;
                    if !super::private_slots(module, target) {
                        return None;
                    }
                    let history = super::receiver_cleanup(module, body, target, slot)?;
                    return matches!(history, ReceiverHistory::Isolated { .. }).then_some(history);
                }
                receiver = true;
            }
        }
        // Unbound methods during the lifetime are checked at dispatch.
        if receiver {
            self.check.push(slot);
            return Some(ReceiverHistory::CheckFrame);
        }
        Some(ReceiverHistory::Isolated { absent: None })
    }

    // A shared parameter can receive the handle directly. Unlike a Ref,
    // this copy survives retirement of the binding with no generation check.
    // Require an unaddressable argument and a single entry to its only use.
    fn direct_loan(
        &self,
        module: &VbcModule,
        body: &Body<'_>,
        index: usize,
        arg: Reg,
        owner: TypeId,
        loans: &mut RecordReaders,
    ) -> Maybe<()> {
        // The handle must be the first argument. Only contiguous stores
        // of other values may follow it before the exact positional Call.
        let mut call = index + 1;
        while call - index < MAX_SHUFFLE {
            let mut pc = body.steps.get(call)?.pc;
            let I::Mov { src, dst } = decode_instruction(body.wire, &mut pc).ok()? else {
                break;
            };
            if src == arg
                || src == self.binding
                || dst == self.binding
                || dst.0 != arg.0.checked_add((call - index) as u16)?
            {
                return None;
            }
            call += 1;
        }
        let (target, dst, args) = direct_call(module, body, call)?;
        if usize::from(args.count) != call - index
            || args.start != arg
            || dst == arg
            || dst == self.binding
            || body.steps.iter().any(|step| {
                // After DropTyped the active ticket no longer guards implicit
                // operands, even for methods with an empty argument range.
                step.plain_method
                    || step.target.is_some_and(|t| t > index && t <= call)
                    || step.borrow == Some(arg)
                    || step.receiver == Some(arg)
            })
        {
            return None;
        }
        // Include every handler and back edge independently of the ABI proof.
        dead(body, call + 1, arg, None)?;
        loans.add(module, target, Reg(0), owner, false)
    }

    // Follow a loan to its exact parameter. Other arguments can be prepared
    // alongside it, but may neither copy nor overwrite a loan slot.
    // No control edge may enter the argument shuffle in the middle.
    fn loan(
        &mut self,
        module: &VbcModule,
        body: &Body<'_>,
        index: usize,
        owner: TypeId,
        mutable: bool,
        loans: &mut RecordReaders,
    ) -> Maybe<()> {
        let temp = body.steps.get(index)?.writes?;
        self.private_temp(module, body, temp)?;
        let mut arg = None;
        let mut staged = None;
        for i in index + 1..=index + MAX_SHUFFLE {
            let step = body.steps.get(i)?;
            if staged.is_some_and(|reg| step.operand(reg) || step.writes == Some(reg)) {
                return None;
            }
            let mut pc = step.pc;
            match decode_instruction(body.wire, &mut pc).ok()? {
                I::Mov { src, dst } if src == temp && dst != temp && arg.is_none() => {
                    self.private_temp(module, body, dst)?;
                    arg = Some(dst);
                }
                // A shared reference may be staged once before moving
                // into its final argument slot. The earlier copy must be
                // private, outside the call window and dead on every exit.
                I::Mov { src, dst }
                    if !mutable
                        && Some(src) == arg
                        && staged.is_none()
                        && dst != src
                        && dst != temp =>
                {
                    self.private_temp(module, body, dst)?;
                    staged = arg.replace(dst);
                }
                I::LoadK { dst, .. } if dst != temp && Some(dst) != arg => {}
                I::Ref { src, dst } | I::RefLocal { src, dst }
                    if src != self.binding
                        && dst != self.binding
                        && src != temp
                        && dst != temp
                        && Some(src) != arg
                        && Some(dst) != arg => {}
                I::Mov { src, dst }
                    if src != temp && dst != temp && Some(src) != arg && Some(dst) != arg => {}
                I::Call { func_id, args, dst } if !step.operand(temp) => {
                    let arg = arg?;
                    let parameter = arg.0.checked_sub(args.start.0)?;
                    if parameter >= u16::from(args.count) {
                        return None;
                    }
                    if body
                        .steps
                        .iter()
                        .any(|s| s.target.is_some_and(|t| t > index && t <= i))
                    {
                        return None;
                    }
                    let target = module
                        .resolve_band_id(func_id)
                        .unwrap_or(FunctionId(func_id));
                    if module.get_function(target)?.arity() != args.count as usize {
                        return None;
                    }
                    if let Some(reg) = staged {
                        dead(body, i + 1, reg, None)?;
                    }
                    for reg in [temp, arg] {
                        if dst != reg {
                            dead(body, i + 1, reg, None)?;
                        } else {
                            super::record_readers::overwritten_on_success(body, reg, index)?;
                        }
                    }
                    return loans.add(module, target, Reg(parameter), owner, mutable);
                }
                _ => return None,
            }
        }
        None
    }
}

// RecordCaller resolves local positional calls during the body decode.
// Other direct sites need the actual target for the loan graph as well
// as the independent, observed dispatch guard installed by prove().
pub(super) fn direct_call(
    module: &VbcModule,
    body: &Body<'_>,
    index: usize,
) -> Maybe<(FunctionId, Reg, RegRange)> {
    let step = body.steps.get(index)?;
    if body.wire.get(step.pc).copied()? != Opcode::Call as u8 || step.receiver.is_some() {
        return None;
    }
    let args = step.args?;
    let target = match step.exact_call {
        Some(target) => target,
        None => {
            let mut pc = step.pc;
            let I::Call { func_id, .. } = decode_instruction(body.wire, &mut pc).ok()? else {
                return None;
            };
            let target = module.resolved_function_id(func_id);
            let f = module.get_function(target)?;
            if f.id != target || f.arity() != usize::from(args.count) {
                return None;
            }
            target
        }
    };
    Some((target, step.writes?, args))
}

fn dead(body: &Body<'_>, start: usize, reg: Reg, absent: Maybe<usize>) -> Maybe<()> {
    body.walk(start, absent, |step| {
        if step.operand(reg) {
            return None;
        }
        Some(step.writes != Some(reg))
    })
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/record_calls.rs"]
mod tests;
