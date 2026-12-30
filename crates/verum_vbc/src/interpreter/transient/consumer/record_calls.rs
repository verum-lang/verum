//! A returned aggregate may release its private array storage at the caller's
//! typed drop. Prove the path of the returned handle and each loan separately.
//! A parameter type or a successful return alone cannot prove confinement.

use super::{
    Body, FunctionId, I, Maybe, ReceiverHistory, Reg, TypeRef, VbcModule, decode_instruction,
    record_readers::RecordReaders,
};
use crate::{
    TypeId,
    interpreter::{InterpreterState, dispatch_table::handlers::direct_calls},
};

pub(in crate::interpreter) struct RecordPlan {
    pub binding: Reg,
    calls: [u16; 48],
    loans: Maybe<RecordReaders>,
    // A cleanup for a previous receiver may name the output slot. Only
    // the live handler stack at retirement can discharge this obligation.
    absent_handler: Maybe<u16>,
    // On entry a previous implicit receiver loan must not address any of
    // the slots that will contain the result, a temporary or an argument.
    check: verum_common::List<Reg>,
}

impl RecordPlan {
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
        self.calls
            .iter()
            .copied()
            .take_while(|pc| *pc != 0)
            .all(|pc| direct_calls::Sites::reads_only_arguments(state, caller, pc))
            && self.loans.as_ref().is_none_or(|r| r.permitted(state))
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
        if f.return_type != ty || f.semantic_return.as_ref().is_some_and(|t| *t != ty) {
            return None;
        }
        let parent = module.get_function(caller)?;
        let body = Body::read(module, parent)?;
        let start = body.index(resume as usize)?;
        let mut pc = body.steps.get(start.checked_sub(1)?)?.pc;
        let I::Call { dst, func_id, .. } = decode_instruction(body.wire, &mut pc).ok()? else {
            return None;
        };
        if pc != resume as usize
            || dst != output
            || module
                .resolve_band_id(func_id)
                .unwrap_or(FunctionId(func_id))
                != producer
        {
            return None;
        }
        let I::Mov { src, dst: binding } = decode_instruction(body.wire, &mut pc).ok()? else {
            return None;
        };
        if src != output
            || binding == output
            || usize::from(binding.0.min(output.0)) < parent.params.len()
        {
            return None;
        }
        let mut plan = Self {
            binding,
            calls: super::lists::borrowed::calls(&body, true)?,
            loans: None,
            absent_handler: None,
            check: Default::default(),
        };
        // The raw result remains in its original slot until overwritten.
        // Neither it nor the binding may be addressable through an old loan.
        let absent = match plan.private_temp(module, &body, output)? {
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
            if i == start || !step.operand(binding) && step.writes != Some(binding) {
                continue;
            }
            let mut at = step.pc;
            match decode_instruction(body.wire, &mut at).ok()? {
                I::LoadUnit { dst } if dst == binding => {}
                I::DropTyped { src, type_ref } if src == binding && type_ref == ty => {
                    drop_seen = true
                }
                I::Ref { dst, src } if src == binding => {
                    plan.loan(module, &body, i, dst, owner, false)?
                }
                I::RefLocal { dst, src } if src == binding => {
                    plan.loan(module, &body, i, dst, owner, true)?
                }
                I::Mov { src, dst }
                    if src == binding
                        && dst != binding
                        && dst != output
                        && usize::from(dst.0) >= parent.arity() =>
                {
                    plan.direct_loan(module, &body, i, dst, owner)?
                }
                _ => return None,
            }
        }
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
        &mut self,
        module: &VbcModule,
        body: &Body<'_>,
        index: usize,
        arg: Reg,
        owner: TypeId,
    ) -> Maybe<()> {
        let call = index + 1;
        let mut pc = body.steps.get(call)?.pc;
        let I::Call { func_id, args, dst } = decode_instruction(body.wire, &mut pc).ok()? else {
            return None;
        };
        if args.count != 1
            || args.start != arg
            || dst == arg
            || dst == self.binding
            || body.steps.iter().any(|step| {
                // After DropTyped the active ticket no longer guards implicit
                // operands, even for methods with an empty argument range.
                step.plain_method
                    || step.target == Some(call)
                    || step.borrow == Some(arg)
                    || step.receiver == Some(arg)
            })
        {
            return None;
        }
        let target = module.resolved_function_id(func_id);
        if module.get_function(target)?.arity() != 1 {
            return None;
        }
        // Include every handler and back edge. The caller's ordinary Call
        // site and all nested reader sites still require dispatch evidence.
        dead(body, call + 1, arg, None)?;
        self.loans.get_or_insert_with(RecordReaders::default).add(
            module,
            target,
            Reg(0),
            owner,
            false,
        )
    }

    // Follow a loan to its exact parameter. Other arguments can be prepared
    // alongside it, but may neither copy nor overwrite either loan slot.
    // No control edge may enter the argument shuffle in the middle.
    fn loan(
        &mut self,
        module: &VbcModule,
        body: &Body<'_>,
        index: usize,
        temp: Reg,
        owner: TypeId,
        mutable: bool,
    ) -> Maybe<()> {
        self.private_temp(module, body, temp)?;
        let mut arg = None;
        for i in index + 1..=index + 6 {
            let step = body.steps.get(i)?;
            let mut pc = step.pc;
            match decode_instruction(body.wire, &mut pc).ok()? {
                I::Mov { src, dst } if src == temp && dst != temp && arg.is_none() => {
                    self.private_temp(module, body, dst)?;
                    arg = Some(dst);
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
                    for reg in [temp, arg] {
                        if dst != reg {
                            dead(body, i + 1, reg, None)?;
                        } else {
                            super::record_readers::overwritten_on_success(body, reg, index)?;
                        }
                    }
                    return self.loans.get_or_insert_with(RecordReaders::default).add(
                        module,
                        target,
                        Reg(parameter),
                        owner,
                        mutable,
                    );
                }
                _ => return None,
            }
        }
        None
    }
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
