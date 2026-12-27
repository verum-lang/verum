//! A returned aggregate may release its private array storage at the caller's
//! typed drop. Prove the path of the returned handle and each loan separately.
//! A parameter type or a successful return alone cannot prove confinement.

use super::{
    Body, FunctionId, I, Maybe, Reg, TypeRef, VbcModule, decode_instruction,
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
    // On entry a previous implicit receiver loan must not address any of
    // the slots that will contain the result, a temporary or an argument.
    check: verum_common::List<Reg>,
}

impl RecordPlan {
    pub fn permitted(&self, state: &InterpreterState, caller: FunctionId) -> bool {
        self.calls
            .iter()
            .copied()
            .take_while(|pc| *pc != 0)
            .all(|pc| direct_calls::Sites::reads_only_arguments(state, caller, pc))
            && self.loans.as_ref().is_none_or(|r| r.permitted(state))
    }

    pub fn private(&self, frame: &crate::interpreter::stack::CallFrame) -> bool {
        !self
            .check
            .iter()
            .any(|&slot| frame.receiver_may_be_borrowed(slot))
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
            check: Default::default(),
        };
        // The raw result remains in its original slot until overwritten.
        // Neither it nor the binding may be addressable through an old loan.
        plan.private_temp(module, &body, output)?;
        dead(&body, start + 1, output)?;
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
                _ => return None,
            }
        }
        drop_seen.then_some(plan)
    }

    fn private_temp(&mut self, module: &VbcModule, body: &Body<'_>, slot: Reg) -> Maybe<()> {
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
                    if !super::private_slots(module, target)
                        || !matches!(
                            super::receiver_cleanup(module, body, target, slot)?,
                            super::ReceiverHistory::Isolated { .. }
                        )
                    {
                        return None;
                    }
                    break;
                }
                receiver = true;
            }
        }
        // Unbound methods during the lifetime are checked at dispatch.
        if receiver {
            self.check.push(slot);
        }
        Some(())
    }

    // Follow one straight-line loan into the first parameter of one direct
    // call. No control edge may enter the argument shuffle in the middle.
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
                I::Mov { src, dst }
                    if src != temp && dst != temp && Some(src) != arg && Some(dst) != arg => {}
                I::Call { func_id, args, dst }
                    if Some(args.start) == arg && args.count > 0 && !step.operand(temp) =>
                {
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
                    for reg in [temp, arg?] {
                        if dst != reg {
                            dead(body, i + 1, reg)?;
                        } else {
                            super::record_readers::overwritten_on_success(body, reg, index)?;
                        }
                    }
                    return self.loans.get_or_insert_with(RecordReaders::default).add(
                        module,
                        target,
                        Reg(0),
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

fn dead(body: &Body<'_>, start: usize, reg: Reg) -> Maybe<()> {
    body.walk(start, None, |step| {
        if step.operand(reg) {
            return None;
        }
        Some(step.writes != Some(reg))
    })
}
