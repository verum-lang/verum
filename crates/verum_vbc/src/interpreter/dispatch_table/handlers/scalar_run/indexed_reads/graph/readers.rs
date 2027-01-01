//! One conditional transfer between two installed, single-reader windows.
//! The original Ref and its complete return have already committed. The only
//! live-ins allowed here are those freshly written scalar results.
use super::super::{FunctionId, Heap, VbcModule};
use super::{
    I, Id, InterpreterState, List, Maybe, Opcode, Plan, Reg, Retirement, STEPS, VALUES, Value,
    ValueDef, branch_arms, decode, decode_instruction, may_publish, transient,
};
use crate::interpreter::dispatch_table::handlers::{can_commit_readers, data_movement};

#[cfg(target_arch = "aarch64")]
mod native;

pub(crate) struct ReaderEdge {
    plan: Plan,
    drops: List<Retirement>,
    test: Id,
    // The selected arm can have a bounded, input-free constant projection.
    // The other outcome resumes ordinary dispatch at the first scalar PC.
    required: bool,
    arm_pc: u32,
    // Arm assignments first, followed by any prefix-only destinations.
    // With no assignments the prefix already owns the complete write set.
    arm_writes: List<(Reg, Id)>,
    assignment_count: u8,
    steps: u8,
    start: u32,
    pub(crate) next_pc: u32,
    pub(crate) next_index: u16,
}

impl ReaderEdge {
    #[cold]
    pub(crate) fn link(
        module: &VbcModule,
        caller: FunctionId,
        start: u32,
        receiver: Reg,
        writes: &[(Reg, u8)],
        (next_pc, next_index): (u32, u16),
    ) -> Maybe<Heap<Self>> {
        let f = module.get_function(caller)?;
        let slots = f.register_count;
        if start >= next_pc
            || receiver.0 >= slots
            || !writes.is_sorted_by(|(a, _), (b, _)| a.0 < b.0)
            || writes
                .iter()
                .any(|&(r, ticket)| r.0 >= slots || r == receiver || ticket > 1)
        {
            return None;
        }
        let offset = f.bytecode_offset as usize;
        let code = module
            .bytecode
            .get(offset..offset.checked_add(f.bytecode_length as usize)?)?;
        let mut pc = start as usize;
        let mut plan = Plan::default();
        let mut drops = List::new();
        let mut carrier = None;
        let (test, arms) = loop {
            if pc >= next_pc as usize || usize::from(plan.steps) >= STEPS {
                return None;
            }
            let (op, inst) = decode(code, &mut pc)?;
            if let I::JmpIf { cond, offset } | I::JmpNot { cond, offset } = inst {
                let lane = match plan.current(cond) {
                    Some(id) => id,
                    None => plan.intern(ValueDef::Input(cond))?,
                };
                if !matches!(
                    plan.values[usize::from(lane)],
                    ValueDef::FloatTest(..) | ValueDef::Equal(..) | ValueDef::Input(_)
                ) {
                    return None;
                }
                plan.steps += 1;
                plan.resume = u32::try_from(pc).ok()?;
                break (lane, successors(code, pc, offset, op)?);
            }
            plan.append(op, inst, slots, &mut carrier, Some(&mut drops))?;
            if !plan.owners.is_empty() || plan.stores != 0 {
                return None;
            }
        };
        let writable = |reg: Reg| reg != receiver && !writes.contains(&(reg, 0));
        if plan.outputs.iter().any(|&(r, _)| !writable(r))
            || drops.iter().any(|d| d.source.is_none())
        {
            return None;
        }
        let mut imports = false;
        plan.link_inputs(false, |_, reg| {
            imports = true;
            writes.contains(&(reg, 1)).then_some(())
        })?;
        if !imports {
            return None;
        }

        // A forward arm cannot reach a preceding Ref. If both heads lie
        // before it, only the later head is a candidate, never their join.
        let arm_pc = arms.into_iter().filter(|&p| p <= next_pc).max()?;
        pc = arm_pc as usize;
        let mut tail = Plan::default();
        while pc < next_pc as usize {
            if usize::from(plan.steps) + usize::from(tail.steps) >= STEPS {
                return None;
            }
            let (op, inst) = decode(code, &mut pc)?;
            tail.append(op, inst, slots, &mut carrier, None)?;
        }
        // Body already decoded the entire function and names this exact
        // next Ref. No second decoder infers a call from a byte pattern.
        if pc != next_pc as usize
            || !tail.owners.is_empty()
            || tail.stores != 0
            || !tail
                .values
                .iter()
                .all(|d| matches!(d, ValueDef::Unit | ValueDef::Literal(_)))
        {
            return None;
        }
        // Intern these immediates in the same bounded graph. In particular
        // there can be no load from the untaken arm or a retired register.
        for (dst, id) in &mut tail.outputs {
            if !writable(*dst) {
                return None;
            }
            *id = plan.intern(tail.values[usize::from(*id)])?;
        }
        // Both sets are checked at the same pre-publication state. The
        // ownership predicate uses only destination registers. Keep the
        // original value numbers and ordering for each separate publication.
        let assignment_count = u8::try_from(tail.outputs.len()).ok()?;
        if assignment_count != 0 {
            for &output in &plan.outputs {
                if !tail.outputs.iter().any(|&(dst, _)| dst == output.0) {
                    tail.outputs.push(output);
                }
            }
        }
        Some(Heap::new(Self {
            plan,
            drops,
            test,
            required: arms[1] == arm_pc,
            arm_pc,
            arm_writes: tail.outputs,
            assignment_count,
            steps: tail.steps,
            start,
            next_pc,
            next_index,
        }))
    }

    // A single decision covers all writes, including the temporary
    // retirements in plan.outputs. An empty edge requires no grant.
    #[inline]
    pub(in super::super) fn checked_arm(
        &self,
        permits: impl FnOnce(&[(Reg, Id)]) -> bool,
    ) -> Maybe<&[(Reg, Id)]> {
        let writes = if self.arm_writes.is_empty() {
            &self.plan.outputs
        } else {
            &self.arm_writes
        };
        if !writes.is_empty() && !permits(writes.as_slice()) {
            return None;
        }
        Some(&self.arm_writes.as_slice()[..usize::from(self.assignment_count)])
    }

    /// A miss leaves the scalar continuation uncharged at its original PC.
    /// A hit finishes on the second Ref, still uncharged and without a loan.
    #[inline(never)]
    pub(crate) fn commit(
        &self,
        state: &mut InterpreterState,
        caller: FunctionId,
        receiver: Reg,
        reference: Value,
    ) -> Maybe<()> {
        self.commit_values(state, caller, receiver, reference, None)
    }

    pub(crate) fn commit_values(
        &self,
        state: &mut InterpreterState,
        caller: FunctionId,
        receiver: Reg,
        reference: Value,
        _words: Maybe<&[i64]>,
    ) -> Maybe<()> {
        let count = state.global_instruction_count;
        let branch = count.checked_add(u64::from(self.plan.steps))?;
        let due = branch.checked_add(u64::from(self.steps))?;
        if state.pc() != self.start
            || state.config.typed_copy_limits.max_work == 0
            || state.config.trace_enabled
            || state.config.count_instructions
            || state.turn_yielded
            || state.config.max_instructions != 0
            || !transient::verified_entry(state, caller)
            || state.transient.observes_branch()
            || state.transient.pending_projection()
        {
            return None;
        }
        let assignments = self
            .checked_arm(|writes| can_commit_readers(state, caller, receiver, writes, reference))?;
        #[cfg(target_arch = "aarch64")]
        if let Some(words) = _words {
            let lanes = self.read_native(state, words)?;
            return self.publish_values(state, assignments, branch, due, |id| lanes.get(id));
        }
        let mut values = [Value::unit(); VALUES];
        self.plan.evaluate(state, &mut values, None, 0, None)?;
        self.publish_values(state, assignments, branch, due, |id| {
            values[usize::from(id)]
        })
    }

    // The linker retained final destinations, reaching drop sources and
    // late arm assignments separately. All reads must refer to the same
    // immutable versions even if the register has already been retired.
    fn publish_values(
        &self,
        state: &mut InterpreterState,
        assignments: &[(Reg, Id)],
        branch: u64,
        due: u64,
        read: impl Fn(Id) -> Value,
    ) -> Maybe<()> {
        let condition = read(self.test);
        if !condition.is_bool() || condition.as_bool() != self.required {
            return None;
        }
        for drop in &self.drops {
            let value = read(drop.source?);
            if !(if drop.float {
                value.is_float()
            } else {
                value.is_inline_int()
            }) {
                return None;
            }
        }
        if !may_publish(state, state.global_instruction_count, due) {
            return None;
        }
        let base = state.reg_base();
        self.plan
            .publish_frame(&mut state.registers, base, &self.drops, &read);
        state.global_instruction_count = branch;
        state.call_stack.set_pc(self.arm_pc);
        transient::conditional_edge(state, self.plan.resume, self.arm_pc);
        for &(dst, id) in assignments {
            data_movement::set_constant(state, dst, read(id));
        }
        state.global_instruction_count = due;
        state.call_stack.set_pc(self.next_pc);
        Some(())
    }
}

// Validate the destination against the original forward wire, including
// skipped operands. Neither a binding nor a call witness can straddle it.
fn successors(code: &[u8], end: usize, offset: i32, op: Opcode) -> Maybe<[u32; 2]> {
    let target = end.checked_add(usize::try_from(offset).ok()?)?;
    if target <= end || target >= code.len() {
        return None;
    }
    let mut cursor = end;
    for _ in 0..=STEPS {
        let start = cursor;
        let inst = decode_instruction(code, &mut cursor).ok()?;
        if cursor <= start
            || cursor > code.len()
            || matches!(
                inst,
                I::BindMethodReceiver { .. }
                    | I::BindProtocolReceiver { .. }
                    | I::SetCallWitness { .. }
            )
        {
            return None;
        }
        if start == target {
            return Some(branch_arms(
                op,
                end.try_into().ok()?,
                target.try_into().ok()?,
            ));
        }
        if cursor > target {
            return None;
        }
    }
    None
}
