//! Acyclic scalar blocks between a proved projection and its own Bind.
//! The register file is the join. Only the taken block checks its operands,
//! and its entire exit (including the branch) is published or left unpaid.
use super::super::{cbgr, may_publish};
use super::{
    I, Id, InterpreterState, Maybe, Opcode, Plan, Reg, RepeatedReads, STEPS, VALUES, Value,
    ValueDef, decode_instruction, transient,
};
use verum_common::List;

enum Exit {
    Next(u8),
    Branch { test: Id, arms: [u8; 2] },
    Back,
}

struct Block {
    pc: u32,
    plan: Plan,
    drops: List<Reg>,
    exit: Exit,
}

pub(super) struct Flow {
    header: u32,
    receiver: Reg,
    blocks: List<Block>,
    costs: [u16; 2],
}

impl Flow {
    #[cold]
    pub(super) fn link(
        code: &[u8],
        start: usize,
        slots: u16,
        scope: transient::Cycle,
    ) -> Maybe<Self> {
        // A single conditional, its two arms and a common suffix at most.
        // Body has already checked every real target and exceptional edge.
        let mut leaders = scope.leaders;
        if start <= scope.header
            || start > scope.close
            || slots > Reg::MAX + 1
            || leaders.len() > 3
            || leaders.iter().any(|&pc| pc <= start || pc > scope.close)
        {
            return None;
        }
        leaders.insert(0, start);
        let mut blocks = List::with_capacity(leaders.len());
        let mut reads = false;
        let mut branches = 0;
        for (i, &entry) in leaders.iter().enumerate() {
            let successor = |target| {
                let index = leaders.iter().position(|&at| at == target)?;
                (index > i).then_some(index as u8)
            };
            let mut plan = Plan::default();
            let mut drops = List::new();
            let mut carrier = None;
            let mut pc = entry;
            let limit = leaders.get(i + 1).copied();
            let exit = loop {
                if limit == Some(pc) {
                    break Exit::Next(successor(pc)?);
                }
                if pc > scope.close || limit.is_some_and(|end| pc > end) {
                    return None;
                }
                let here = pc;
                let op = Opcode::from_byte(*code.get(pc)?)?;
                let inst = decode_instruction(code, &mut pc).ok()?;
                if here == scope.close {
                    let I::Jmp { offset } = inst else {
                        return None;
                    };
                    if pc.checked_add_signed(offset as isize)? != scope.header || limit.is_some() {
                        return None;
                    }
                    plan.steps += 1;
                    break Exit::Back;
                }
                match inst {
                    I::Jmp { offset } => {
                        if limit != Some(pc) {
                            return None;
                        }
                        plan.steps += 1;
                        break Exit::Next(successor(pc.checked_add_signed(offset as isize)?)?);
                    }
                    I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                        let test = plan.current(cond)?;
                        if !matches!(plan.values[usize::from(test)], ValueDef::Equal(..))
                            || limit != Some(pc)
                            || branches != 0
                        {
                            return None;
                        }
                        branches += 1;
                        let mut arms = [
                            successor(pc)?,
                            successor(pc.checked_add_signed(offset as isize)?)?,
                        ];
                        if op == Opcode::JmpNot {
                            arms.swap(0, 1);
                        }
                        plan.steps += 1;
                        break Exit::Branch { test, arms };
                    }
                    _ => {
                        if usize::from(plan.steps) == STEPS
                            || (op == Opcode::GetF && carrier.is_some())
                            || !matches!(
                                op,
                                Opcode::GetF
                                    | Opcode::GetE
                                    | Opcode::Mov
                                    | Opcode::LoadI
                                    | Opcode::LoadUnit
                                    | Opcode::AddI
                                    | Opcode::SubI
                                    | Opcode::MulI
                                    | Opcode::EqI
                                    | Opcode::NeI
                                    | Opcode::AddF
                                    | Opcode::SubF
                                    | Opcode::MulF
                                    | Opcode::DivF
                                    | Opcode::Extended
                            )
                        {
                            return None;
                        }
                        plan.append(op, inst, slots, &mut carrier, Some(&mut drops))?;
                        reads |= op == Opcode::GetE;
                    }
                }
            };
            if carrier.is_some() || plan.current(scope.receiver).is_some() {
                return None;
            }
            blocks.push(Block {
                pc: entry.try_into().ok()?,
                plan,
                drops,
                exit,
            });
        }
        if !reads {
            return None;
        }
        // Edges are strictly forward except Back. Count original instructions,
        // including the projection move but no implicit fallthrough charge.
        let mut costs = [1u16; 2];
        let mut reached = 0u8;
        for (choice, cost) in costs.iter_mut().enumerate() {
            let mut at = 0;
            loop {
                reached |= 1 << at;
                let block = blocks.get(at)?;
                *cost += u16::from(block.plan.steps);
                at = usize::from(match block.exit {
                    Exit::Next(n) => n,
                    Exit::Branch { arms, .. } => arms[choice],
                    Exit::Back => break,
                });
            }
        }
        if reached != (1u8 << blocks.len()) - 1 {
            return None;
        }
        Some(Self {
            header: scope.header.try_into().ok()?,
            receiver: scope.receiver,
            blocks,
            costs,
        })
    }

    pub(super) fn paths(&self, header: u32, receiver: Reg) -> Maybe<[u16; 2]> {
        (self.header == header && self.receiver == receiver).then_some(self.costs)
    }
}

#[inline(never)]
pub(super) fn run(
    state: &mut InterpreterState,
    base: u32,
    index: u8,
    mut reads: Maybe<&mut RepeatedReads>,
) {
    if state.transient.observes_branch() {
        return;
    }
    let flow = &state.transient.indexed_reads.graphs[usize::from(index)];
    let mut values = [Value::unit(); VALUES];
    let mut block = &flow.blocks[0];
    loop {
        let count = state.global_instruction_count;
        let Some(due) = count.checked_add(u64::from(block.plan.steps)) else {
            return;
        };
        if (state.config.max_instructions != 0 && due > state.config.max_instructions)
            || block
                .plan
                .evaluate(state, &mut values, reads.as_deref_mut(), 0)
                .is_none()
            || !may_publish(&state.config, state.dispatch_deadline, count, due)
        {
            return;
        }
        // A trivial retirement changes the generation even if a later
        // write replaces Unit. No references to this frame can be followed
        // by a block. Only the final versions are visible at its exit.
        for &reg in &block.drops {
            cbgr::retire_register(&mut state.registers, base, reg);
        }
        for &(dst, id) in &block.plan.outputs {
            state.registers.set(base, dst, values[usize::from(id)]);
        }
        state.global_instruction_count = due;
        let next = match block.exit {
            Exit::Next(n) => n,
            Exit::Branch { test, arms } => arms[usize::from(values[usize::from(test)].is_truthy())],
            Exit::Back => {
                state.call_stack.set_pc(flow.header);
                #[cfg(feature = "dispatch_samples")]
                crate::interpreter::samples::region("indexed_cycle");
                return;
            }
        };
        block = &flow.blocks[usize::from(next)];
        state.call_stack.set_pc(block.pc);
    }
}
