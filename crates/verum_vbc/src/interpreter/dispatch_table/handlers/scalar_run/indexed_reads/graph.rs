//! Acyclic scalar blocks between a proved projection and its own Bind.
//! The register file is the join. Only the taken block checks its operands,
//! and its entire exit (including the branch) is published or left unpaid.
use super::super::{cbgr, direct_call, may_publish, method_call};
mod closed;
mod observers;
use super::{
    DirectStores, ExtendedSubOpcode, I, Id, InterpreterState, Maybe, Opcode, Plan, Reg,
    RepeatedReads, STEPS, VALUES, Value, ValueDef, decode_instruction, transient,
};
pub(in crate::interpreter) use observers::{ObserverImage, run_observers};
use verum_common::List;

enum Exit {
    Next(u8),
    Branch {
        test: Id,
        arms: [u8; 2],
    },
    Call {
        site: direct_call::Site,
        next: u8,
    },
    Method {
        site: method_call::Site,
        next: Maybe<u8>,
    },
    LeaveUnless {
        test: Id,
        take: bool,
        other: u32,
        next: u8,
    },
    Back,
}

// Record the reaching value before the defining Unit kills its version.
// A missing lane is an input from the predecessor, never an ambient
// permission to destroy whatever was in the caller on entry.
#[derive(Clone, Copy)]
pub(super) struct Retirement {
    pub(super) reg: Reg,
    pub(super) source: Maybe<Id>,
    pub(super) float: bool,
}

struct Block {
    pc: u32,
    plan: Plan,
    drops: List<Retirement>,
    exit: Exit,
}

pub(super) struct Flow {
    header: u32,
    receiver: Reg,
    blocks: List<Block>,
    costs: [u16; 2],
    calls: bool,
    writes: bool,
    observer: Maybe<super::FunctionId>,
    // Only the private producer can stage the blocks past the last
    // obligation. The watched, physical path ends at the last CallM.
    observer_backedge: Maybe<(u8, u32)>,
    closed: Maybe<super::Heap<closed::Projection>>,
}

// Admit only simple operand encodings before entering the full decoder.
fn decode(code: &[u8], pc: &mut usize) -> Maybe<(Opcode, I)> {
    let op = Opcode::from_byte(*code.get(*pc)?)?;
    match op {
        Opcode::Extended => {
            let sub = *code.get(*pc + 1)?;
            let mut at = *pc + 2;
            if sub == ExtendedSubOpcode::CloneTyped as u8 {
                crate::encoding::decode_reg(code, &mut at).ok()?;
            } else if sub != ExtendedSubOpcode::DropTyped as u8 {
                return None;
            }
            crate::encoding::decode_reg(code, &mut at).ok()?;
            if *code.get(at)? != crate::bytecode::CONCRETE_TYPE_TAG {
                return None;
            }
        }
        Opcode::Jmp
        | Opcode::JmpIf
        | Opcode::JmpNot
        | Opcode::CallM
        | Opcode::EqF
        | Opcode::NeF
        | Opcode::LtF
        | Opcode::LeF
        | Opcode::GtF
        | Opcode::GeF
        | Opcode::Call
        | Opcode::GetF
        | Opcode::GetE
        | Opcode::SetE
        | Opcode::Mov
        | Opcode::LoadI
        | Opcode::LoadK
        | Opcode::LoadUnit
        | Opcode::AddI
        | Opcode::SubI
        | Opcode::MulI
        | Opcode::EqI
        | Opcode::NeI
        | Opcode::AddF
        | Opcode::SubF
        | Opcode::MulF
        | Opcode::DivF => {}
        _ => return None,
    }
    Some((op, decode_instruction(code, pc).ok()?))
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
        // A direct call is a separate, independently charged transition.
        // Split before resolving branch indices, including a jump over calls.
        let mut calls = 0;
        if code
            .get(start..scope.close)?
            .contains(&(Opcode::Call as u8))
        {
            let mut pc = start;
            for _ in 0..(6 * (STEPS + 1)) {
                if pc >= scope.close {
                    break;
                }
                if decode(code, &mut pc)?.0 == Opcode::Call {
                    calls += 1;
                    if calls > 2 || pc > scope.close {
                        return None;
                    }
                    leaders.push(pc);
                }
            }
            if pc != scope.close {
                return None;
            }
            leaders.sort_unstable();
            leaders.dedup();
        }
        let mut blocks = List::with_capacity(leaders.len());
        let mut reads = false;
        let mut writes = false;
        let mut branches = 0;
        for (i, &entry) in leaders.iter().enumerate() {
            let successor = |target| {
                let index = leaders.iter().position(|&at| at == target)?;
                (index > i).then_some(index as u8)
            };
            let mut plan = Plan {
                cursor: Some(scope.receiver),
                ..Plan::default()
            };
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
                let (op, inst) = decode(code, &mut pc)?;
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
                    I::Call { dst, func_id, args } => {
                        if limit != Some(pc) {
                            return None;
                        }
                        let site = direct_call::Site::link(
                            here,
                            pc,
                            dst,
                            func_id,
                            args,
                            slots,
                            scope.receiver,
                        )?;
                        break Exit::Call {
                            site,
                            next: successor(pc)?,
                        };
                    }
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
                        {
                            return None;
                        }
                        plan.append(op, inst, slots, &mut carrier, Some(&mut drops))?;
                        reads |= op == Opcode::GetE;
                        writes |= op == Opcode::SetE;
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
        if !reads && !writes {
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
                    Exit::Call { next, .. } => {
                        *cost += 1;
                        next
                    }
                    Exit::Method { .. } | Exit::LeaveUnless { .. } => return None,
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
            calls: calls != 0,
            writes,
            observer: None,
            observer_backedge: None,
            closed: None,
        })
    }

    pub(super) fn paths(&self, header: u32, receiver: Reg) -> Maybe<[u16; 2]> {
        (!self.calls && self.header == header && self.receiver == receiver).then_some(self.costs)
    }
}

#[inline(never)]
pub(super) fn run(
    state: &mut InterpreterState,
    base: u32,
    index: u8,
    mut reads: Maybe<&mut RepeatedReads>,
) {
    let index = usize::from(index);
    let flow = &state.transient.indexed_reads.graphs[index];
    if state.transient.observes_branch() != flow.observer.is_some() || reads.is_some() && flow.calls
    {
        return;
    }
    let mut values = [Value::unit(); VALUES];
    let mut at = 0;
    loop {
        let flow = &state.transient.indexed_reads.graphs[index];
        let block = &flow.blocks[at];
        let count = state.global_instruction_count;
        let Some(due) = count.checked_add(u64::from(block.plan.steps)) else {
            return;
        };
        if state.config.max_instructions != 0 && due > state.config.max_instructions {
            return;
        }
        if block.plan.stores != 0 {
            // The live VM owns all addresses. Leave the entire block at
            // its first opcode on any miss, even after staging other stores.
            let cursor = state.get_reg(flow.receiver);
            if DirectStores::run(state, cursor, reads.as_deref(), |s, batch| {
                let plan = &s.transient.indexed_reads.graphs[index].blocks[at].plan;
                plan.evaluate(s, &mut values, None, 0, Some(batch))?;
                may_publish(s, count, due).then_some(())
            })
            .is_none()
            {
                return;
            }
        } else {
            // A graph capable of writes never creates a cross-turn receipt.
            let sources = if flow.writes {
                None
            } else {
                reads.as_deref_mut()
            };
            if block
                .plan
                .evaluate(state, &mut values, sources, 0, None)
                .is_none()
                || !may_publish(state, count, due)
            {
                return;
            }
        }
        let flow = &state.transient.indexed_reads.graphs[index];
        let block = &flow.blocks[at];
        // A trivial retirement changes the generation even if a later
        // write replaces Unit. No references to this frame can be followed
        // by a block. Only the final versions are visible at its exit.
        for &Retirement { reg, .. } in &block.drops {
            cbgr::retire_register(&mut state.registers, base, reg);
        }
        for &(dst, id) in &block.plan.outputs {
            state.registers.set(base, dst, values[usize::from(id)]);
        }
        state.global_instruction_count = due;
        #[cfg(any(feature = "heap_census", feature = "dispatch_samples"))]
        if block.plan.stores != 0 {
            #[cfg(feature = "heap_census")]
            if let Some(frame) = state.call_stack.current() {
                let caller = frame.function;
                state
                    .heap
                    .census_iteration_probe(caller, block.pc, caller, "graph_store_block");
            }
            #[cfg(feature = "dispatch_samples")]
            crate::interpreter::samples::region("indexed_store");
        }
        let next = match block.exit {
            Exit::Next(n) => n,
            Exit::Branch { test, arms } => arms[usize::from(values[usize::from(test)].is_truthy())],
            Exit::Call { site, next } => {
                state.set_pc(site.pc());
                if !site.run(state) {
                    return;
                }
                next
            }
            Exit::Method { site, next } => {
                state.set_pc(site.pc());
                if site.run(state).is_none() {
                    return;
                }
                let Some(next) = next else {
                    return;
                };
                if !state.transient.observes_branch() {
                    return;
                }
                next
            }
            Exit::LeaveUnless {
                test,
                take,
                other,
                next,
            } => {
                if values[usize::from(test)].is_truthy() != take {
                    state.set_pc(other);
                    return;
                }
                next
            }
            Exit::Back => {
                state.call_stack.set_pc(flow.header);
                #[cfg(feature = "dispatch_samples")]
                crate::interpreter::samples::region("indexed_cycle");
                return;
            }
        };
        at = usize::from(next);
        state
            .call_stack
            .set_pc(state.transient.indexed_reads.graphs[index].blocks[at].pc);
    }
}
