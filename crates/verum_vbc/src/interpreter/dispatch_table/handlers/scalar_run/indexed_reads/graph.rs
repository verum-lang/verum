//! Acyclic scalar blocks between a proved projection and its own Bind.
//! The register file is the join. Only the taken block checks its operands,
//! and its entire exit (including the branch) is published or left unpaid.
use super::super::{cbgr, direct_call, may_publish, method_call};
mod closed;
mod observers;
mod readers;
pub(crate) use readers::ReaderEdge;
use super::{
    DirectStores, ExtendedSubOpcode, I, Id, InterpreterState, Maybe, Opcode, Plan, Reg,
    RepeatedReads, STEPS, VALUES, Value, ValueDef, decode_instruction, transient,
};
pub(in crate::interpreter) use observers::{ObserverImage, run_observers};
use verum_common::List;

// One terminal edge per block. The preview carries no addresses and no
// permission to publish. Only a successfully sealed owner pays these visits.
#[cfg(feature = "heap_census")]
pub(super) type TerminalCalls =
    [Maybe<(u32, crate::module::FunctionId, &'static str, u64)>; closed::BLOCKS];

// Both graph-local block indices and physical wire exits use false / true order.
fn branch_arms<T>(op: Opcode, fallthrough: T, target: T) -> [T; 2] {
    if op == Opcode::JmpNot {
        [target, fallthrough]
    } else {
        [fallthrough, target]
    }
}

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
    // Static operand ordinals, independent of a later physical binding.
    // Observers have no closed projection and use an empty range.
    positions: std::ops::Range<u16>,
    plan: Plan,
    drops: List<Retirement>,
    exit: Exit,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Calls {
    None,
    Ordinary,
    // A CallM on the virtual producer path cannot run a partial prefix.
    // A physical observer has its own watch and ordinary dispatch path.
    PrivateMethods,
}

pub(super) struct Flow {
    header: u32,
    receiver: Reg,
    blocks: List<Block>,
    costs: [u16; 2],
    calls: Calls,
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
        | Opcode::ModI
        | Opcode::CvtIF
        | Opcode::EqI
        | Opcode::NeI
        | Opcode::AddF
        | Opcode::SubF
        | Opcode::MulF
        | Opcode::DivF
        | Opcode::NegF
        | Opcode::AbsF => {}
        _ => return None,
    }
    Some((op, decode_instruction(code, pc).ok()?))
}

impl Plan {
    fn publish_frame(
        &self,
        registers: &mut crate::interpreter::RegisterFile,
        base: u32,
        drops: &[Retirement],
        value: impl Fn(Id) -> Value,
    ) {
        // A trivial retirement changes the generation even if a later
        // write replaces Unit. No references to this frame can be followed
        // by a block. Only the final versions are visible at its exit.
        for &Retirement { reg, .. } in drops {
            cbgr::retire_register(registers, base, reg);
        }
        for &(dst, id) in &self.outputs {
            registers.set(base, dst, value(id));
        }
    }
}

impl Block {
    #[inline]
    fn row(&self, wide: bool) -> std::ops::Range<usize> {
        if wide {
            usize::from(self.positions.start)..usize::from(self.positions.end)
        } else {
            0..0
        }
    }

    /// Only a linked block can keep an untagged intermediate.
    /// Mov and identity clones share their source number. A single observed
    /// alias therefore vetoes the entire version, including a retired copy.
    /// Also count entry definitions while walking the block. Distinct value
    /// numbers for one physical register need separate operand positions.
    fn classify_integers(plan: &mut Plan, drops: &[Retirement]) -> Maybe<usize> {
        let mut inputs = 0;
        if plan.cursor.is_none() {
            return None;
        }
        let bit = |id: Id| 1u64 << id;
        let mut arithmetic = 0u64;
        let mut consumed = 0u64;
        let mut observed = 0u64;
        for (i, def) in plan.values.iter().enumerate() {
            match *def {
                ValueDef::Arithmetic(_, a, b) => {
                    arithmetic |= 1u64 << i;
                    consumed |= bit(a.0) | bit(b.0);
                }
                ValueDef::IntToFloat(a) => consumed |= bit(a.0),
                ValueDef::Read(_, idx, _) => observed |= bit(idx.0),
                ValueDef::Equal(a, b, _) => observed |= bit(a.0) | bit(b.0),
                ValueDef::FloatArithmetic(op) => {
                    for src in op.inputs() {
                        observed |= bit(src);
                    }
                }
                ValueDef::FloatTest(_, a, b) => {
                    observed |= bit(a) | bit(b);
                }
                // A staged store observes both reaching versions immediately.
                // They can be overwritten or absent at the exit and still feed
                // a later GetE through an alias of the same backing.
                ValueDef::Store(_, idx, source, _) => observed |= bit(idx.0) | bit(source),
                ValueDef::IntegerInput(_) | ValueDef::Input(_) => inputs += 1,
                ValueDef::Field(_)
                | ValueDef::Literal(_)
                | ValueDef::NumericConstant(_)
                | ValueDef::Unit => {}
            }
        }
        // Every register seen at a join, branch or call has a tagged version.
        // DropTyped consumes its earlier version even if the slot is rebound.
        for &(_, id) in &plan.outputs {
            observed |= bit(id);
        }
        for source in drops.iter().filter_map(|drop| drop.source) {
            observed |= bit(source);
        }
        plan.private_integers = arithmetic & consumed & !observed;
        Some(inputs)
    }
}

impl Flow {
    /// Authenticate the graph against the independent last-use walk.
    /// Only the owner preflight can consume this edge. A linear read
    /// prefix, a physical observer and an ordinary call are insufficient.
    fn checked_methods(
        &self,
        resumes: [u16; 2],
        skip: Maybe<(u16, u16)>,
    ) -> Maybe<()> {
        if self.calls != Calls::PrivateMethods || self.closed.is_none() {
            return None;
        }
        let mut expected = resumes.into_iter().filter(|&pc| pc != 0);
        let mut branch = skip;
        for (index, block) in self.blocks.iter().enumerate() {
            match block.exit {
                Exit::Method { next: Some(next), .. } => {
                    // link only splits a method at its exact post-operand PC.
                    if self.blocks.get(usize::from(next))?.pc != u32::from(expected.next()?) {
                        return None;
                    }
                }
                Exit::Branch { arms: [a, b], .. } if index == 0 => {
                    // Both leaders are forward. The lower one is the PC
                    // after the conditional, even for inverted polarity.
                    let (from, to) = branch.take()?;
                    if self.blocks.get(usize::from(a.min(b)))?.pc != u32::from(from)
                        || self.blocks.get(usize::from(a.max(b)))?.pc != u32::from(to)
                    {
                        return None;
                    }
                }
                Exit::LeaveUnless { other, next, .. } if skip.is_none() && resumes[1] != 0 => {
                    // A side exit is permitted only after a confirmed call.
                    // The taken edge must reach the next linked block.
                    if !matches!(self.blocks.get(index.checked_sub(1)?)?.exit,
                        Exit::Method { next: Some(n), .. } if usize::from(n) == index)
                        || usize::from(next) != index + 1
                        || other <= block.pc
                        || other >= self.blocks.get(index + 1)?.pc
                    {
                        return None;
                    }
                }
                Exit::Next(_) if skip.is_some() => {}
                Exit::Back => {}
                _ => return None,
            }
        }
        (branch.is_none() && expected.next().is_none()).then_some(())
    }

    #[cold]
    pub(super) fn link(
        code: &[u8],
        start: usize,
        slots: u16,
        scope: transient::Cycle,
    ) -> Maybe<Self> {
        // A single diamond, or a chain of guarded method continuations.
        // Body has already checked every real target and exceptional edge.
        let mut leaders = scope.leaders;
        let exits = scope.exits;
        if start <= scope.header
            || start > scope.close
            || slots > Reg::MAX + 1
            || leaders.len() > 3
            || exits.len() > 2
            || leaders.iter().any(|&pc| pc <= start || pc > scope.close)
        {
            return None;
        }
        leaders.insert(0, start);
        // A call is a separate, independently charged transition.
        // Split before resolving branch indices, including a jump over calls.
        let region = code.get(start..scope.close)?;
        let mut calls = 0;
        let mut methods = 0;
        if region.contains(&(Opcode::Call as u8)) || region.contains(&(Opcode::CallM as u8)) {
            let mut pc = start;
            for _ in 0..(6 * (STEPS + 1)) {
                if pc >= scope.close {
                    break;
                }
                let here = pc;
                let op = decode(code, &mut pc)?.0;
                if let Some(edge) = exits.iter().find(|e| e.branch == here) {
                    // The side arm stays in the VM, including its cleanup
                    // instructions. Verify the branch operand again below.
                    if !matches!(op, Opcode::JmpIf | Opcode::JmpNot)
                        || edge.fallthrough != pc
                        || edge.continuation <= pc
                        || edge.continuation > scope.close
                    {
                        return None;
                    }
                    pc = edge.continuation;
                }
                if matches!(op, Opcode::Call | Opcode::CallM) {
                    calls += 1;
                    methods += usize::from(op == Opcode::CallM);
                    if calls > 2 || pc > scope.close {
                        return None;
                    }
                    leaders.push(pc);
                }
            }
            if pc != scope.close || (methods != 0 && methods != calls) {
                return None;
            }
            leaders.sort_unstable();
            leaders.dedup();
        }
        let mut blocks = List::with_capacity(leaders.len());
        let mut reads = false;
        let mut writes = false;
        let mut branches = 0;
        let mut guards = exits.iter().peekable();
        let mut position = 0u16;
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
            let mut call_operands = 0;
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
                        call_operands = 1 + usize::from(args.count);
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
                    I::CallM { .. } => {
                        if limit != Some(pc) {
                            return None;
                        }
                        let site = method_call::Site::link(here, pc, inst, slots, scope.receiver)?;
                        call_operands = 2; // destination and by-value receiver
                        break Exit::Method {
                            site,
                            next: Some(successor(pc)?),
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
                        let target = pc.checked_add_signed(offset as isize)?;
                        if let Some(edge) = guards.next_if(|e| e.branch == here) {
                            if methods != 2
                                || branches != 0
                                || edge.fallthrough != pc
                                || edge.continuation != target
                                || limit != Some(target)
                                || !matches!(plan.values[usize::from(test)], ValueDef::FloatTest(..))
                            {
                                return None;
                            }
                            plan.steps += 1;
                            break Exit::LeaveUnless {
                                test,
                                take: op == Opcode::JmpIf,
                                other: pc.try_into().ok()?,
                                next: successor(target)?,
                            };
                        }
                        if !matches!(plan.values[usize::from(test)], ValueDef::Equal(..))
                            || limit != Some(pc)
                            || branches != 0
                            || !exits.is_empty()
                        {
                            return None;
                        }
                        branches += 1;
                        let arms = branch_arms(op, successor(pc)?, successor(target)?);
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
            let inputs = Block::classify_integers(&mut plan, &drops)?;
            let count = inputs + drops.len() + plan.outputs.len() + call_operands;
            let end = position.checked_add(u16::try_from(count).ok()?)?;
            blocks.push(Block {
                pc: entry.try_into().ok()?,
                positions: position..end,
                plan,
                drops,
                exit,
            });
            position = end;
        }
        if guards.next().is_some() || (!reads && !writes) || (methods != 0 && writes) {
            return None;
        }
        // Edges are strictly forward except Back. Count original instructions,
        // including the projection move but no implicit fallthrough charge.
        let mut costs = [1u16; 2];
        let mut reached = 0u8;
        for (choice, cost) in costs.iter_mut().enumerate() {
            let mut at = 0;
            let mut taken = 0;
            loop {
                reached |= 1 << at;
                let block = blocks.get(at)?;
                *cost += u16::from(block.plan.steps);
                at = usize::from(match block.exit {
                    Exit::Next(n) => n,
                    Exit::Branch { arms, .. } => arms[choice],
                    Exit::Call { next, .. }
                    | Exit::Method {
                        next: Some(next), ..
                    } => {
                        *cost += 1;
                        taken += 1;
                        next
                    }
                    Exit::LeaveUnless { next, .. } if methods == 2 => next,
                    Exit::Method { .. } | Exit::LeaveUnless { .. } => return None,
                    Exit::Back => break,
                });
            }
            // One checked arm can skip one method. Never speculate a
            // subset of a chain of method obligations.
            if methods > 1 && taken != methods {
                return None;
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
            calls: match (calls, methods) {
                (0, _) => Calls::None,
                (_, 0) => Calls::Ordinary,
                _ => Calls::PrivateMethods,
            },
            writes,
            observer: None,
            observer_backedge: None,
            closed: None,
        })
    }

    pub(super) fn covers_linear_tail(&self) -> bool {
        self.calls == Calls::None && self.closed.is_some()
    }

    pub(super) fn paths(&self, header: u32, receiver: Reg) -> Maybe<[u16; 2]> {
        (self.calls == Calls::None && self.header == header && self.receiver == receiver)
            .then_some(self.costs)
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
    if flow.calls == Calls::PrivateMethods
        || state.transient.observes_branch() != flow.observer.is_some()
        || reads.is_some() && flow.calls != Calls::None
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
        block
            .plan
            .publish_frame(&mut state.registers, base, &block.drops, |id| {
                values[usize::from(id)]
            });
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

#[cfg(test)]
#[path = "../../../../../../tests/interpreter/indexed_wide.rs"]
mod indexed_wide;
