//! A materialized projection keeps its watch until the actual selected
//! method discharges it. Link only the acyclic interval proved by the
//! consumer, ending at the last method. All exits use ordinary wire PCs.
use super::super::{
    Cache, FunctionId, I, InterpreterState, Maybe, Opcode, Plan, Reg, STEPS, ValueDef, VbcModule,
};
use super::{Block, Exit, Flow, decode, method_call};
use verum_common::List;

impl Cache {
    #[cold]
    pub(in crate::interpreter) fn link_observers(
        &mut self,
        module: &VbcModule,
        caller: FunctionId,
        start: u32,
        owner: Reg,
        resumes: &[u16],
        header: Maybe<u32>,
    ) -> Maybe<u8> {
        let f = module.get_function(caller)?;
        let off = f.bytecode_offset as usize;
        let code = module
            .bytecode
            .get(off..off.checked_add(f.bytecode_length as usize)?)?;
        let index = u8::try_from(self.graphs.len()).ok()?;
        if resumes.is_empty()
            || resumes.len() > preview::METHOD_LIMIT
            || resumes[0] == 0
            || resumes.windows(2).any(|w| w[0] >= w[1])
            || owner.0 >= f.register_count
            || f.register_count > Reg::MAX + 1
        {
            return None;
        }
        let mut blocks = List::new();
        let mut pc = start as usize;
        let mut method = 0;
        let mut reads = false;
        let mut branched = false;
        loop {
            let resume = usize::from(*resumes.get(method)?);
            let entry = u32::try_from(pc).ok()?;
            let mut plan = Plan::default();
            let mut drops = List::new();
            let mut carrier = None;
            let next = u8::try_from(blocks.len() + 1).ok()?;
            let exit = loop {
                if pc >= resume {
                    return None;
                }
                let here = pc;
                let (op, inst) = decode(code, &mut pc)?;
                match inst {
                    I::CallM { .. } => {
                        if pc != resume || carrier.is_some() {
                            return None;
                        }
                        let site =
                            method_call::Site::link(here, pc, inst, f.register_count, owner)?;
                        method += 1;
                        let more = method < resumes.len();
                        branched = false;
                        break Exit::Method {
                            site,
                            next: more.then_some(next),
                        };
                    }
                    I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                        // A single forward arm can lead to the next obligation.
                        // An early exit retains the outstanding ordinary watch.
                        let target = pc.checked_add_signed(offset as isize)?;
                        let test = plan.current(cond)?;
                        if branched
                            || method == 0
                            || target <= pc
                            || target >= resume
                            || carrier.is_some()
                            || !matches!(plan.values[usize::from(test)], ValueDef::FloatTest(..))
                        {
                            return None;
                        }
                        branched = true;
                        plan.steps += 1;
                        let other = u32::try_from(pc).ok()?;
                        pc = target;
                        break Exit::LeaveUnless {
                            test,
                            take: op == Opcode::JmpIf,
                            other,
                            next,
                        };
                    }
                    I::SetE { .. } => return None,
                    _ => {
                        if usize::from(plan.steps) == STEPS
                            || op == Opcode::GetF && carrier.is_some()
                        {
                            return None;
                        }
                        plan.append(op, inst, f.register_count, &mut carrier, Some(&mut drops))?;
                        reads |= op == Opcode::GetE;
                    }
                }
            };
            // The consumer walk proved no explicit use of the watched
            // register. Also refuse to overwrite it or follow it as an owner.
            if plan.current(owner).is_some()
                || plan.owners.iter().any(|o| o.root() == owner)
                || plan.values.iter().any(
                    |v| matches!(v, ValueDef::Input(r) | ValueDef::IntegerInput(r) if *r == owner),
                )
            {
                return None;
            }
            let done = matches!(exit, Exit::Method { next: None, .. });
            blocks.push(Block {
                pc: entry,
                positions: 0..0,
                plan,
                drops,
                exit,
            });
            if done {
                break;
            }
        }
        if !reads {
            return None;
        }
        let observer_backedge = header.filter(|&h| h < start).and_then(|h| {
            let count = blocks.len();
            if link_return(&mut blocks, code, pc, f.register_count, owner, h).is_some() {
                Some((u8::try_from(count).ok()?, h))
            } else {
                blocks.truncate(count);
                None
            }
        });
        self.graphs.push(Flow {
            header: start,
            receiver: owner,
            blocks,
            costs: [0; 2],
            calls: super::Calls::Ordinary,
            writes: false,
            observer: Some(caller),
            observer_backedge,
            closed: None,
        });
        Some(index)
    }
}

/// Called only after transient::observers authenticates the live owner,
/// current frame, charged PC and unobserved execution mode.
pub(in crate::interpreter) fn run_observers(state: &mut InterpreterState, index: u8) {
    let Some(flow) = state.transient.indexed_reads.graphs.get(usize::from(index)) else {
        return;
    };
    let Some(frame) = state.call_stack.current() else {
        return;
    };
    if flow.observer != Some(frame.function)
        || frame.pc != flow.header
        || state.transient.watched_result() != Some(flow.receiver)
        || state.config.typed_copy_limits.max_work == 0
        || !state
            .transient
            .local_lists
            .permits_numeric_graph(state, None)
    {
        return;
    }
    super::run(state, frame.reg_base, index, None);
}

/// Extend a private trace along a single taken path to its own header.
/// Forward edges retain SSA versions. A failing branch invalidates the
/// entire preview, including its calls. No writes, loans or additional
/// calls are permitted after the last observed method.
fn link_return(
    blocks: &mut List<Block>,
    code: &[u8],
    mut pc: usize,
    slots: u16,
    owner: Reg,
    header: u32,
) -> Maybe<()> {
    let mut remaining = STEPS;
    loop {
        let entry = u32::try_from(pc).ok()?;
        let mut plan = Plan::default();
        let mut drops = List::new();
        let exit = loop {
            remaining = remaining.checked_sub(1)?;
            let (op, inst) = decode(code, &mut pc)?;
            match inst {
                I::Jmp { offset } => {
                    let target = pc.checked_add_signed(offset as isize)?;
                    plan.steps += 1;
                    if target == header as usize {
                        break Exit::Back;
                    }
                    if target <= pc {
                        return None;
                    }
                    pc = target;
                }
                I::JmpIf { cond, offset } | I::JmpNot { cond, offset } => {
                    let test = plan.current(cond)?;
                    if offset <= 0
                        || !matches!(
                            plan.values[usize::from(test)],
                            ValueDef::FloatTest(..) | ValueDef::Equal(..)
                        )
                    {
                        return None;
                    }
                    plan.steps += 1;
                    let other = u32::try_from(pc).ok()?;
                    pc = pc.checked_add_signed(offset as isize)?;
                    break Exit::LeaveUnless {
                        test,
                        take: op == Opcode::JmpIf,
                        other,
                        next: u8::try_from(blocks.len() + 1).ok()?,
                    };
                }
                I::GetF { .. } | I::GetE { .. } | I::SetE { .. } => return None,
                _ => plan.append(op, inst, slots, &mut None, Some(&mut drops))?,
            }
        };
        if plan.current(owner).is_some()
            || plan
                .values
                .iter()
                .any(|v| matches!(v, ValueDef::Input(r) | ValueDef::IntegerInput(r) if *r == owner))
        {
            return None;
        }
        let done = matches!(exit, Exit::Back);
        blocks.push(Block {
            pc: entry,
            positions: 0..0,
            plan,
            drops,
            exit,
        });
        if done {
            return Some(());
        }
    }
}

mod preview;
pub(in crate::interpreter) use preview::ObserverImage;
