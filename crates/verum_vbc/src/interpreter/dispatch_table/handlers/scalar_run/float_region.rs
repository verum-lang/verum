//! Bounded register expressions at an exact function and byte PC. No value,
//! register address or dynamic witness lives beyond one execution. The
//! enclosing scalar window still owns all ordinary and failed-guard paths.
use super::{InterpreterState, Opcode, POLL_MASK, Reg, TypeId, TypeRef, Value, cbgr, float_arith};
use crate::{
    instruction::ExtendedSubOpcode,
    interpreter::{RegisterFile, transient},
    module::FunctionId,
};
use smallvec::SmallVec;
use verum_common::{Heap, List, Maybe};

const STEPS: usize = 16;
const SITES: usize = 32;
const EMPTY: u8 = u8::MAX;
const _: () = assert!(2 * STEPS < EMPTY as usize && 2 * STEPS <= POLL_MASK as usize);

// A hint only. On short pairs the existing window does less work than a
// lookup. The cold decoder independently checks every wire operand.
#[inline(always)]
pub(super) fn candidate(code: &[u8], pc: usize) -> bool {
    let float = |op| (Opcode::AddF as u8..=Opcode::DivF as u8).contains(&op);
    code.get(pc + 8).is_some_and(|&b| float(b)) && float(code[pc + 4])
}

#[derive(Clone, Copy)]
struct Step {
    op: Opcode,
    lhs: u8,
    rhs: u8,
}

#[derive(Default)]
struct Plan {
    inputs: SmallVec<[Reg; STEPS]>,
    operations: SmallVec<[Step; STEPS]>,
    outputs: SmallVec<[(Reg, u8); STEPS]>,
    drops: SmallVec<[Reg; STEPS]>,
    steps: u8,
    resume: u32,
}

impl Plan {
    // The lower half holds original inputs. A definition in the upper half
    // is immutable even if its physical destination is overwritten later.
    fn read(&mut self, locals: &mut [u8; 128], reg: u8) -> Maybe<u8> {
        let slot = &mut locals[usize::from(reg)];
        if *slot == EMPTY {
            if self.inputs.len() == STEPS {
                return None;
            }
            *slot = self.inputs.len() as u8;
            self.inputs.push(Reg(reg.into()));
        }
        Some(*slot)
    }

    // The first half contains the validated entry's input versions. Use the
    // same rounded operations both after dispatch and after a preceding read.
    #[inline]
    fn evaluate(&self, values: &mut [Value], first: usize) -> Maybe<()> {
        for (i, step) in self.operations.iter().enumerate() {
            values[first + i] = float_arith::direct_binary(
                step.op,
                values[usize::from(step.lhs)],
                values[usize::from(step.rhs)],
            )?;
        }
        Some(())
    }

    #[inline]
    fn publish(&self, registers: &mut RegisterFile, base: u32, values: &[Value]) {
        // Every scratch slot remains observable on exit. Retirements keep
        // their multiplicity and generation order.
        for &(reg, id) in &self.outputs {
            registers.set(base, reg, values[usize::from(id)]);
        }
        for &reg in &self.drops {
            cbgr::retire_register(registers, base, reg);
        }
    }
}

#[cold]
fn prepare(code: &[u8], mut pc: usize, slots: u16) -> Maybe<Plan> {
    let mut plan = Plan::default();
    let mut locals = [EMPTY; 128];
    let mut writes = 0_u128;
    let valid = |reg: u8| reg < 128 && u16::from(reg) < slots;
    while usize::from(plan.steps) < STEPS && pc < code.len() {
        let op = Opcode::from_byte(code[pc])?;
        match op {
            Opcode::AddF | Opcode::SubF | Opcode::MulF | Opcode::DivF if plan.drops.is_empty() => {
                let Some(&[dst, a, b]) = code.get(pc + 1..pc + 4) else {
                    return None;
                };
                if !(valid(dst) && valid(a) && valid(b)) {
                    return None;
                }
                let lhs = plan.read(&mut locals, a)?;
                let rhs = plan.read(&mut locals, b)?;
                locals[usize::from(dst)] = (STEPS + plan.operations.len()) as u8;
                writes |= 1_u128 << dst;
                plan.operations.push(Step { op, lhs, rhs });
                pc += 4;
            }
            Opcode::Mov if plan.drops.is_empty() => {
                let Some(&[dst, src]) = code.get(pc + 1..pc + 3) else {
                    return None;
                };
                if !(valid(dst) && valid(src)) {
                    return None;
                }
                let id = locals[usize::from(src)];
                // Only forward a region-produced number. Never turn a move
                // of an arbitrary incoming reference into a plain store.
                if id == EMPTY || usize::from(id) < STEPS {
                    break;
                }
                locals[usize::from(dst)] = id;
                writes |= 1_u128 << dst;
                pc += 3;
            }
            Opcode::Extended => {
                // The first retirement seals the expression: the remaining
                // suffix may only retire immediate slots and exit the block.
                let Some(&[sub, src, tag, ty]) = code.get(pc + 1..pc + 5) else {
                    break;
                };
                if sub != ExtendedSubOpcode::DropTyped as u8
                    || !valid(src)
                    || tag != crate::bytecode::CONCRETE_TYPE_TAG
                    || u32::from(ty) != TypeId::FLOAT.0
                    || !crate::drop_plan::has_trivial_cleanup(&TypeRef::Concrete(TypeId::FLOAT))
                {
                    break;
                }
                plan.drops.push(Reg(src.into()));
                writes &= !(1_u128 << src);
                pc += 5;
            }
            Opcode::Jmp => {
                let mut next = pc + 1;
                let delta = crate::bytecode::decode_branch_offset(code, &mut next).ok()?;
                pc = next.checked_add_signed(delta as isize)?;
                if pc > code.len() {
                    return None;
                }
                plan.steps += 1;
                break;
            }
            _ => break,
        }
        plan.steps += 1;
    }
    if plan.operations.len() < 4 {
        return None;
    }
    while writes != 0 {
        let dst = writes.trailing_zeros();
        plan.outputs.push((Reg(dst as u16), locals[dst as usize]));
        writes &= writes - 1;
    }
    plan.resume = pc.try_into().ok()?;
    Some(plan)
}

/// Optional edge from an indexed read. No register snapshot or borrowed list
/// survives the edge. The entry map is by value number, not by physical slot.
pub(super) struct Continuation {
    plan: Plan,
    first_input: usize,
    retained: usize,
}

impl Continuation {
    #[cold]
    pub(super) fn link<const LANES: usize>(
        code: &[u8],
        pc: usize,
        slots: u16,
        outputs: &mut [(Reg, u8)],
        first_input: usize,
    ) -> Maybe<Heap<Self>> {
        if !matches!(
            code.get(pc).and_then(|&b| Opcode::from_byte(b)),
            Some(Opcode::AddF | Opcode::SubF | Opcode::MulF | Opcode::DivF)
        ) || !candidate(code, pc)
        {
            return None;
        }
        let mut plan = prepare(code, pc, slots)?;
        // Rebase every operand into the caller's private lane file once.
        // An existing version is read in place. Append new inputs and results
        // strictly after the prefix so any failed operation leaves it intact.
        let mut remap = [EMPTY; 2 * STEPS];
        let mut next = first_input;
        let mut fresh = SmallVec::new();
        for (slot, &reg) in remap.iter_mut().zip(&plan.inputs) {
            *slot = if let Some(&(_, id)) = outputs.iter().find(|(dst, _)| *dst == reg) {
                id
            } else {
                fresh.push(reg);
                next += 1;
                u8::try_from(next - 1).ok()?
            };
        }
        if fresh.len() == plan.inputs.len() || next + plan.operations.len() > LANES {
            return None;
        }
        plan.inputs = fresh;
        for (i, step) in plan.operations.iter_mut().enumerate() {
            step.lhs = remap[usize::from(step.lhs)];
            step.rhs = remap[usize::from(step.rhs)];
            remap[STEPS + i] = u8::try_from(next + i).ok()?;
        }
        for (_, id) in &mut plan.outputs {
            *id = remap[usize::from(*id)];
        }
        // Prefix destinations are distinct. Partition once: a side exit
        // publishes all of them, a completed suffix needs just the front.
        let mut retained = 0;
        for i in 0..outputs.len() {
            let dst = outputs[i].0;
            if !plan.outputs.iter().any(|(r, _)| *r == dst) && !plan.drops.contains(&dst) {
                outputs.swap(retained, i);
                retained += 1;
            }
        }
        Some(Heap::new(Self {
            plan,
            first_input,
            retained,
        }))
    }

    pub(super) fn steps(&self) -> u64 {
        u64::from(self.plan.steps)
    }

    #[inline]
    pub(super) fn finish(
        &self,
        registers: &mut RegisterFile,
        base: u32,
        values: &mut [Value],
        outputs: &[(Reg, u8)],
    ) -> Maybe<u32> {
        for (slot, &reg) in values[self.first_input..].iter_mut().zip(&self.plan.inputs) {
            *slot = registers.get(base, reg);
        }
        self.plan
            .evaluate(values, self.first_input + self.plan.inputs.len())?;
        for &(dst, id) in &outputs[..self.retained] {
            registers.set(base, dst, values[usize::from(id)]);
        }
        self.plan.publish(registers, base, values);
        Some(self.plan.resume)
    }
}

struct Site {
    function: FunctionId,
    pc: usize,
    plan: Maybe<Heap<Plan>>,
}

// Sites are cleared by transient::Sites::admit. Cache both outcomes and
// decline collisions without repeating analysis or evicting warm sites.
#[derive(Default)]
pub(in crate::interpreter) struct Cache {
    sites: List<Maybe<Site>>,
}

impl Cache {
    #[inline]
    fn find(&mut self, function: FunctionId, pc: usize, code: &[u8], slots: u16) -> Maybe<&Plan> {
        if self.sites.is_empty() {
            self.sites.resize_with(SITES, || None);
        }
        let index = ((function.0 as usize).wrapping_mul(31) ^ pc ^ (pc >> 5)) % SITES;
        let site = self.sites[index].get_or_insert_with(|| Site {
            function,
            pc,
            plan: prepare(code, pc, slots).map(Heap::new),
        });
        if site.function != function || site.pc != pc {
            return None;
        }
        site.plan.as_deref()
    }
}

#[inline]
pub(super) fn run(state: &mut InterpreterState, code: &[u8], pc: usize, prefix: u64) -> bool {
    execute(state, code, pc, prefix).is_some()
}

fn execute(state: &mut InterpreterState, code: &[u8], pc: usize, prefix: u64) -> Maybe<()> {
    let frame = state.call_stack.current()?;
    let id = frame.function;
    if !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || state.config.count_instructions
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || !transient::verified_entry(state, id)
        || prefix >= super::WIDTH
    {
        return None;
    }
    let body = state.module.get_function(id)?;
    let start = body.bytecode_offset as usize;
    if frame.reg_count != body.register_count
        || !std::ptr::eq(
            code,
            state
                .module
                .bytecode
                .get(start..start.checked_add(body.bytecode_length as usize)?)?,
        )
    {
        return None;
    }
    let base = frame.reg_base;
    let plan = state
        .transient
        .float_regions
        .find(id, pc, code, frame.reg_count)?;
    let count = state.global_instruction_count;
    let extra = prefix + u64::from(plan.steps) - 1;
    let end = count.checked_add(extra)?;
    if count & POLL_MASK > POLL_MASK - extra
        || (state.config.max_instructions != 0 && end > state.config.max_instructions)
        || (!plan.drops.is_empty() && state.config.typed_copy_limits.max_work == 0)
    {
        return None;
    }

    // Each node produces exactly one rounded Value. Re-reading a boxed NaN,
    // reference, conversion or any other slow operand fails before publication.
    let mut values = [Value::unit(); 2 * STEPS];
    for (v, &src) in values.iter_mut().zip(&plan.inputs) {
        *v = state.registers.get(base, src);
    }
    plan.evaluate(&mut values, STEPS)?;
    plan.publish(&mut state.registers, base, &values);
    let resume = plan.resume;
    state.global_instruction_count = end;
    state.set_pc(resume);
    Some(())
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/float_region.rs"]
mod tests;
