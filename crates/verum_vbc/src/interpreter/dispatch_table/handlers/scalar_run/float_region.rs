//! Bounded register expressions at an exact function and byte PC. No value,
//! register address or dynamic witness lives beyond one execution. The
//! enclosing scalar window still owns all ordinary and failed-guard paths.
use super::{InterpreterState, Opcode, POLL_MASK, Reg, TypeId, TypeRef, Value, cbgr, float_arith};
#[cfg(test)]
use crate::module::FunctionId;
use crate::{
    encoding,
    instruction::{ExtendedSubOpcode, Instruction as I, UnaryFloatOp},
    interpreter::{RegisterFile, transient},
    module::{ConstId, Constant, VbcModule},
};
use smallvec::SmallVec;
use verum_common::{Heap, List, Maybe};

const STEPS: usize = 16;
const EMPTY: u8 = u8::MAX;
const _: () = assert!(STEPS <= u16::BITS as usize);
const _: () = assert!(2 * STEPS < EMPTY as usize && 2 * STEPS <= POLL_MASK as usize);

// A hint only. On short pairs the existing window does less work than a
// lookup. The cold decoder independently checks every wire operand.
#[inline(always)]
pub(super) fn candidate(code: &[u8], pc: usize) -> bool {
    let Some(bytes) = code.get(pc..) else {
        return false;
    };
    let width = |op| if op == Opcode::AbsF as u8 { 3usize } else { 4 };
    let float = |op| {
        (Opcode::AddF as u8..=Opcode::DivF as u8).contains(&op)
            || op == Opcode::NegF as u8
            || op == Opcode::AbsF as u8
    };
    let Some(&first) = bytes.first() else {
        return false;
    };
    let next = width(first);
    let Some(&second) = bytes.get(next) else {
        return false;
    };
    float(first) && float(second) && bytes.get(next + width(second)).is_some_and(|&b| float(b))
}

// References are version numbers, including when a destination overlaps an
// operand. The same node is used before and after rebasing a continuation.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum FloatOp {
    Binary(Opcode, u8, u8),
    Unary(UnaryFloatOp, u8),
}

impl FloatOp {
    pub(super) fn inputs(self) -> impl Iterator<Item = u8> {
        let (first, other) = match self {
            Self::Binary(_, a, b) => (a, Some(b)),
            Self::Unary(_, a) => (a, None),
        };
        std::iter::once(first).chain(other)
    }

    fn remap(self, lane: impl Fn(u8) -> u8) -> Self {
        match self {
            Self::Binary(op, a, b) => Self::Binary(op, lane(a), lane(b)),
            Self::Unary(op, a) => Self::Unary(op, lane(a)),
        }
    }

    #[inline]
    pub(super) fn evaluate(self, read: impl Fn(u8) -> Maybe<f64>) -> Maybe<f64> {
        Some(match self {
            Self::Binary(op, a, b) => float_arith::binary(op, read(a)?, read(b)?)?.0,
            Self::Unary(op, a) => float_arith::unary(op, read(a)?),
        })
    }
}

#[derive(Default)]
struct Plan {
    inputs: SmallVec<[Reg; STEPS]>,
    operations: SmallVec<[FloatOp; STEPS]>,
    outputs: SmallVec<[(Reg, u8); STEPS]>,
    drops: SmallVec<[Reg; STEPS]>,
    // Entry versions in the actual lane file, including forwarded reads.
    operands: u64,
    // Operation results consumed by arithmetic, even through a Mov.
    reused: u16,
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

    // The indexed continuation rebases versions into a different lane file.
    // Record only arithmetic uses: a terminal move can copy a boxed NaN.
    #[cold]
    fn bind_operands(&mut self, first: usize) -> Maybe<()> {
        self.operands = 0;
        self.reused = 0;
        for (i, step) in self.operations.iter().enumerate() {
            for lane in step.inputs() {
                if usize::from(lane) < first {
                    self.operands |= 1_u64.checked_shl(u32::from(lane))?;
                } else {
                    let producer = usize::from(lane) - first;
                    if producer >= i {
                        return None;
                    }
                    self.reused |= 1_u16 << producer;
                }
            }
        }
        Some(())
    }

    // Each entry version is checked once per visit. Each later operand
    // names a strictly earlier result in this same unpublished evaluation.
    #[inline]
    fn evaluate(&self, values: &mut [Value], first: usize) -> Maybe<()> {
        let mut pending = self.operands;
        while pending != 0 {
            let id = pending.trailing_zeros() as usize;
            pending &= pending - 1;
            float_arith::direct_operand(values[id])?;
        }
        for (i, step) in self.operations.iter().enumerate() {
            let n = step.evaluate(|id| Some(f64::from_bits(values[usize::from(id)].to_bits())))?;
            values[first + i] = if n.is_nan() {
                // Only NaNs can overlap VM tags. Preserve the exact Value
                // representation and decline an inadmissible re-read.
                let value = Value::from_f64(n);
                if self.reused & (1 << i) != 0 {
                    float_arith::direct_operand(value)?;
                }
                value
            } else {
                Value::from_bits(n.to_bits())
            };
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
fn prepare(code: &[u8], pc: usize, slots: u16) -> Maybe<Plan> {
    lower(code, pc, slots, None)
}

// A conversion continuation reads only the conversion and fresh literals.
// Ordinary regions still load inputs from the caller's register file.
#[cold]
fn lower(
    code: &[u8],
    mut pc: usize,
    slots: u16,
    mut conversion: Maybe<(Reg, &mut List<ConstId>)>,
) -> Maybe<Plan> {
    let mut plan = Plan::default();
    let mut locals = [EMPTY; 128];
    let mut writes = 0_u128;
    let valid = |reg: u8| reg < 128 && u16::from(reg) < slots;
    if let Some((dst, _)) = &conversion {
        if dst.0 >= slots || dst.0 >= 128 {
            return None;
        }
        plan.inputs.push(*dst);
        locals[usize::from(dst.0)] = 0;
        writes |= 1u128 << dst.0;
    }
    while usize::from(plan.steps) < STEPS && pc < code.len() {
        let op = Opcode::from_byte(code[pc])?;
        match op {
            Opcode::LoadK if conversion.is_some() && plan.inputs.len() < STEPS => {
                let dst = *code.get(pc + 1)?;
                if !valid(dst) {
                    return None;
                }
                pc += 2;
                let id = ConstId(
                    encoding::decode_varint(code, &mut pc)
                        .ok()?
                        .try_into()
                        .ok()?,
                );
                conversion.as_mut()?.1.push(id);
                locals[usize::from(dst)] = plan.inputs.len() as u8;
                plan.inputs.push(Reg(dst.into()));
                writes |= 1u128 << dst;
            }
            Opcode::AddF | Opcode::SubF | Opcode::MulF | Opcode::DivF if plan.drops.is_empty() => {
                let Some(&[dst, a, b]) = code.get(pc + 1..pc + 4) else {
                    return None;
                };
                if !(valid(dst) && valid(a) && valid(b)) {
                    return None;
                }
                if conversion.is_some()
                    && (locals[usize::from(a)] == EMPTY || locals[usize::from(b)] == EMPTY)
                {
                    break;
                }
                let lhs = plan.read(&mut locals, a)?;
                let rhs = plan.read(&mut locals, b)?;
                locals[usize::from(dst)] = (STEPS + plan.operations.len()) as u8;
                writes |= 1_u128 << dst;
                plan.operations.push(FloatOp::Binary(op, lhs, rhs));
                pc += 4;
            }
            Opcode::NegF | Opcode::AbsF if plan.drops.is_empty() => {
                // Only NegF carries a sub-opcode. Use the wire decoder for
                // both forms and advance only after admitting the operand.
                let mut next = pc;
                let I::UnaryF { op, dst, src } =
                    crate::bytecode::decode_instruction(code, &mut next).ok()?
                else {
                    return None;
                };
                let dst = u8::try_from(dst.0).ok()?;
                let src = u8::try_from(src.0).ok()?;
                if !(valid(dst) && valid(src)) {
                    return None;
                }
                if conversion.is_some() && locals[usize::from(src)] == EMPTY {
                    break;
                }
                let input = plan.read(&mut locals, src)?;
                locals[usize::from(dst)] = (STEPS + plan.operations.len()) as u8;
                writes |= 1_u128 << dst;
                plan.operations.push(FloatOp::Unary(op, input));
                pc = next;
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
                if id == EMPTY || (conversion.is_none() && usize::from(id) < STEPS) {
                    break;
                }
                locals[usize::from(dst)] = id;
                writes |= 1_u128 << dst;
                pc += 3;
            }
            Opcode::Extended if conversion.is_none() => {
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
            Opcode::Jmp if conversion.is_none() => {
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
    if conversion.is_none() && plan.operations.len() < 4 {
        return None;
    }
    plan.bind_operands(STEPS)?;
    while writes != 0 {
        let dst = writes.trailing_zeros();
        plan.outputs.push((Reg(dst as u16), locals[dst as usize]));
        writes &= writes - 1;
    }
    plan.resume = pc.try_into().ok()?;
    Some(plan)
}

pub(super) struct Conversion {
    plan: Plan,
    constants: List<ConstId>,
}

pub(super) struct Results([Value; 2 * STEPS]);

impl Conversion {
    pub(super) fn prepare(code: &[u8], pc: usize, slots: u16, dst: Reg) -> Maybe<Self> {
        let mut constants = List::new();
        let plan = lower(code, pc, slots, Some((dst, &mut constants)))?;
        Some(Self { plan, constants })
    }

    pub(super) fn overwrites(&self, reg: Reg) -> bool {
        self.plan.outputs.iter().any(|(dst, _)| *dst == reg)
    }

    pub(super) fn steps(&self) -> u64 {
        1 + u64::from(self.plan.steps)
    }

    pub(super) fn evaluate(
        &self,
        module: &VbcModule,
        cache: &[Maybe<Value>],
        input: Value,
    ) -> Maybe<Results> {
        let mut values = [Value::unit(); 2 * STEPS];
        values[0] = input;
        for (slot, &id) in values[1..].iter_mut().zip(&self.constants) {
            if matches!(cache.get(id.0 as usize), Some(Some(_))) {
                return None;
            }
            let Constant::Float(n) = module.get_constant(id)? else {
                return None;
            };
            *slot = Value::try_from_f64_bits(n.to_bits())?;
        }
        self.plan.evaluate(&mut values, STEPS)?;
        Some(Results(values))
    }

    pub(super) fn publish(&self, registers: &mut RegisterFile, base: u32, values: &Results) -> u32 {
        self.plan.publish(registers, base, &values.0);
        self.plan.resume
    }
}

/// Optional edge from an indexed read. No register snapshot or borrowed list
/// survives the edge. The entry map is by value number, not by physical slot.
pub(super) struct Continuation {
    plan: Plan,
    first_input: usize,
    retained: usize,
}

impl Continuation {
    /// A typed retirement writes Unit even if the value has no other uses.
    pub(super) fn writes(&self, reg: Reg) -> bool {
        self.plan.outputs.iter().any(|&(dst, _)| dst == reg) || self.plan.drops.contains(&reg)
    }

    #[cold]
    pub(super) fn link<const LANES: usize>(
        code: &[u8],
        pc: usize,
        slots: u16,
        outputs: &mut [(Reg, u8)],
        first_input: usize,
    ) -> Maybe<Heap<Self>> {
        if !candidate(code, pc) {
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
                if usize::from(id) >= first_input {
                    return None;
                }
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
            *step = step.remap(|id| remap[usize::from(id)]);
            remap[STEPS + i] = u8::try_from(next + i).ok()?;
        }
        plan.bind_operands(next)?;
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

    pub(super) fn for_each_output(&self, prefix: &[(Reg, u8)], visit: impl FnMut(&(Reg, u8))) {
        prefix[..self.retained]
            .iter()
            .chain(&self.plan.outputs)
            .for_each(visit);
    }

    pub(super) fn closed_exit(&self) -> (u32, &[Reg]) {
        (self.plan.resume, &self.plan.drops)
    }

    pub(super) fn external_inputs(&self) -> impl Iterator<Item = (usize, Reg)> + '_ {
        (self.first_input..).zip(self.plan.inputs.iter().copied())
    }

    #[inline]
    pub(super) fn retire(&self, registers: &mut RegisterFile, base: u32) -> u32 {
        for &reg in &self.plan.drops {
            cbgr::retire_register(registers, base, reg);
        }
        self.plan.resume
    }

    #[inline]
    pub(super) fn evaluate(
        &self,
        registers: &RegisterFile,
        base: u32,
        values: &mut [Value],
        bound: u64,
    ) -> Maybe<()> {
        for (id, reg) in self.external_inputs() {
            if bound & (1_u64 << id) == 0 {
                values[id] = registers.get(base, reg);
            }
        }
        self.plan
            .evaluate(values, self.first_input + self.plan.inputs.len())
    }

    #[inline]
    pub(super) fn publish(
        &self,
        registers: &mut RegisterFile,
        base: u32,
        values: &[Value],
        outputs: &[(Reg, u8)],
    ) -> u32 {
        for &(dst, id) in &outputs[..self.retained] {
            registers.set(base, dst, values[usize::from(id)]);
        }
        self.plan.publish(registers, base, values);
        self.plan.resume
    }
}

#[derive(Default)]
pub(in crate::interpreter) struct Cache(super::SiteCache<Plan>);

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
        || state.config.trace_enabled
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
        .0
        .find(id, pc, || prepare(code, pc, frame.reg_count))?;
    let count = state.global_instruction_count;
    let extra = prefix + u64::from(plan.steps) - 1;
    let end = count.checked_add(extra)?;
    if (state.config.max_instructions != 0 && end > state.config.max_instructions)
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
    if !crate::interpreter::dispatch_table::poll_allows(
        &state.config,
        state.dispatch_deadline,
        state.safepoint_next_threshold,
        crate::interpreter::dispatch_table::PollHeap::NonGrowing(&state.heap),
        count,
        end,
    ) {
        return None;
    }
    plan.publish(&mut state.registers, base, &values);
    let resume = plan.resume;
    state.global_instruction_count = end;
    state.set_pc(resume);
    #[cfg(feature = "dispatch_samples")]
    crate::interpreter::samples::region("float");
    Some(())
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/float_region.rs"]
mod tests;
