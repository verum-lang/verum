//! Compile a single-entry numeric cycle when its backward branch is taken.
//! The wire PC remains at the header. Only complete rounds count, including
//! the closing jump. On exit the table executes the first unfinished round
//! from its original PC, with exactly the previous round's register file.
use super::{
    InterpreterState, Opcode, POLL_MASK, Reg, TypeId, TypeRef, Value, cbgr, encoding, float_arith,
    inline_int_i64,
};
use crate::{
    instruction::ExtendedSubOpcode,
    interpreter::{RegisterFile, transient},
    module::{ConstId, Constant, FunctionId, VbcModule},
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};
use verum_common::{Heap, List, Maybe};

const LIMIT: usize = 32;
const LANES: usize = LIMIT * 3;
const EMPTY: u8 = u8::MAX;
const SITES: usize = 64;
const _: () = assert!(LANES < EMPTY as usize && LIMIT <= POLL_MASK as usize);

struct Step {
    op: Opcode,
    lhs: u8,
    rhs: u8,
    out: u8,
}

#[derive(Default)]
struct Plan {
    // Each operand names an immutable version. Moves are aliases. Constants
    // and loop invariants are seeded once in each of two alternating banks.
    inputs: List<(Reg, u8)>,
    literals: List<(u8, Value)>,
    constants: List<usize>,
    steps: List<Step>,
    carried: List<(u8, u8)>,
    outputs: List<(Reg, u8)>,
    drops: List<Reg>,
    count: u8,
}

#[inline]
fn small(n: i64) -> Maybe<Value> {
    (MIN_SMALL_INT..=MAX_SMALL_INT)
        .contains(&n)
        .then(|| Value::from_i64(n))
}

struct Builder {
    plan: Plan,
    current: [u8; 128],
    writes: u128,
    next: u8,
}

impl Builder {
    fn fresh(&mut self) -> Maybe<u8> {
        if usize::from(self.next) == LANES {
            return None;
        }
        self.next += 1;
        Some(self.next - 1)
    }

    fn read(&mut self, reg: u8) -> Maybe<u8> {
        if self.current[reg as usize] == EMPTY {
            let id = self.fresh()?;
            self.current[reg as usize] = id;
            self.plan.inputs.push((Reg(reg.into()), id));
        }
        Some(self.current[reg as usize])
    }

    fn write(&mut self, dst: u8, value: u8) {
        self.current[dst as usize] = value;
        self.writes |= 1_u128 << dst;
    }

    fn literal(&mut self, dst: u8, value: Value) -> Maybe<()> {
        let id = self.fresh()?;
        self.plan.literals.push((id, value));
        self.write(dst, id);
        Some(())
    }

    fn finish(mut self) -> Maybe<Plan> {
        for &(reg, input) in &self.plan.inputs {
            let source = self.current[usize::from(reg.0)];
            if source != input {
                self.plan.carried.push((input, source));
            }
        }
        if self.plan.carried.is_empty() {
            return None;
        }
        while self.writes != 0 {
            let dst = self.writes.trailing_zeros();
            self.plan
                .outputs
                .push((Reg(dst as u16), self.current[dst as usize]));
            self.writes &= self.writes - 1;
        }
        Some(self.plan)
    }
}

#[cold]
fn prepare(module: &VbcModule, code: &[u8], head: usize, end: usize, slots: u16) -> Maybe<Plan> {
    // Decode only fixed-shape scalar operands. Never enter an arbitrary
    // recursive type decoder, even on a rejected candidate.
    let bytes = code.get(..end)?;
    let mut b = Builder {
        plan: Plan::default(),
        current: [EMPTY; 128],
        writes: 0,
        next: 0,
    };
    let mut pc = head;
    let mut guarded = false;
    let reg = |pc: &mut usize| {
        let r = *bytes.get(*pc)?;
        *pc += 1;
        (r < 128 && u16::from(r) < slots).then_some(r)
    };
    for _ in 0..LIMIT {
        let op = Opcode::from_byte(*bytes.get(pc)?)?;
        pc += 1;
        b.plan.count += 1;
        match op {
            Opcode::LoadI => {
                let dst = reg(&mut pc)?;
                b.literal(
                    dst,
                    small(encoding::decode_signed_varint(bytes, &mut pc).ok()?)?,
                )?;
            }
            Opcode::LoadK => {
                let dst = reg(&mut pc)?;
                let index = u32::try_from(encoding::decode_varint(bytes, &mut pc).ok()?).ok()?;
                let value = match module.get_constant(ConstId(index))? {
                    Constant::Int(n) => small(*n)?,
                    Constant::Float(n) if n.is_finite() => Value::from_f64(*n),
                    _ => return None,
                };
                b.plan.constants.push(index as usize);
                b.literal(dst, value)?;
            }
            Opcode::Mov => {
                let dst = reg(&mut pc)?;
                let id = b.read(reg(&mut pc)?)?;
                b.write(dst, id);
            }
            Opcode::Extended if *bytes.get(pc)? == ExtendedSubOpcode::DropTyped as u8 => {
                pc += 1;
                let src = reg(&mut pc)?;
                let &[tag, id] = bytes.get(pc..pc + 2)? else {
                    return None;
                };
                pc += 2;
                if tag != crate::bytecode::CONCRETE_TYPE_TAG
                    || id >= 128
                    || !crate::drop_plan::has_trivial_cleanup(&TypeRef::Concrete(TypeId(id.into())))
                {
                    return None;
                }
                b.plan.drops.push(Reg(src.into()));
                b.literal(src, Value::unit())?;
            }
            Opcode::AddI
            | Opcode::SubI
            | Opcode::MulI
            | Opcode::ModI
            | Opcode::LtI
            | Opcode::LeI
            | Opcode::GtI
            | Opcode::GeI
            | Opcode::AddF
            | Opcode::SubF
            | Opcode::MulF
            | Opcode::DivF => {
                let dst = reg(&mut pc)?;
                let lhs = b.read(reg(&mut pc)?)?;
                let rhs = b.read(reg(&mut pc)?)?;
                let out = b.fresh()?;
                b.plan.steps.push(Step { op, lhs, rhs, out });
                b.write(dst, out);
            }
            Opcode::JmpNot | Opcode::JmpIf if !guarded => {
                let lhs = b.read(reg(&mut pc)?)?;
                let delta = crate::bytecode::decode_branch_offset(bytes, &mut pc).ok()?;
                let target = pc.checked_add_signed(delta as isize)?;
                if !(end..code.len()).contains(&target) {
                    return None;
                }
                guarded = true;
                b.plan.steps.push(Step {
                    op,
                    lhs,
                    rhs: 0,
                    out: 0,
                });
            }
            Opcode::Jmp if guarded => {
                let delta = crate::bytecode::decode_branch_offset(bytes, &mut pc).ok()?;
                if pc == end && pc.checked_add_signed(delta as isize)? == head {
                    return b.finish();
                }
                return None;
            }
            _ => return None,
        }
    }
    None
}

impl Plan {
    #[inline]
    fn evaluate(&self, v: &mut [Value; LANES]) -> Maybe<()> {
        for step in &self.steps {
            let lhs = v[step.lhs as usize];
            let rhs = v[step.rhs as usize];
            v[step.out as usize] = match step.op {
                Opcode::JmpNot | Opcode::JmpIf => {
                    if lhs.is_truthy() == (step.op == Opcode::JmpIf) {
                        return None;
                    }
                    continue;
                }
                Opcode::AddF | Opcode::SubF | Opcode::MulF | Opcode::DivF => {
                    float_arith::direct_binary(step.op, lhs, rhs)?
                }
                Opcode::LtI | Opcode::LeI | Opcode::GtI | Opcode::GeI => {
                    super::binary(step.op, lhs, rhs)?
                }
                _ if lhs.is_inline_int() && rhs.is_inline_int() => {
                    let (a, b) = (inline_int_i64(lhs), inline_int_i64(rhs));
                    let n = if step.op == Opcode::ModI {
                        a.checked_rem(b)?
                    } else {
                        super::arithmetic(step.op, a, b)?
                    };
                    // Do not allocate a boxed integer during speculation.
                    small(n)?
                }
                _ => return None,
            };
        }
        Some(())
    }

    #[inline(never)]
    fn execute(&self, registers: &mut RegisterFile, base: u32, rounds: u64) -> u64 {
        let mut first = [Value::unit(); LANES];
        for &(reg, id) in &self.inputs {
            let raw = registers.get(base, reg);
            if !raw.is_inline_int() && !raw.is_float() && !raw.is_bool() {
                return 0;
            }
            first[id as usize] = raw;
        }
        for &(id, literal) in &self.literals {
            first[id as usize] = literal;
        }
        let mut second = first;
        let (mut committed, mut trial) = (&mut first, &mut second);
        let mut completed = 0;
        for i in 0..rounds {
            if i != 0 {
                // Parallel phi copies, including swaps. A failed probe can
                // only damage the other bank, never the last complete one.
                for &(dst, src) in &self.carried {
                    trial[dst as usize] = committed[src as usize];
                }
            }
            if self.evaluate(trial).is_none() {
                break;
            }
            std::mem::swap(&mut committed, &mut trial);
            completed += 1;
        }
        if completed > 0 {
            // No references, observers, calls or allocations in the region.
            // Keep every retirement in order, including repeated drops of
            // one physical slot. Its final definition can be a later write.
            for _ in 0..completed {
                for &reg in &self.drops {
                    cbgr::retire_register(registers, base, reg);
                }
            }
            for &(reg, id) in &self.outputs {
                registers.set(base, reg, committed[id as usize]);
            }
        }
        completed * u64::from(self.count)
    }
}

struct Site {
    key: (FunctionId, usize, usize),
    plan: Maybe<Heap<Plan>>,
}

#[derive(Default)]
pub(in crate::interpreter) struct Cache {
    sites: List<Maybe<Site>>,
}

/// The dispatcher has already charged the closing jump and set PC to head.
pub(super) fn repeat(
    state: &mut InterpreterState,
    code: &[u8],
    head: usize,
    end: usize,
) -> Maybe<()> {
    let frame = state.call_stack.current()?;
    let id = frame.function;
    if !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || state.config.count_instructions
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || !transient::verified_entry(state, id)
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
    let sites = &mut state.transient.numeric_loops.sites;
    if sites.is_empty() {
        sites.resize_with(SITES, || None);
    }
    let key = (id, head, end);
    let index = ((id.0 as usize).wrapping_mul(31) ^ head ^ (end >> 4)) % SITES;
    let site = sites[index].get_or_insert_with(|| Site {
        key,
        plan: prepare(&state.module, code, head, end, frame.reg_count).map(Heap::new),
    });
    if site.key != key {
        return None;
    }
    let plan = site.plan.as_ref()?;
    let count = state.global_instruction_count;
    let mut budget = POLL_MASK - (count & POLL_MASK);
    if state.config.max_instructions != 0 {
        budget = budget.min(state.config.max_instructions.saturating_sub(count));
    }
    let rounds = budget / u64::from(plan.count);
    if rounds == 0
        || (!plan.drops.is_empty() && state.config.typed_copy_limits.max_work == 0)
        || plan
            .constants
            .iter()
            .any(|&id| matches!(state.literal_cache.get(id), Some(Some(_))))
    {
        return None;
    }
    state.global_instruction_count += plan.execute(&mut state.registers, frame.reg_base, rounds);
    Some(())
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/loop_region.rs"]
mod tests;
