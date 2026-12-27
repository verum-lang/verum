//! Bounded register expressions at an exact function and byte PC. No value,
//! register address or dynamic witness lives beyond one execution. The
//! enclosing scalar window still owns all ordinary and failed-guard paths.
use super::{InterpreterState, Opcode, POLL_MASK, Reg, TypeId, TypeRef, Value, cbgr, float_arith};
use crate::{instruction::ExtendedSubOpcode, interpreter::transient, module::FunctionId};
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
    for (i, step) in plan.operations.iter().enumerate() {
        values[STEPS + i] = float_arith::direct_binary(
            step.op,
            values[usize::from(step.lhs)],
            values[usize::from(step.rhs)],
        )?;
    }
    // All final registers, even scratch slots, are observable to successors.
    // Retirements remain in program order, including repeated generations.
    for &(reg, id) in &plan.outputs {
        state.registers.set(base, reg, values[usize::from(id)]);
    }
    for &reg in &plan.drops {
        cbgr::retire_register(&mut state.registers, base, reg);
    }
    let resume = plan.resume;
    state.global_instruction_count = end;
    state.set_pc(resume);
    Some(())
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/float_region.rs"]
mod tests;
