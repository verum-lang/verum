//! A NewList can give up a replaced buffer while construction is private.
//! The register alone grants no rights. Prove the path up to a specific
//! growth, then check the live allocations after the ordinary push commits.
//! No permission survives an error, nested dispatch or exit to the host
//! (transient::Sites::cancel). Debug dispatch never enters a verified site.

use super::{InterpreterState, Maybe, TypeId, Value};
mod locals;
use crate::{
    bytecode::decode_instruction,
    copy_plan::{self, CopyNode},
    instruction::{CompareOp, ExtendedSubOpcode, Instruction as I, Opcode, Reg, UnaryIntOp},
    interpreter::{
        env_flags,
        heap::{OBJECT_HEADER_SIZE, Object},
        transient,
    },
    module::{ConstId, Constant, FunctionId},
    types::TypeRef,
};
pub(in crate::interpreter) use locals::Locals;

struct Allocation {
    address: usize,
    generation: u32,
    epoch: u16,
    kind: TypeId,
}

impl Allocation {
    fn issued(object: &Object) -> Self {
        Self {
            address: object.as_ptr().addr(),
            generation: object.generation(),
            epoch: object.epoch(),
            kind: object.type_id(),
        }
    }

    fn live(&self, state: &InterpreterState, data: *mut u8, slots: usize) -> Maybe<Object> {
        let object = state.heap.get_object(data)?;
        let h = object.header();
        (object.as_ptr().addr() == self.address
            && h.generation == self.generation
            && h.epoch == self.epoch
            && h.type_id == self.kind
            && h.size as usize == slots.checked_mul(size_of::<Value>())?
            && h.flags.is_empty()
            && h.refcount == 1)
            .then_some(object)
    }
}

struct Visit {
    after_push: u32,
    due: u64,
    // In a counted loop, one push per iteration until the final length.
    repeat: Maybe<(u64, usize)>,
}

pub(in crate::interpreter) struct Growth {
    owner: Allocation,
    backing: Allocation,
    function: FunctionId,
    base: u32,
    list: Reg,
    slot: (u32, u16),
    capacity: usize,
    visit: Visit,
}

fn eligible(state: &InterpreterState, function: FunctionId) -> bool {
    transient::verified_entry(state, function)
        && !state.task_may_suspend
        && !state.turn_yielded
        && !state.config.trace_enabled
        && state.hessian_input.is_none()
        && env_flags::dispatch_trace_mask() == 0
        && !env_flags::is_set(env_flags::Flag::TrapSelfref)
        && !env_flags::is_set(env_flags::Flag::TraceListrepr)
}

// Frame offsets are logical. CBGR generations belong to the active
// task's physical slots, even after a switch back to a plain call.
#[inline]
fn slot_generation(state: &InterpreterState, base: u32, reg: Reg) -> Maybe<(u32, u16)> {
    let logical = base.checked_add(u32::from(reg.0))?;
    if logical as usize >= state.registers.top() {
        return None;
    }
    let slot = state.registers.physical_slot(logical);
    state
        .registers
        .is_live_slot(slot)
        .then(|| state.registers.get_generation_epoch(slot))
}

// Decode only fixed-arity instructions and concrete, numeric identity
// copies. Never speculatively expand nested types or variable payloads.
fn next(code: &[u8], pc: &mut usize) -> Maybe<I> {
    match Opcode::from_byte(*code.get(*pc)?)? {
        Opcode::LoadI
        | Opcode::LoadF
        | Opcode::LoadK
        | Opcode::Mov
        | Opcode::ListPush
        | Opcode::LtI
        | Opcode::JmpNot
        | Opcode::Inc
        | Opcode::Jmp => {}
        Opcode::Extended if code.get(*pc + 1) == Some(&(ExtendedSubOpcode::CloneTyped as u8)) => {
            let mut at = *pc + 2;
            crate::encoding::decode_reg(code, &mut at).ok()?;
            crate::encoding::decode_reg(code, &mut at).ok()?;
            if *code.get(at)? != crate::bytecode::CONCRETE_TYPE_TAG {
                return None;
            }
        }
        _ => return None,
    }
    let op = decode_instruction(code, pc).ok()?;
    if let I::CloneTyped { type_ref, .. } = &op
        && !(matches!(type_ref, TypeRef::Concrete(id) if id.is_numeric())
            && matches!(copy_plan::direct_node(type_ref), Some(CopyNode::Identity)))
    {
        return None;
    }
    Some(op)
}

// The bounded prefix defines only scalars, and may append them to the fresh
// list. No field read, address, call or arbitrary control edge is admitted.
fn schedule(state: &InterpreterState, list: Reg, mut len: usize, cap: usize) -> Maybe<Visit> {
    const WIDTH: usize = 24;
    let frame = state.call_stack.current()?;
    let code = state.current_bytecode()?;
    let mut pc = frame.pc as usize;
    let mut writes = [(Reg(0), None); WIDTH];
    let plain = |r: Reg| r != list && r.0 < frame.reg_count;
    for index in 0..WIDTH {
        let prior = &writes[..index];
        let written = |r| prior.iter().rev().find(|(dst, _)| *dst == r);
        let scalar = |r| {
            plain(r)
                && (written(r).is_some() || {
                    let value = state.get_reg(r);
                    value.is_inline_int() || value.is_float() || value.is_bool()
                })
        };
        let head = pc;
        let (dst, literal) = match next(code, &mut pc)? {
            I::LoadI { dst, value } => (dst, Some(value)),
            I::LoadF { dst, .. } => (dst, None),
            I::LoadK { dst, const_id }
                if !matches!(state.literal_cache.get(const_id as usize), Some(Some(_)))
                    && matches!(
                        state.module.get_constant(ConstId(const_id))?,
                        Constant::Float(_) | Constant::Int(_)
                    ) =>
            {
                (dst, None)
            }
            I::Mov { dst, src } | I::CloneTyped { dst, src, .. } if scalar(src) => (dst, None),
            I::ListPush { list: owner, val } if owner == list && scalar(val) => {
                if len == cap {
                    return Some(Visit {
                        after_push: pc.try_into().ok()?,
                        due: state
                            .global_instruction_count
                            .checked_add(index as u64 + 1)?,
                        repeat: None,
                    });
                }
                len += 1;
                // No register definition at this instruction.
                writes[index] = (list, None);
                continue;
            }
            I::CmpI {
                op: CompareOp::Lt,
                dst: flag,
                a: counter,
                b: limit,
            } => {
                // The one admitted branch compares a literal zero-based
                // counter with an invariant inline bound. Neither comparison
                // nor increment can take the reference/boxed arithmetic path.
                if !plain(limit)
                    || !plain(flag)
                    || written(limit).is_some()
                    || written(counter)?.1 != Some(0)
                    || [counter, limit].contains(&flag)
                {
                    return None;
                }
                let bound = state.get_reg(limit);
                if !bound.is_inline_int() {
                    return None;
                }
                let count = usize::try_from(bound.try_as_i64()?).ok()?;
                let final_len = len.checked_add(count)?;
                if final_len <= cap {
                    return None;
                }
                let I::JmpNot { cond, offset } = next(code, &mut pc)? else {
                    return None;
                };
                let exit = pc.checked_add_signed(offset as isize)?;
                let mut op = next(code, &mut pc)?;
                let mut period = 5u64;
                let mut copied = None;
                if let I::CloneTyped { dst, src, .. } = op {
                    if !plain(dst) || [counter, limit].contains(&dst) || !scalar(src) {
                        return None;
                    }
                    copied = Some(dst);
                    period += 1;
                    op = next(code, &mut pc)?;
                }
                let I::ListPush { list: owner, val } = op else {
                    return None;
                };
                let after_push = pc.try_into().ok()?;
                let I::UnaryI {
                    op: UnaryIntOp::Inc,
                    dst,
                    src,
                } = next(code, &mut pc)?
                else {
                    return None;
                };
                let I::Jmp { offset } = next(code, &mut pc)? else {
                    return None;
                };
                if cond != flag
                    || owner != list
                    || !(Some(val) == copied || scalar(val))
                    || dst != counter
                    || src != counter
                    || exit != pc
                    || pc.checked_add_signed(offset as isize)? != head
                {
                    return None;
                }
                // Until the requested push, the exit edge is unreachable.
                // An error exits via cancel, including a copy budget failure.
                let steps = period.checked_mul((cap - len) as u64 + 1)?.checked_sub(2)?;
                return Some(Visit {
                    after_push,
                    due: state
                        .global_instruction_count
                        .checked_add(index as u64)?
                        .checked_add(steps)?,
                    repeat: Some((period, final_len)),
                });
            }
            _ => return None,
        };
        if !plain(dst) {
            return None;
        }
        writes[index] = (dst, literal);
    }
    None
}

impl Growth {
    pub(super) fn issue(
        state: &InterpreterState,
        list: Reg,
        capacity: usize,
        owner: &Object,
        backing: &Object,
    ) -> Maybe<Self> {
        let frame = state.call_stack.current()?;
        if !eligible(state, frame.function)
            || !frame.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || list.0 >= frame.reg_count
            || frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize
                != state.registers.top()
        {
            return None;
        }
        Some(Self {
            visit: schedule(state, list, 0, capacity)?,
            function: frame.function,
            base: frame.reg_base,
            slot: slot_generation(state, frame.reg_base, list)?,
            list,
            capacity,
            owner: Allocation::issued(owner),
            backing: Allocation::issued(backing),
        })
    }

    pub(super) fn replaced(
        mut self,
        state: &mut InterpreterState,
        list: Reg,
        len: usize,
        cap: usize,
        data: *mut u8,
        new: &Object,
    ) -> Maybe<Self> {
        let frame = state.call_stack.current()?;
        let next_cap = cap.checked_mul(2)?;
        if self.visit.due != state.global_instruction_count
            || self.visit.after_push != frame.pc
            || self.list != list
            || self.capacity != cap
            || len != cap
            || self.function != frame.function
            || self.base != frame.reg_base
            || frame.operand_end != u32::MAX
            || !eligible(state, self.function)
            || self.slot != slot_generation(state, self.base, self.list)?
            || self.owner.address == self.backing.address
            || new.as_ptr().addr() == self.backing.address
            || new.as_ptr().addr() == self.owner.address
            || state.heap.has_projections(self.owner.address)
            || state.heap.has_projections(self.backing.address)
            || new.type_id() != TypeId::UNIT
            || new.size() as usize != next_cap.checked_mul(size_of::<Value>())?
        {
            return None;
        }
        let value = state.get_reg(list);
        if !value.is_regular_ptr() {
            return None;
        }
        self.owner.live(
            state,
            value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            3,
        )?;
        let old = self.backing.live(state, data, cap)?;
        // SAFETY: the live allocation is exactly the private NewList backing
        // (or its last committed replacement). No admitted step can project
        // or publish it. All slots have already moved to the new buffer.
        unsafe { state.heap.free(old) };
        if let Some((period, final_len)) = self.visit.repeat {
            if next_cap >= final_len {
                Locals::track(state, self, new, next_cap, final_len);
                return None;
            }
            self.visit.due = self
                .visit
                .due
                .checked_add(period.checked_mul(cap as u64)?)?;
        } else {
            self.visit = schedule(state, list, len + 1, next_cap)?;
        }
        self.capacity = next_cap;
        self.backing = Allocation::issued(new);
        Some(self)
    }
}
