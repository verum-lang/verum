//! A NewList can give up a replaced buffer while construction is private.
//! The register alone grants no rights. Prove the path up to a specific
//! growth, then check the live allocations at that push. An invariant fill
//! may publish its last backing at NewList when every prefix write is
//! known, or at ListPush once the seed and numeric copy have succeeded.
//! No permission survives an error, nested dispatch or exit to the host
//! (transient::Sites::cancel). Debug dispatch never enters a verified site.

use super::{InterpreterState, Maybe, TypeId, Value};
mod locals;
mod seed;
use crate::{
    bytecode::decode_instruction,
    copy_plan::{self, CopyNode},
    instruction::{CompareOp, ExtendedSubOpcode, Instruction as I, Opcode, Reg, UnaryIntOp},
    interpreter::{
        dispatch_table::may_publish,
        env_flags,
        heap::{OBJECT_HEADER_SIZE, Object},
        transient,
    },
    module::{ConstId, Constant, FunctionId},
    types::TypeRef,
};
pub(in crate::interpreter) use locals::Locals;

#[derive(Clone, Copy)]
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
        self.live_bytes(state, data, slots.checked_mul(size_of::<Value>())?)
    }

    #[inline]
    fn unique_plain(state: &InterpreterState, data: *mut u8, bytes: usize) -> Maybe<Object> {
        let object = state.heap.get_object(data)?;
        let h = object.header();
        (h.size as usize == bytes && h.is_plain_storage() && h.refcount == 1).then_some(object)
    }

    fn live_bytes(&self, state: &InterpreterState, data: *mut u8, bytes: usize) -> Maybe<Object> {
        let object = Self::unique_plain(state, data, bytes)?;
        let h = object.header();
        (object.as_ptr().addr() == self.address
            && h.generation == self.generation
            && h.epoch == self.epoch
            && h.type_id == self.kind)
            .then_some(object)
    }
}

struct Start {
    visit: Visit,
    function: FunctionId,
    base: u32,
    slot: (u32, u16),
}

struct Visit {
    after_push: u32,
    // Count at the first replacement, extrapolated on the same cadence
    // for a seed that fits. Only a real replacement may reach Growth.
    due: u64,
    // In a counted loop, one push per iteration until the final length.
    repeat: Maybe<Repeat>,
}

struct Repeat {
    period: u32,
    final_len: usize,
    // Present only for an empty prefix and one invariant scalar seed.
    exit: Maybe<CountedExit>,
}

// Immutable operands already validated by schedule. No extra scan of the
// backedge or entry to the scalar dispatcher after the last paid push.
#[derive(Clone, Copy)]
struct CountedExit {
    counter: Reg,
    flag: Reg,
    target: u32,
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
    transient::verified_entry(state, function) && ordinary_execution(state)
}

fn ordinary_execution(state: &InterpreterState) -> bool {
    !state.task_may_suspend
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
        | Opcode::NegF
        | Opcode::AbsF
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
const WIDTH: usize = 24;

fn schedule(
    state: &InterpreterState,
    list: Reg,
    mut len: usize,
    cap: usize,
    capture: Maybe<(&mut seed::Prefix, &mut seed::Literals)>,
) -> Maybe<Visit> {
    let (mut seed, mut literals) = capture.unzip();
    let frame = state.call_stack.current()?;
    let code = state.current_bytecode()?;
    let mut pc = frame.pc as usize;
    // Only a literal integer zero can establish the counter. A float
    // definition can feed a unary operation without dereferencing a slot.
    #[derive(Clone, Copy, PartialEq)]
    enum Scalar {
        Zero,
        Float,
        Other,
    }
    let mut writes = [(Reg(0), Scalar::Other); WIDTH];
    let plain = |r: Reg| r != list && r.0 < frame.reg_count;
    for index in 0..WIDTH {
        let prior = &writes[..index];
        let written = |r| prior.iter().rev().find(|(dst, _)| *dst == r);
        let fact = |r| {
            if !plain(r) {
                return None;
            }
            if let Some(&(_, kind)) = written(r) {
                return Some(kind);
            }
            let value = state.get_reg(r);
            if value.is_float() {
                Some(Scalar::Float)
            } else {
                (value.is_inline_int() || value.is_bool()).then_some(Scalar::Other)
            }
        };
        let scalar = |r| fact(r).is_some();
        let head = pc;
        let (dst, kind) = match next(code, &mut pc)? {
            I::LoadI { dst, value } => {
                if let Some(seed) = seed.as_deref_mut() {
                    seed.integer(dst, value);
                }
                (
                    dst,
                    if value == 0 {
                        Scalar::Zero
                    } else {
                        Scalar::Other
                    },
                )
            }
            I::LoadF { dst, value } => {
                if let Some(seed) = seed.as_deref_mut() {
                    seed.float(dst, value);
                }
                (dst, Scalar::Float)
            }
            I::LoadK { dst, const_id }
                if !matches!(state.literal_cache.get(const_id as usize), Some(Some(_))) =>
            {
                if let Some(ids) = literals.as_deref_mut() {
                    ids.push(const_id);
                }
                match state.module.get_constant(ConstId(const_id))? {
                    Constant::Float(value) => {
                        if let Some(seed) = seed.as_deref_mut() {
                            seed.float(dst, *value);
                        }
                        (dst, Scalar::Float)
                    }
                    Constant::Int(value) => {
                        if let Some(seed) = seed.as_deref_mut() {
                            seed.integer(dst, *value);
                        }
                        (dst, Scalar::Other)
                    }
                    _ => return None,
                }
            }
            // NegF carries the decoded UnaryFloatOp. Dispatch still evaluates
            // it exactly once, before the first push can consume the receipt.
            I::UnaryF { dst, src, .. } if fact(src) == Some(Scalar::Float) => (dst, Scalar::Float),
            I::Mov { dst, src } | I::CloneTyped { dst, src, .. } => {
                if let Some(seed) = seed.as_deref_mut() {
                    seed.copy(dst, src);
                }
                match fact(src)? {
                    Scalar::Float => (dst, Scalar::Float),
                    _ => (dst, Scalar::Other),
                }
            }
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
                writes[index] = (list, Scalar::Other);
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
                    || written(counter)?.1 != Scalar::Zero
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
                // A fresh, nonempty counted prefix can also fill an existing
                // reservation. No later push can retire a backing in this case.
                if final_len <= cap && (seed.is_none() || len != 0 || count == 0) {
                    return None;
                }
                let I::JmpNot { cond, offset } = next(code, &mut pc)? else {
                    return None;
                };
                let exit = pc.checked_add_signed(offset as isize)?;
                let mut op = next(code, &mut pc)?;
                let mut period = 5u32;
                let mut copied = None;
                if let I::CloneTyped { dst, src, .. } = op {
                    if !plain(dst) || [counter, limit].contains(&dst) || !scalar(src) {
                        return None;
                    }
                    copied = Some((dst, src));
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
                    || !(Some(val) == copied.map(|(dst, _)| dst) || scalar(val))
                    || dst != counter
                    || src != counter
                    || exit != pc
                    || pc.checked_add_signed(offset as isize)? != head
                {
                    return None;
                }
                // Until the requested push, the exit edge is unreachable.
                // An error exits via cancel, including a copy budget failure.
                let steps = u64::from(period)
                    .checked_mul((cap - len) as u64 + 1)?
                    .checked_sub(2)?;
                // A counter-dependent clone is fine for retirement, but
                // its first value cannot stand for all future iterations.
                let invariant = match copied {
                    Some((dst, src)) => val == dst && ![counter, flag, dst].contains(&src),
                    None => ![counter, flag].contains(&val),
                };
                // Retain the ordinary header visit for any potential OSR,
                // including the first lookup in a cold JIT cache.
                if len == 0
                    && invariant
                    && let Some(seed) = seed
                    && !state.baseline_jit_may_osr(frame.function, head.try_into().ok()?)
                {
                    seed.finish(index, flag, copied, val, head.try_into().ok()?, limit);
                }
                return Some(Visit {
                    after_push,
                    due: state
                        .global_instruction_count
                        .checked_add(index as u64)?
                        .checked_add(steps)?,
                    repeat: Some(Repeat {
                        period,
                        final_len,
                        exit: (len == 0 && invariant).then_some(CountedExit {
                            counter,
                            flag,
                            target: exit.try_into().ok()?,
                        }),
                    }),
                });
            }
            _ => return None,
        };
        if !plain(dst) {
            return None;
        }
        writes[index] = (dst, kind);
    }
    None
}

struct Fill {
    counter: Reg,
    len: usize,
    end: u64,
    exit: Maybe<(Reg, u32)>,
}

impl Fill {
    fn publish(&self, state: &mut InterpreterState, after_push: u32) {
        if let Some((flag, target)) = self.exit {
            // Inc and the final strict comparison both use inline integers.
            // The comparison may overwrite the final cloned scalar.
            state.set_reg(self.counter, Value::from_i64(self.len as i64));
            state.set_reg(flag, Value::from_bool(false));
            state.set_pc(target);
        } else {
            state.set_reg(self.counter, Value::from_i64((self.len - 1) as i64));
            state.set_pc(after_push);
        }
        state.global_instruction_count = self.end;
    }
}

impl Visit {
    // The first replacement is due one period per slot after the first
    // push. Ordinary dispatch always retains its final visit to the header.
    fn window(
        &self,
        state: &InterpreterState,
        capacity: usize,
        value: Value,
        at_push: bool,
    ) -> Maybe<Fill> {
        let repeat = self.repeat.as_ref()?;
        let CountedExit {
            counter,
            flag,
            target,
        } = repeat.exit?;
        let period = u64::from(repeat.period);
        let len = repeat.final_len;
        let start = state.global_instruction_count;
        let first = self.due.checked_sub(period.checked_mul(capacity as u64)?)?;
        let end = first.checked_add(period.checked_mul(len.checked_sub(1)? as u64)?)?;
        if state.config.count_instructions
            || state.config.typed_copy_limits.max_work == 0
            || !(value.is_inline_int() || value.is_float())
            || first < start
            || at_push != (first == start)
            || state.config.max_instructions != 0 && end > state.config.max_instructions
        {
            return None;
        }
        // Only a complete seed at NewList excludes a live poll and a possible
        // OSR visit to this header. No guest callback can intervene. Keep the
        // last push as the fallback even when fuel runs out inside the exit.
        let limit = state.config.max_instructions;
        let complete = end.checked_add(4).filter(|&next| {
            !at_push && !state.transient.observes_branch() && (limit == 0 || next <= limit)
        });
        Some(Fill {
            counter,
            len,
            end: complete.unwrap_or(end),
            exit: complete.map(|_| (flag, target)),
        })
    }
}

impl Growth {
    fn prepare(
        state: &mut InterpreterState,
        list: Reg,
        capacity: usize,
        seed: Maybe<&mut seed::Seed>,
    ) -> Maybe<Start> {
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
        let function = frame.function;
        let base = frame.reg_base;
        let slot = slot_generation(state, base, list)?;
        let visit = match seed {
            Some(seed) => seed.plan(state, list, capacity)?,
            None => schedule(state, list, 0, capacity, None)?,
        };
        Some(Start {
            visit,
            function,
            base,
            slot,
        })
    }

    fn private_storage(
        &self,
        state: &InterpreterState,
        list: Reg,
        cap: usize,
        data: *mut u8,
    ) -> Maybe<(Object, Object)> {
        let frame = state.call_stack.current()?;
        if self.visit.after_push != frame.pc
            || self.list != list
            || self.capacity != cap
            || self.function != frame.function
            || self.base != frame.reg_base
            || frame.operand_end != u32::MAX
            || !eligible(state, self.function)
            || self.slot != slot_generation(state, self.base, self.list)?
            || self.owner.address == self.backing.address
            || state.heap.has_projections(self.owner.address)
            || state.heap.has_projections(self.backing.address)
        {
            return None;
        }
        let value = state.get_reg(list);
        if !value.is_regular_ptr() {
            return None;
        }
        let owner = self.owner.live(
            state,
            value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            3,
        )?;
        let old = self.backing.live(state, data, cap)?;
        Some((owner, old))
    }

    /// At the first push, the actual seed, compare and numeric copy have
    /// already succeeded. Replay only identical, unobservable iterations.
    /// The final increment and loop exit still run on the wire.
    pub(super) fn fill(
        state: &mut InterpreterState,
        list: Reg,
        value: Value,
        cap: usize,
        data: *mut u8,
    ) -> Maybe<()> {
        let proof = state.transient.growth.as_ref()?;
        let fill = proof.visit.window(state, cap, value, true)?;
        if state.get_reg(fill.counter).to_bits() != Value::from_i64(0).to_bits()
            || proof.owner.epoch != state.heap.current_epoch()
            || proof.backing.epoch != state.heap.current_epoch()
        {
            return None;
        }
        let (owner, old) = proof.private_storage(state, list, cap, data)?;
        if !may_publish(state, state.global_instruction_count, fill.end) {
            return None;
        }
        let (new, capacity) = state
            .heap
            .counted_growth(cap, fill.len, value, Some(&old))?;
        // SAFETY: private_storage checked both identities and their exact
        // sizes. No admitted step can expose the initial empty buffer. The
        // new, fully initialized object is live before we publish or free.
        unsafe {
            let slots = owner.data_ptr().cast::<Value>();
            slots
                .add(2)
                .write(Value::from_ptr(new.as_ptr().cast::<u8>()));
            slots.add(1).write(Value::from_i64(capacity as i64));
            slots.write(Value::from_i64(fill.len as i64));
            state.heap.free(old);
        }
        let permit = state.transient.growth.take().expect("validated fill");
        permit.commit(state, &new, capacity, fill);
        Some(())
    }

    fn commit(self, state: &mut InterpreterState, backing: &Object, capacity: usize, fill: Fill) {
        fill.publish(state, self.visit.after_push);
        Locals::track(state, self, backing, capacity, fill.len);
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
        let next_cap = cap.checked_mul(2)?;
        if self.visit.due != state.global_instruction_count
            || len != cap
            || new.as_ptr().addr() == self.backing.address
            || new.as_ptr().addr() == self.owner.address
            || new.type_id() != TypeId::UNIT
            || new.size() as usize != next_cap.checked_mul(size_of::<Value>())?
        {
            return None;
        }
        let (_, old) = self.private_storage(state, list, cap, data)?;
        // SAFETY: the live allocation is exactly the private NewList backing
        // (or its last committed replacement). No admitted step can project
        // or publish it. All slots have already moved to the new buffer.
        unsafe { state.heap.free(old) };
        if let Some(repeat) = self.visit.repeat.as_ref() {
            let final_len = repeat.final_len;
            if next_cap >= final_len {
                Locals::track(state, self, new, next_cap, final_len);
                return None;
            }
            self.visit.due = self
                .visit
                .due
                .checked_add(u64::from(repeat.period).checked_mul(cap as u64)?)?;
        } else {
            self.visit = schedule(state, list, len + 1, next_cap, None)?;
        }
        self.capacity = next_cap;
        self.backing = Allocation::issued(new);
        Some(self)
    }
}
