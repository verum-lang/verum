//! Evaluate a proved scalar tail against an immutable VM. A failed read,
//! resource limit or observable pause commits nothing, including the first
//! AsBytes. Ordinary dispatch can then expose every descriptor in wire order.

use super::{
    InterpreterState, Locals, Maybe, Reg, Value, ViewPlan, Views, private_frame, slot_generation,
};
use crate::{
    interpreter::{
        dispatch_table::{
            POLL_MASK,
            handlers::{
                byte_ops::{self, BorrowedBytes},
                cbgr,
            },
            may_publish,
        },
        env_flags::{self, Flag},
        transient::view_program::{Op, Program, Range, Registers, SLOT_COUNT},
    },
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};

impl Locals {
    pub(in crate::interpreter) fn execute_views(state: &mut InterpreterState) -> bool {
        let views = &state.transient.local_lists.views;
        if views.current.active.is_some()
            || views.parked.active.is_some()
            || views.awaiting_method != 0
            || state.transient.pending_projection()
            || state.transient.observes_branch()
        {
            return false;
        }
        let Some(index) = Views::plan(state) else {
            return false;
        };
        let Some(program) = state.transient.local_lists.views.plans[index]
            .1
            .as_ref()
            .and_then(|plan| plan.scalar.as_ref())
        else {
            return false;
        };
        if program.first_operand != state.pc() {
            return false;
        }
        let Some(result) = evaluate(state, program) else {
            return false;
        };

        let drops = program.drops;
        let writes = program.writes;
        let ret = program.ret;
        // The ordinary allocator sees all descriptors simultaneously, with
        // no early retirements. None leaves an address in a physical slot.
        if state
            .heap
            .transfer_budget(result.count, result.bytes)
            .is_none()
        {
            return false;
        }
        // No fallible operations, callbacks or polls after the first charge.
        // A dropped scalar slot may subsequently receive a new scalar.
        for reg in registers(drops) {
            cbgr::retire_typed_slot(state, reg);
        }
        for reg in registers(writes) {
            state.set_reg(reg, result.words[reg.0 as usize]);
        }
        if state.config.count_instructions {
            state.stats.instructions += result.extra;
            state.stats.allocations += u64::from(result.count);
        }
        state.global_instruction_count += result.extra;
        state.set_pc(ret);
        true
    }
}

fn registers(mut bits: u64) -> impl Iterator<Item = Reg> {
    std::iter::from_fn(move || {
        if bits == 0 {
            return None;
        }
        let reg = Reg(bits.trailing_zeros() as u16);
        bits &= bits - 1;
        Some(reg)
    })
}

struct Output {
    words: Registers,
    count: u32,
    bytes: usize,
    extra: u64,
}

fn scalar(words: &Registers, reg: Reg) -> Maybe<i64> {
    let v = words[reg.0 as usize];
    v.is_inline_int().then(|| v.as_i64())
}

fn index(words: &Registers, reg: Reg) -> Maybe<usize> {
    usize::try_from(scalar(words, reg)?).ok()
}

type Owners<'a> = [Maybe<BorrowedBytes<'a>>; ViewPlan::MAX_ISSUES];

fn span<'a>(owners: &'a Owners<'_>, words: &Registers, range: Range) -> Maybe<(&'a [u8], usize)> {
    let start = index(words, range.start)?;
    let end = start.checked_add(index(words, range.len)?)?;
    Some((
        owners[range.owner as usize]
            .as_ref()?
            .bytes()
            .get(start..end)?,
        start,
    ))
}

fn evaluate(state: &InterpreterState, program: &Program) -> Maybe<Output> {
    let frame = state.call_stack.current()?;
    // The first AsBytes was charged by dispatch. Ret remains an ordinary
    // instruction, but the last opportunity to observe its inputs belongs
    // to this region too. A deadline polled precisely at Ret may expire
    // between publication and dispatch, so leave that case on the wire.
    let count = state.global_instruction_count;
    let through_ret = count.checked_add(program.ops.len() as u64)?;
    let extra = through_ret - count - 1;
    if frame.operand_end != u32::MAX
        || state.config.typed_copy_limits.max_work == 0
        || state.config.max_instructions != 0 && through_ret > state.config.max_instructions
        || through_ret & POLL_MASK == 0 && state.dispatch_deadline.is_some()
        || env_flags::is_set(Flag::TraceEqRuntime)
        || env_flags::is_set(Flag::TraceGetf)
        // Even a later AsBytes may follow a chain of register references.
        // Reject any hop into this frame, including references stored by
        // callers. Within the tail, only Mov can propagate an existing ref.
        || !private_frame(state, frame.reg_base)
    {
        return None;
    }
    for reg in registers(program.writes) {
        if frame.receiver_may_be_borrowed(reg) {
            return None;
        }
        let (generation, _) = slot_generation(state, frame.reg_base, reg)?;
        if program.drops & (1u64 << reg.0) != 0 && generation >= verum_common::cbgr::GEN_MAX {
            return None;
        }
    }
    let mut words: Registers = [Value::unit(); SLOT_COUNT];
    for reg in registers(program.inputs) {
        words[reg.0 as usize] = state.get_reg(reg);
    }
    let mut owners: Owners<'_> = [const { None }; ViewPlan::MAX_ISSUES];
    let mut issued = 0;
    let mut bytes = 0;
    for &op in &program.ops {
        let (dst, value) = match op {
            Op::Borrow(dst, src) => {
                let owner = BorrowedBytes::from_text(state, words[src.0 as usize])?;
                bytes += owner.charge();
                owners[issued] = Some(owner);
                issued += 1;
                (dst, Value::unit())
            }
            Op::Load(dst, value) => (dst, value),
            Op::Copy(dst, src) => (dst, words[src.0 as usize]),
            Op::Index(dst, owner, at) => {
                let bytes = owners[owner as usize].as_ref()?.bytes();
                (
                    dst,
                    Value::from_i64(i64::from(*bytes.get(index(&words, at)?)?)),
                )
            }
            Op::Find(dst, range, needle) => {
                let (slice, start) = span(&owners, &words, range)?;
                let b = u8::try_from(scalar(&words, needle)?).ok()?;
                (dst, Value::from_i64(byte_ops::find(slice, start, b)))
            }
            Op::Compare(dst, lhs, rhs) => {
                let (l, _) = span(&owners, &words, lhs)?;
                let (r, _) = span(&owners, &words, rhs)?;
                (dst, Value::from_i64(byte_ops::compare(l, r)))
            }
            Op::Sub(dst, a, b) => {
                let n = scalar(&words, a)?.checked_sub(scalar(&words, b)?)?;
                if !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&n) {
                    return None;
                }
                (dst, Value::from_i64(n))
            }
            Op::Equal(dst, a, b) => (
                dst,
                Value::from_bool(scalar(&words, a)? == scalar(&words, b)?),
            ),
            Op::Clear(r) => (r, Value::unit()),
        };
        words[dst.0 as usize] = value;
    }
    if state.config.count_instructions {
        state.stats.instructions.checked_add(extra + 1)?;
        state.stats.allocations.checked_add(issued as u64)?;
    }
    if !may_publish(state, count, through_ret) {
        return None;
    }
    Some(Output {
        words,
        count: issued as u32,
        bytes,
        extra,
    })
}
