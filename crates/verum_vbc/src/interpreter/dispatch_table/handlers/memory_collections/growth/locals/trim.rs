//! Keep the trimmed range borrowed only while its checked source is immutably
//! accessible. A selected edge must consume the result before any escape,
//! allocation, suspension or guest call. A miss replays the original Trim.

use super::{FunctionId, InterpreterState, Locals, Maybe, Reg, Value, eligible, slot_generation};
use crate::{
    instruction::Opcode,
    interpreter::{
        dispatch_table::{
            handlers::{
                byte_ops::BorrowedBytes,
                cbgr, exceptions, scalar_run,
                text_storage::{TextStorage, trim_bytes},
            },
            may_publish,
        },
        env_flags::{self, Flag},
        heap::ObjectFlags,
        transient::{
            ProofSlots,
            trim::{Op, Program, WIDTH},
        },
    },
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};

pub(super) type Cache = ProofSlots<(FunctionId, u32), Program, 32>;

struct Commit {
    words: [Value; WIDTH],
    drops: [u8; WIDTH],
    dirty: u64,
    aliases: u64,
    handler: Maybe<u16>,
    last_eq: Maybe<(Reg, Value, Value, u32)>,
    len: usize,
    extra: u64,
    resume: u32,
}

fn bit(r: Reg) -> u64 {
    1u64 << r.0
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

impl Locals {
    pub(in crate::interpreter) fn execute_trim(state: &mut InterpreterState) -> bool {
        let Some(result) = prepare(state) else {
            return false;
        };
        // The last fallible operation. No actual text, byte view or live
        // reference survives. Preserve even the retired producer word.
        let Some(retired) = state.heap.transient_text(result.len, |addr| {
            !state.cbgr_mutable_ptrs.contains(&addr)
                && !state.cbgr_allocations.contains(
                    &addr.wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize),
                )
        }) else {
            return false;
        };
        if let Some(pc) = result.handler {
            exceptions::push_handler(state, usize::from(pc));
        }
        for r in registers(result.dirty) {
            for _ in 0..result.drops[r.0 as usize] {
                cbgr::retire_typed_slot(state, r);
            }
            let v = if result.aliases & bit(r) != 0 {
                retired
            } else {
                result.words[r.0 as usize]
            };
            state.set_reg(r, v);
        }
        state.last_generic_eq = result.last_eq;
        state.record_allocation();
        if state.config.count_instructions {
            state.stats.instructions += result.extra;
        }
        state.global_instruction_count += result.extra;
        state.set_pc(result.resume);
        true
    }
}

fn prepare(state: &mut InterpreterState) -> Maybe<Commit> {
    let frame = state.call_stack.current()?;
    let depth = state.call_stack.depth();
    let locals = &state.transient.local_lists;
    if !eligible(state, frame.function)
        || !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || frame.reg_count != state.module.get_function(frame.function)?.register_count
        || frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize != state.registers.top()
        || state.registers.top() > 1024
        || state.transient.growth.is_some()
        || state.transient.pending_projection()
        || state.transient.observes_branch()
        || locals.returned.departing(depth)
        || locals.borrow_depth == depth
        || state.pending_call_witness.is_some()
        || state.pending_deref_receiver.is_some()
        || state.config.typed_copy_limits.max_work == 0
        || env_flags::is_set(Flag::TraceEqRuntime)
        || env_flags::is_set(Flag::TraceExceptions)
    {
        return None;
    }
    let key = (frame.function, frame.pc);
    let slot = state
        .transient
        .local_lists
        .trims
        .slot(key.0.0 ^ key.1, key, || {
            Program::lower(&state.module, key.0, key.1)
        })?;
    let program = state.transient.local_lists.trims.selected(slot)?.1;
    let output = evaluate(state, program)?;
    // Verified operands lie in the current contiguous frame. Assignments
    // do not alter the slot generation. Only typed retirements can roll it.
    for r in registers(output.dirty) {
        if state.call_stack.current_receiver_may_be_borrowed(r) {
            return None;
        }
        let drops = u32::from(output.drops[r.0 as usize]);
        if drops != 0 {
            let (generation, _) = slot_generation(state, frame.reg_base, r)?;
            if generation > verum_common::cbgr::GEN_MAX - drops {
                return None;
            }
        }
    }
    // eligible() requires flat registers without native scalar cells. Scan
    // the same live words in one slice, including all caller slots. Even
    // a stale reference to any written slot must reject the whole attempt.
    let mut referenced = 0u64;
    state.registers.visit_live_values(|v| {
        if v.is_cbgr_regref()
            && let Some(offset) = v.cbgr_regref_abs().checked_sub(frame.reg_base)
            && offset < WIDTH as u32
        {
            referenced |= 1u64 << offset;
        }
    });
    if referenced & output.dirty != 0 {
        return None;
    }
    // Trim itself is already charged. Preserve both counters and every
    // opportunity for a cancellation, deadline or instruction limit.
    let count = state.global_instruction_count;
    let end = count.checked_add(output.extra)?;
    if state.config.max_instructions != 0 && end > state.config.max_instructions {
        return None;
    }
    if state.config.count_instructions {
        state.stats.instructions.checked_add(output.extra)?;
        state.stats.allocations.checked_add(1)?;
    }
    may_publish(state, count, end).then_some(output)
}

fn evaluate(state: &InterpreterState, p: &Program) -> Maybe<Commit> {
    let source = state.get_reg(p.text);
    if !source.is_regular_ptr() {
        return None;
    }
    let loan = BorrowedBytes::from_text(state, source)?;
    let bytes = trim_bytes(loan.bytes(), state.get_reg(p.mode)).ok()?;
    if bytes.len() <= 6 {
        return None;
    }
    let mut out = Commit {
        words: [Value::unit(); WIDTH],
        dirty: bit(p.dst),
        aliases: bit(p.dst),
        drops: [0; WIDTH],
        handler: None,
        last_eq: state.last_generic_eq,
        extra: 0,
        len: bytes.len(),
        resume: 0,
    };
    let mut at = 0;
    loop {
        let &(op, end) = p.steps.get(at)?;
        at += 1;
        out.extra += 1;
        let alias = |r| out.aliases & bit(r) != 0;
        let read = |r: Reg| {
            if alias(r) {
                None
            } else if out.dirty & bit(r) != 0 {
                Some(out.words[r.0 as usize])
            } else {
                Some(state.get_reg(r))
            }
        };
        let (dst, value) = match op {
            Op::Exit => return None,
            Op::Move(dst, src) if alias(src) => {
                out.aliases |= bit(dst);
                out.dirty |= bit(dst);
                continue;
            }
            Op::Move(dst, src) => (dst, read(src)?),
            Op::Load(dst, v) => (dst, v),
            Op::Literal(dst, id) => {
                // A cache miss can allocate or diagnose a corrupt pool.
                let v = state.literal_cache.get(id as usize).copied().flatten()?;
                if !v.is_small_string() && !v.is_regular_ptr() {
                    return None;
                }
                (dst, v)
            }
            Op::Add(dst, a, b) => {
                let (a, b) = (read(a)?, read(b)?);
                if !a.is_inline_int() || !b.is_inline_int() {
                    return None;
                }
                let n = scalar_run::arithmetic(Opcode::AddI, a.as_i64(), b.as_i64())?;
                if !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&n) {
                    return None;
                }
                (dst, Value::from_i64(n))
            }
            Op::Eq(dst, a, b) => {
                let (a, b) = (read(a)?, read(b)?);
                if !a.is_small_string() || !b.is_small_string() {
                    return None;
                }
                // No owner can select a protocol method for two inline
                // strings. Match deep_value_eq's identity shortcut, then
                // compare the same UTF-8 values without building two Strings.
                let equal = if a.to_bits() == b.to_bits() {
                    true
                } else {
                    let (a, b) = (a.as_small_string(), b.as_small_string());
                    std::str::from_utf8(a.as_bytes()).ok()?
                        == std::str::from_utf8(b.as_bytes()).ok()?
                };
                out.last_eq = Some((dst, a, b, u32::from(end)));
                (dst, Value::from_bool(equal))
            }
            Op::Not(dst, src) => {
                let v = read(src)?;
                if !v.is_bool() {
                    return None;
                }
                if let Some(memo) = &mut out.last_eq
                    && memo.0 == src
                {
                    memo.0 = dst;
                    memo.3 = u32::from(end);
                }
                (dst, Value::from_bool(!v.is_truthy()))
            }
            Op::Affix(dst, text, other, prefix) => {
                if !alias(text) {
                    return None;
                }
                let v = read(other)?;
                let pattern = if v.is_small_string() {
                    BorrowedBytes::Inline(v.as_small_string())
                } else if v.is_regular_ptr() {
                    BorrowedBytes::from_text(state, v)?
                } else {
                    return None;
                };
                let result = if prefix {
                    bytes.starts_with(pattern.bytes())
                } else {
                    bytes.ends_with(pattern.bytes())
                };
                (dst, Value::from_bool(result))
            }
            Op::Handler(pc) => {
                if out.handler.replace(pc).is_some() {
                    return None;
                }
                continue;
            }
            Op::Jump(target) => {
                at = usize::from(target);
                continue;
            }
            Op::Branch(src, taken, target) => {
                let cond = read(src)?;
                if !cond.is_bool() {
                    return None;
                }
                if cond.is_truthy() == taken {
                    at = usize::from(target);
                }
                continue;
            }
            Op::Drop(r, dead) => {
                out.drops[r.0 as usize] += 1;
                if alias(r) {
                    out.dirty |= bit(r);
                    out.aliases &= !bit(r);
                    out.words[r.0 as usize] = Value::unit();
                    if out.aliases != 0 && !(dead && out.aliases == bit(p.dst)) {
                        return None;
                    }
                    out.resume = u32::from(end);
                    return Some(out);
                }
                let v = read(r)?;
                if !v.is_unit() && !v.is_small_string() {
                    let text = TextStorage::checked(state, v).ok()?;
                    text.validate_release(state).ok()?;
                    if !text
                        .object
                        .header()
                        .flags
                        .contains(ObjectFlags::MODULE_LITERAL)
                    {
                        return None;
                    }
                }
                (r, Value::unit())
            }
        };
        if alias(dst) {
            return None;
        }
        out.dirty |= bit(dst);
        out.words[dst.0 as usize] = value;
    }
}

#[cfg(test)]
#[path = "../../../../../../../tests/unit/trim_loan.rs"]
mod tests;
