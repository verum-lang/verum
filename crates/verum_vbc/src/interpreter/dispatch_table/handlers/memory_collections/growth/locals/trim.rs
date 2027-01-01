//! Keep the trimmed range borrowed only while its checked source is immutably
//! accessible. End the loan before any escape, allocation, suspension or
//! guest call. Only an uncommitted miss can replay the original Trim.

use super::{FunctionId, InterpreterState, Locals, Maybe, Reg, Value, eligible, slot_generation};
use crate::{
    instruction::{Opcode, TextSubOpcode},
    interpreter::{
        dispatch_table::{
            handlers::{
                byte_ops::{BorrowedBytes, TextReads},
                cbgr, exceptions, scalar_run,
                envelope::with_envelope,
                text_storage::{materialize_trim, small_subslice, trim_bounds},
            },
            live_jit_poll_window, may_publish,
        },
        InterpreterResult,
        env_flags::{self, Flag},
        transient::{
            ProofSlots,
            trim::{Group, Op, Program, SITES, WIDTH},
        },
    },
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};

/// Both positive and negative body decisions belong to one admitted image.
/// Maintain the original total budget of 32 retained producer windows.
#[derive(Default)]
pub(super) struct Groups {
    functions: ProofSlots<FunctionId, Group, SITES>,
    planned: usize,
}

pub(super) type Cache = Maybe<verum_common::Heap<Groups>>;

impl Groups {
    fn ensure(&mut self, module: &crate::VbcModule, id: FunctionId, operand: u32) -> Maybe<u8> {
        let planned = &mut self.planned;
        self.functions.slot(id.0, id, || {
            let group = Group::lower(module, id, operand, SITES.checked_sub(*planned)?)?;
            *planned += group.len();
            Some(group)
        })
    }

    fn selected(&self, slot: u8, operand: u32) -> Maybe<&Program> {
        self.functions.selected(slot)?.1.at(operand)
    }
}

enum Finish {
    // Already the complete result of the ordinary Text codec. No heap
    // receipt, allocation charge or synthetic address belongs to it.
    Inline(Value),
    Retire(usize),
    Materialize { source: Reg, bounds: std::ops::Range<usize> },
}

struct Commit {
    words: [Value; WIDTH],
    drops: [u8; WIDTH],
    dirty: u64,
    aliases: u64,
    handler: Maybe<u16>,
    last_eq: Maybe<(Reg, Value, Value, u32)>,
    finish: Finish,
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
    pub(in crate::interpreter) fn execute_trim(
        state: &mut InterpreterState,
    ) -> InterpreterResult<bool> {
        let Some(ref result) = prepare(state) else {
            return Ok(false);
        };
        result.commit(state, materialize_trim)
    }
}

impl Commit {
    fn commit(
        &self,
        state: &mut InterpreterState,
        materialize: impl FnOnce(
            &mut InterpreterState,
            Value,
            std::ops::Range<usize>,
        ) -> InterpreterResult<Value>,
    ) -> InterpreterResult<bool> {
        // Borrow the evaluated register image through validation and publication.
        // A denied commit must not reserve storage or change any guest state.
        if validate(state, self).is_none() {
            return Ok(false);
        }
        let word = match self.finish {
            Finish::Inline(word) => word,
            Finish::Retire(len) => {
                let Some(retired) = state.heap.transient_text(len, |addr| {
                    !state.cbgr_mutable_ptrs.contains(&addr)
                        && !state.cbgr_allocations.contains(
                            &addr.wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize),
                        )
                }) else {
                    return Ok(false);
                };
                state.record_allocation();
                retired
            }
            Finish::Materialize { source, ref bounds } => {
                // Trim is charged but no prefix write or TryBegin has taken
                // effect. On allocation failure propagate once at Trim's end.
                let receiver = state.get_reg(source);
                with_envelope(state, |state, _| materialize(state, receiver, bounds.clone()))?
            }
        };
        if let Some(pc) = self.handler {
            exceptions::push_handler(state, usize::from(pc));
        }
        for r in registers(self.dirty) {
            for _ in 0..self.drops[r.0 as usize] {
                cbgr::retire_typed_slot(state, r);
            }
            let v = if self.aliases & bit(r) != 0 {
                word
            } else {
                self.words[r.0 as usize]
            };
            state.set_reg(r, v);
        }
        state.last_generic_eq = self.last_eq;
        if state.config.count_instructions {
            state.stats.instructions += self.extra;
        }
        state.global_instruction_count += self.extra;
        state.set_pc(self.resume);
        Ok(true)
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
    let slot = state
        .transient
        .local_lists
        .trims
        .get_or_insert_with(Default::default)
        .ensure(&state.module, frame.function, frame.pc)?;
    let program = state
        .transient
        .local_lists
        .trims
        .as_ref()?
        .selected(slot, frame.pc)?;
    evaluate(state, program)
}

fn validate(state: &InterpreterState, output: &Commit) -> Maybe<()> {
    let frame = state.call_stack.current()?;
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
        if !matches!(output.finish, Finish::Inline(_)) {
            state.stats.allocations.checked_add(1)?;
        }
    }
    // A real allocation can delay the first simulated operation. Never
    // carry a timed or cancellable poll past it, or advance the heap epoch.
    if matches!(output.finish, Finish::Materialize { .. })
        && (!state.heap.keeps_epoch_for_variant()
            || live_jit_poll_window(state).is_some_and(|window| output.extra >= window))
    {
        return None;
    }
    may_publish(state, count, end).then_some(())
}

fn evaluate(state: &InterpreterState, p: &Program) -> Maybe<Commit> {
    let source = state.get_reg(p.text);
    if !source.is_regular_ptr() && !source.is_small_string() {
        return None;
    }
    let mut reads = TextReads::new(state);
    let loan = reads.read(source)?;
    let bounds = trim_bounds(loan.bytes(), state.get_reg(p.mode)).ok()?;
    let bytes = loan.bytes().get(bounds.clone())?;
    // Use the same codec as ordinary Trim. Even a short result needs a
    // length-bearing record for NUL or incomplete UTF-8. It may retire
    // under the same closed loan as a longer result, never as an inline
    // word. PublishBefore still materializes its exact bytes on escape.
    let finish = match small_subslice(bytes) {
        Some(word) => Finish::Inline(word),
        None => Finish::Retire(bytes.len()),
    };
    let mut out = Commit {
        words: [Value::unit(); WIDTH],
        dirty: bit(p.dst),
        aliases: bit(p.dst),
        drops: [0; WIDTH],
        handler: None,
        last_eq: state.last_generic_eq,
        extra: 0,
        finish,
        resume: 0,
    };
    let mut at = 0;
    let mut tested = false;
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
            Op::PublishBefore { pc, cloned } => {
                if !tested || out.aliases == 0 || cloned.is_some_and(|r| !alias(r)) {
                    return None;
                }
                // This consumer executes once, at the normal dispatch boundary.
                out.extra -= 1;
                out.resume = u32::from(pc);
                if !matches!(out.finish, Finish::Inline(_)) {
                    out.finish = Finish::Materialize { source: p.text, bounds };
                }
                return Some(out);
            }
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
            Op::ByteLen(dst, text) => {
                if !alias(text) {
                    return None;
                }
                tested = true;
                (dst, Value::from_i64(i64::try_from(bytes.len()).ok()?))
            }
            Op::TextTest(dst, left, right, TextSubOpcode::Eq)
                if !alias(left) && !alias(right) =>
            {
                // Resolve both operands before writing dst, including earlier
                // local assignments. A register reference would observe the
                // pre-commit frame, so admit only direct immutable Text.
                let (a, b) = (read(left)?, read(right)?);
                let equal = if a.is_small_string() && b.is_small_string() {
                    a.to_bits() == b.to_bits()
                } else {
                    let direct = |v: Value| v.is_small_string() || v.is_regular_ptr();
                    if !direct(a) || !direct(b) {
                        return None;
                    }
                    let lhs = reads.read(a)?;
                    let rhs = reads.read(b)?;
                    lhs.bytes() == rhs.bytes()
                };
                // This instruction neither consumes the Trim result nor
                // produces a generic comparison diagnostic.
                (dst, Value::from_bool(equal))
            }
            Op::TextTest(dst, left, right, test) => {
                // Only checked byte equality is symmetric. Never substitute
                // this for generic equality, which can dispatch user code.
                let other = if alias(left) {
                    right
                } else if test == TextSubOpcode::Eq && alias(right) {
                    left
                } else {
                    return None;
                };
                let v = read(other)?;
                let pattern = if v.is_small_string() {
                    BorrowedBytes::Inline(v.as_small_string())
                } else if v.is_regular_ptr() {
                    reads.read(v)?
                } else {
                    return None;
                };
                tested = true;
                let result = match test {
                    TextSubOpcode::HasPrefix => bytes.starts_with(pattern.bytes()),
                    TextSubOpcode::HasSuffix => bytes.ends_with(pattern.bytes()),
                    TextSubOpcode::Eq => bytes == pattern.bytes(),
                    _ => return None,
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
                if !reads.storage_unchanged(read(r)?) {
                    return None;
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
