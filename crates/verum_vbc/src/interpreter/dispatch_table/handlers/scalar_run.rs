//! A bounded execution window over the original VBC stream.
//!
//! There are no relocated branch targets or cached register addresses.
//! A failed guard leaves the first unconsumed opcode to normal dispatch.
//! Backward jumps can also run complete numeric rounds before returning.
//! A linked direct call must complete through a checked private return.
//! Never enter a physical frame or other reentrant operation here.
use super::super::{InterpreterState, POLL_MASK};
use super::{arith_helpers::inline_int_i64, cbgr, copy_typed, data_movement, float_arith};
use crate::encoding;
use crate::instruction::{ExtendedSubOpcode, Opcode, Reg};
use crate::module::FunctionId;
use crate::types::{TypeId, TypeRef};
use crate::value::{MAX_SMALL_INT, MIN_SMALL_INT, Value};
use verum_common::{Heap, List, Maybe};

mod direct_call;
mod float_region;
mod indexed_reads;
pub(crate) use indexed_reads::ReaderEdge;
mod integer_region;
mod loop_region;
mod method_call;
pub(super) use method_call::Site as MethodSite;
pub(in crate::interpreter) use float_region::Cache as FloatCache;
pub(in crate::interpreter) use indexed_reads::{
    Cache as ReadCache, ObserverImage, ProjectionEdge, TurnValues, run_observers,
};
pub(in crate::interpreter) use integer_region::Cache as IntegerCache;
pub(super) use integer_region::{confirm_float_conversion, integer_to_float};
pub(in crate::interpreter) use loop_region::Cache as LoopCache;
pub(in super::super) use loop_region::indexed::run as run_indexed;

struct Site<P> {
    function: FunctionId,
    pc: usize,
    plan: Maybe<Heap<P>>,
}

// Each region family has its own slots, cleared by transient::Sites::admit.
// Remember negative decisions too. Collisions never evict a warm site.
#[derive(Default)]
struct SiteCache<P> {
    sites: List<Maybe<Site<P>>>,
}

impl<P> SiteCache<P> {
    #[inline]
    fn find(
        &mut self,
        function: FunctionId,
        pc: usize,
        prepare: impl FnOnce() -> Maybe<P>,
    ) -> Maybe<&P> {
        const SITES: usize = 32;
        if self.sites.is_empty() {
            self.sites.resize_with(SITES, || None);
        }
        let index = ((function.0 as usize).wrapping_mul(31) ^ pc ^ (pc >> 5)) % SITES;
        let site = self.sites[index].get_or_insert_with(|| Site {
            function,
            pc,
            plan: prepare().map(Heap::new),
        });
        if site.function != function || site.pc != pc {
            return None;
        }
        site.plan.as_deref()
    }
}

#[inline(always)]
pub(super) fn arithmetic(op: Opcode, a: i64, b: i64) -> Maybe<i64> {
    Some(match op {
        Opcode::AddI => a.wrapping_add(b),
        Opcode::SubI => a.wrapping_sub(b),
        Opcode::MulI => a.wrapping_mul(b),
        // A zero divisor leaves the region uncommitted. The ordinary
        // instruction is responsible for the exact fault PC and budget.
        Opcode::DivI if b != 0 => a.wrapping_div(b),
        Opcode::ModI if b != 0 => a.wrapping_rem(b),
        _ => return None,
    })
}

/// Keep the semantics of the table path and of a scalar run together.
/// Boxed integers, references and erased operands need the full handler.
#[inline(always)]
pub(super) fn binary(op: Opcode, a: Value, b: Value) -> Maybe<Value> {
    if !a.is_inline_int() || !b.is_inline_int() {
        return None;
    }
    let a = inline_int_i64(a);
    let b = inline_int_i64(b);
    Some(match op {
        Opcode::LtI => Value::from_bool(a < b),
        Opcode::LeI => Value::from_bool(a <= b),
        Opcode::GtI => Value::from_bool(a > b),
        Opcode::GeI => Value::from_bool(a >= b),
        _ => Value::try_from_i64(arithmetic(op, a, b)?).ok()?,
    })
}

pub(super) use super::super::may_publish;

// Eight ordinary instructions fit entirely between two adjacent cancellation
// polls. Leave the end of a polling interval to the ordinary dispatcher.
const WIDTH: u64 = 8;

#[inline(always)]
pub(in super::super) fn run(state: &mut InterpreterState, bytes: &[u8], start: usize) -> bool {
    // The dispatcher already charged the first opcode. Do not speculate
    // over an interrupt, an operand envelope, or an observable instruction.
    let count = state.global_instruction_count;
    if state.config.count_instructions || state.cbgr_diagnostics.is_some() {
        return false;
    }
    let width = if count & POLL_MASK > POLL_MASK + 1 - WIDTH
        || (state.config.max_instructions != 0
            && state.config.max_instructions.saturating_sub(count) < WIDTH - 1)
    {
        // Only the charged opcode is safe here. A complete integer region
        // independently checks its exact cost and any intervening poll.
        if !matches!(
            bytes.get(start).and_then(|b| Opcode::from_byte(*b)),
            Some(Opcode::MulI | Opcode::AddI | Opcode::SubI)
        ) {
            return false;
        }
        1
    } else {
        WIDTH
    };
    let frame = state
        .call_stack
        .current()
        .expect("dispatch requires a current frame");
    let func_id = frame.function;
    let has_jit = state.baseline_jit.is_some();
    let bound = frame.operand_end as usize;
    let code = &bytes[..bound.min(bytes.len())];
    let slots = frame.reg_count;
    let mut cursor = start;
    let mut completed = 0;
    let mut conditional_end = None;
    let mut backedge = None;
    while completed < width {
        let Some(&byte) = code.get(cursor) else { break };
        let mut next = cursor + 1;
        let Some(op) = Opcode::from_byte(byte) else {
            break;
        };
        // Yield straight-line scalar batching right before a verified baseline
        // JIT OSR loop header so iteration 0 enters native OSR directly instead
        // of being absorbed by Tier-0 `scalar_run` / `indexed_reads`.
        if has_jit
            && completed > 0
            && matches!(
                op,
                Opcode::EqI
                    | Opcode::NeI
                    | Opcode::LtI
                    | Opcode::LeI
                    | Opcode::GtI
                    | Opcode::GeI
                    | Opcode::EqF
                    | Opcode::NeF
                    | Opcode::LtF
                    | Opcode::LeF
                    | Opcode::GtF
                    | Opcode::GeF
                    | Opcode::JmpEq
                    | Opcode::JmpNe
                    | Opcode::JmpLt
                    | Opcode::JmpLe
                    | Opcode::JmpGt
                    | Opcode::JmpGe
                    | Opcode::Len
            )
            && state.baseline_jit_may_osr(func_id, cursor as u32)
        {
            break;
        }
        match op {
            Opcode::GetF => {
                // A short-wire admission hint only. The region decoder still
                // checks every operand and the actual successor boundaries.
                if indexed_reads::field_candidate(code, cursor)
                    && indexed_reads::run(state, code, cursor, completed)
                {
                    return true;
                }
                break;
            }
            Opcode::Mov => {
                let Some(&[dst, src]) = code.get(next..next + 2) else {
                    break;
                };
                if (dst | src) >= 128 || u16::from(dst.max(src)) >= slots {
                    break;
                }
                data_movement::move_register(state, Reg(dst.into()), Reg(src.into()));
                next += 2;
            }
            Opcode::LoadI => {
                // A read region may extend the current straight-line prefix.
                // Its budget includes the prefix already executed below.
                if code.get(next + 2) == Some(&(Opcode::MulI as u8))
                    && indexed_reads::run(state, code, cursor, completed)
                {
                    return true;
                }
                let Some(&dst) = code.get(next) else { break };
                if dst >= 128 || u16::from(dst) >= slots {
                    break;
                }
                next += 1;
                let Ok(n) = encoding::decode_signed_varint(code, &mut next) else {
                    break;
                };
                // A failed admission must leave this instruction at the cursor.
                // Ordinary dispatch charges it and reports the precise fault.
                let Ok(value) = Value::try_from_i64(n) else {
                    break;
                };
                data_movement::set_constant(state, Reg(dst.into()), value);
            }
            Opcode::AddI
            | Opcode::SubI
            | Opcode::MulI
            | Opcode::LtI
            | Opcode::LeI
            | Opcode::GtI
            | Opcode::GeI => {
                let Some(&[dst, a, b]) = code.get(next..next + 3) else {
                    break;
                };
                if (dst | a | b) >= 128 || u16::from(dst.max(a).max(b)) >= slots {
                    break;
                }
                let a = state.get_reg(Reg(a.into()));
                let b = state.get_reg(Reg(b.into()));
                let value = if matches!(op, Opcode::MulI | Opcode::AddI | Opcode::SubI) {
                    if !a.is_inline_int() || !b.is_inline_int() {
                        break;
                    }
                    let Some(n) = arithmetic(op, inline_int_i64(a), inline_int_i64(b)) else {
                        break;
                    };
                    if !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&n)
                        && integer_region::run(state, code, cursor, completed, dst, n).is_some()
                    {
                        return true;
                    }
                    let Ok(value) = Value::try_from_i64(n) else {
                        break;
                    };
                    value
                } else if let Some(value) = binary(op, a, b) {
                    value
                } else {
                    break;
                };
                state.set_reg(Reg(dst.into()), value);
                next += 3;
            }
            Opcode::AddF
            | Opcode::SubF
            | Opcode::MulF
            | Opcode::DivF
            | Opcode::NegF
            | Opcode::AbsF => {
                if state.grad_recording
                    || state.scalar_recording.is_some()
                    || state.hessian_input.is_some()
                    || !state.registers.direct_access()
                {
                    break;
                }
                if float_region::candidate(code, cursor)
                    && float_region::run(state, code, cursor, completed)
                {
                    return true;
                }
                // An ungrouped unary must use the table's own wire width,
                // reference handling and differentiation diagnostics.
                if matches!(op, Opcode::NegF | Opcode::AbsF) {
                    break;
                }
                let Some(&[dst, a, b]) = code.get(next..next + 3) else {
                    break;
                };
                if (dst | a | b) >= 128 || u16::from(dst.max(a).max(b)) >= slots {
                    break;
                }
                // The destination may alias either input. Publish every
                // rounded value before the next instruction can observe it.
                let Some(value) = float_arith::direct_binary(
                    op,
                    state.get_reg(Reg(a.into())),
                    state.get_reg(Reg(b.into())),
                ) else {
                    break;
                };
                state.set_reg(Reg(dst.into()), value);
                next += 3;
            }
            Opcode::Extended => {
                // Only a concrete, immediate type can skip the ownership walk.
                // All other type shapes use the full structural decoder.
                let Some(&sub) = code.get(next) else { break };
                next += 1;
                let dst = match sub {
                    x if x == ExtendedSubOpcode::DropTyped as u8 => None,
                    x if x == ExtendedSubOpcode::CloneTyped as u8 => {
                        let Some(&dst) = code.get(next) else { break };
                        if dst >= 128 || u16::from(dst) >= slots {
                            break;
                        }
                        next += 1;
                        Some(Reg(dst.into()))
                    }
                    _ => break,
                };
                let Some(&[src, tag, id]) = code.get(next..next + 3) else {
                    break;
                };
                if src >= 128
                    || u16::from(src) >= slots
                    || tag != crate::bytecode::CONCRETE_TYPE_TAG
                    || id >= 128
                {
                    break;
                }
                let src = Reg(src.into());
                let id = TypeId(id.into());
                if let Some(dst) = dst {
                    if !copy_typed::try_copy_leaf(state, dst, src, id) {
                        break;
                    }
                } else {
                    if state.config.typed_copy_limits.max_work == 0
                        || !crate::drop_plan::has_trivial_cleanup(&TypeRef::Concrete(id))
                    {
                        break;
                    }
                    cbgr::retire_typed_slot(state, src);
                }
                next += 3;
            }
            Opcode::Jmp | Opcode::JmpIf | Opcode::JmpNot if completed != 0 || op == Opcode::Jmp => {
                // Offsets are relative to the end of the actual wire operands.
                // Leave a bad register, truncated offset or out-of-window
                // destination to the handler with the branch PC still intact.
                let condition = if op == Opcode::Jmp {
                    None
                } else {
                    let Ok(reg) = encoding::decode_reg(code, &mut next) else {
                        break;
                    };
                    if reg.0 >= slots {
                        break;
                    }
                    Some(reg)
                };
                let Ok(delta) = crate::bytecode::decode_branch_offset(code, &mut next) else {
                    break;
                };
                let Some(target) = next.checked_add_signed(delta as isize) else {
                    break;
                };
                if target > code.len() {
                    break;
                }
                if op == Opcode::Jmp && target < cursor {
                    backedge = Some(next);
                }
                let taken = condition
                    .is_none_or(|reg| state.get_reg(reg).is_truthy() == (op == Opcode::JmpIf));
                conditional_end = condition.is_some().then_some(next);
                cursor = if taken { target } else { next };
                completed += 1;
                break;
            }
            _ => break,
        }
        cursor = next;
        completed += 1;
    }
    if completed == 0 {
        return false;
    }
    state.set_pc(cursor as u32);
    state.global_instruction_count += completed - 1;
    if let Some(end) = backedge {
        if !(has_jit && state.baseline_jit_may_osr(func_id, cursor as u32)) {
            loop_region::repeat(state, code, cursor, end);
        }
    } else if let Some(end) = conditional_end {
        crate::interpreter::transient::conditional_edge(state, end as u32, cursor as u32);
    }
    true
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/scalar_run.rs"]
mod tests;
