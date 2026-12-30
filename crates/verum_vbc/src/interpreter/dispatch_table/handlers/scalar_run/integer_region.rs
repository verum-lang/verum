//! Keep a wide arithmetic result in an i64 lane while a straight-line
//! expression consumes it. Only a later definition of the same physical
//! register can kill a version. A move keeps the old version alive, even if
//! the moved-to register is only a scratch slot at the boundary.
use super::{InterpreterState, Opcode, Reg, Value, arithmetic, encoding, float_region};
use crate::{
    interpreter::{
        bound_cache::prefix::Site,
        env_flags::{Flag, is_set},
        transient,
    },
    module::{ConstId, Constant, FunctionId},
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};
use verum_common::{Heap, List, Maybe};

const STEPS: usize = 16;
const FIRST: usize = 2 * STEPS;
const LANES: usize = FIRST + STEPS;
const EMPTY: u8 = u8::MAX;
const _: () = assert!(LANES < EMPTY as usize);

#[derive(Default)]
pub(in crate::interpreter) struct Cache {
    programs: super::SiteCache<Plan>,
    awaiting: Maybe<(FunctionId, usize)>,
}

pub(in super::super) fn integer_to_float(n: i64) -> Value {
    Value::from_f64(n as f64)
}

// Only an actual, plain primitive dispatch can certify a cast. At the same
// PC in the same admitted image, selector and declaration resolution are
// fixed for an unbound inline Int. Dynamic witnesses, projections, profiles
// and deref replays remain the method handler's responsibility.
pub(in super::super) fn confirm_float_conversion(state: &mut InterpreterState, pc: u32) {
    let Some((id, start)) = state.transient.integer_regions.awaiting.take() else {
        return;
    };
    if state.call_stack.current().is_none_or(|f| f.function != id)
        || !transient::verified_entry(state, id)
        || is_set(Flag::TraceCallmEq)
        || is_set(Flag::TraceTcp)
        || is_set(Flag::TracePushStr)
    {
        return;
    }
    let resume = state.pc();
    for site in state
        .transient
        .integer_regions
        .programs
        .sites
        .iter_mut()
        .flatten()
    {
        if site.function == id
            && site.pc == start
            && let Some(plan) = &mut site.plan
            && plan.resume == pc
            && let Some(cast) = &mut plan.cast
            && cast.after_call == Some(resume)
        {
            cast.confirmed = true;
            return;
        }
    }
}

struct Cast {
    confirmed: bool,
    // A wire conversion has no method boundary.
    after_call: Maybe<u32>,
    receiver: u8,
    retained: List<(u8, Reg)>,
    floats: float_region::Conversion,
}

impl Cast {
    fn prepare(code: &[u8], pc: usize, slots: u16, outputs: &[(u8, Reg)]) -> Maybe<Heap<Self>> {
        let opcode = *code.get(pc)?;
        if opcode != Opcode::CallM as u8 && opcode != Opcode::CvtIF as u8 {
            return None;
        }
        let mut next = pc + 1;
        let dst = encoding::decode_reg(code, &mut next).ok()?;
        let src = encoding::decode_reg(code, &mut next).ok()?;
        let after_call = if opcode == Opcode::CallM as u8 {
            crate::bytecode::decode_call_target(code, &mut next).ok()?;
            if encoding::decode_reg_range(code, &mut next).ok()?.count != 0 {
                return None;
            }
            Some(next.try_into().ok()?)
        } else {
            None
        };
        let &(receiver, _) = outputs.iter().find(|(_, reg)| *reg == src)?;
        let floats = float_region::Conversion::prepare(code, next, slots, dst)?;
        let retained = outputs
            .iter()
            .copied()
            .filter(|&(_, reg)| !floats.overwrites(reg))
            .collect::<List<_>>();
        if retained.len() == outputs.len() {
            return None;
        }
        Some(Heap::new(Self {
            confirmed: after_call.is_none(),
            after_call,
            receiver,
            retained,
            floats,
        }))
    }
}

enum Step {
    Literal(i64),
    Constant(ConstId),
    Binary(Opcode, u8, u8),
}

#[derive(Default)]
struct Plan {
    inputs: List<Reg>,
    operations: List<Step>,
    outputs: List<(u8, Reg)>,
    resume: u32,
    steps: u8,
    cast: Maybe<Heap<Cast>>,
}

impl Plan {
    fn read(&mut self, locals: &mut [u8; 128], reg: u8) -> u8 {
        let slot = &mut locals[usize::from(reg)];
        if *slot == EMPTY {
            *slot = self.inputs.len() as u8;
            self.inputs.push(Reg(reg.into()));
        }
        *slot
    }

    #[cold]
    fn prepare(code: &[u8], pc: usize, slots: u16, dst: u8) -> Maybe<Self> {
        // The caller already checked the three short operands and computed
        // the first result. No earlier register read has crossed a write.
        let mut plan = Self {
            steps: 1,
            ..Self::default()
        };
        let mut cursor = pc.checked_add(4)?;
        let mut locals = [EMPTY; 128];
        locals[usize::from(dst)] = FIRST as u8;
        let mut writes = 1u128 << dst;
        let reg = |n: u8| (n < 128 && u16::from(n) < slots).then_some(n);
        while usize::from(plan.steps) < STEPS && cursor < code.len() {
            let mut next = cursor + 1;
            let op = Opcode::from_byte(code[cursor])?;
            let lane = (FIRST + 1 + plan.operations.len()) as u8;
            let (dst, lane) = match op {
                Opcode::AddI | Opcode::SubI | Opcode::MulI | Opcode::DivI | Opcode::ModI => {
                    let &[dst, a, b] = code.get(next..next + 3)? else {
                        return None;
                    };
                    let lhs = plan.read(&mut locals, reg(a)?);
                    let rhs = plan.read(&mut locals, reg(b)?);
                    plan.operations.push(Step::Binary(op, lhs, rhs));
                    next += 3;
                    (reg(dst)?, lane)
                }
                Opcode::LoadI | Opcode::LoadK => {
                    let dst = reg(*code.get(next)?)?;
                    next += 1;
                    plan.operations.push(if op == Opcode::LoadI {
                        Step::Literal(encoding::decode_signed_varint(code, &mut next).ok()?)
                    } else {
                        Step::Constant(ConstId(
                            encoding::decode_varint(code, &mut next)
                                .ok()?
                                .try_into()
                                .ok()?,
                        ))
                    });
                    (dst, lane)
                }
                Opcode::Mov => {
                    let &[dst, src] = code.get(next..next + 2)? else {
                        return None;
                    };
                    let version = locals[usize::from(reg(src)?)];
                    if version == EMPTY || usize::from(version) < FIRST {
                        break;
                    }
                    next += 2;
                    (reg(dst)?, version)
                }
                _ => break,
            };
            locals[usize::from(dst)] = lane;
            writes |= 1u128 << dst;
            cursor = next;
            plan.steps += 1;
        }
        // If even one alias of the original result survives, ordinary
        // execution already creates the minimum number of boxes for it.
        while writes != 0 {
            let dst = writes.trailing_zeros();
            let version = locals[dst as usize];
            if usize::from(version) == FIRST {
                return None;
            }
            plan.outputs.push((version, Reg(dst as u16)));
            writes &= writes - 1;
        }
        plan.outputs.sort_by_key(|&(version, _)| version);
        plan.resume = cursor.try_into().ok()?;
        plan.cast = Cast::prepare(code, cursor, slots, &plan.outputs);
        Some(plan)
    }
}

pub(super) fn run(
    state: &mut InterpreterState,
    code: &[u8],
    pc: usize,
    prefix: u64,
    dst: u8,
    first: i64,
) -> Maybe<()> {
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
    let allow_cast = Site::numeric(state).is_some();
    let watched = state.transient.watched_result();
    let plan = state
        .transient
        .integer_regions
        .programs
        .find(id, pc, || Plan::prepare(code, pc, frame.reg_count, dst))?;
    let count = state.global_instruction_count;
    let mut end = count.checked_add(prefix + u64::from(plan.steps) - 1)?;
    if state.config.max_instructions != 0 && end > state.config.max_instructions {
        return None;
    }
    let mut lanes = [0i64; LANES];
    lanes[FIRST] = first;
    for (slot, &input) in lanes.iter_mut().zip(&plan.inputs) {
        *slot = state.registers.get(base, input).try_as_u64_bits()? as i64;
    }
    for (i, op) in plan.operations.iter().enumerate() {
        lanes[FIRST + i + 1] = match *op {
            Step::Literal(n) => n,
            Step::Constant(id) => {
                if matches!(state.literal_cache.get(id.0 as usize), Some(Some(_))) {
                    return None;
                }
                let Constant::Int(n) = state.module.get_constant(id)? else {
                    return None;
                };
                // Preserve the LoadK handle of any literal that could survive
                // the region. Ordinary dispatch owns first materialization.
                if !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(n) {
                    return None;
                }
                *n
            }
            Step::Binary(op, a, b) => {
                let (a, b) = (lanes[usize::from(a)], lanes[usize::from(b)]);
                // On a zero divisor replay from the first instruction.
                // The ordinary handler owns the trap PC and every live slot.
                match op {
                    Opcode::DivI if b != 0 => a.wrapping_div(b),
                    Opcode::ModI if b != 0 => a.wrapping_rem(b),
                    _ => arithmetic(op, a, b)?,
                }
            }
        };
    }
    let mut outputs = plan.outputs.as_slice();
    let mut continuation = None;
    let mut observe = false;
    if let Some(cast) = &plan.cast
        && allow_cast
    {
        let n = lanes[usize::from(cast.receiver)];
        if !cast.confirmed {
            observe = true;
        } else if (cast.after_call.is_none() || (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&n))
            // Keep the observed owner untouched, including through the
            // speculative float suffix. The ordinary method owns any alias.
            && watched.is_none_or(|r| {
                !plan.outputs.iter().any(|&(_, dst)| dst == r) && !cast.floats.overwrites(r)
            })
            && let Some(after) = end.checked_add(cast.floats.steps())
            && (state.config.max_instructions == 0 || after <= state.config.max_instructions)
            && let Some(values) =
                cast.floats
                    .evaluate(&state.module, &state.literal_cache, integer_to_float(n))
        {
            end = after;
            outputs = cast.retained.as_slice();
            continuation = Some((cast, values));
        }
    }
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
    // No remaining exits. Share a single box between all surviving aliases of
    // each version, preserving the identity of independent equal definitions.
    if observe {
        state.transient.integer_regions.awaiting = Some((id, pc));
    }
    let mut last = EMPTY;
    let mut value = Value::unit();
    for &(version, reg) in outputs {
        if version != last {
            value = Value::from_i64(lanes[usize::from(version)]);
            last = version;
        }
        state.registers.set(base, reg, value);
    }
    #[cfg(feature = "dispatch_samples")]
    let with_float = continuation.is_some();
    let resume = if let Some((cast, values)) = continuation {
        let resume = cast.floats.publish(&mut state.registers, base, &values);
        if let Some(after_call) = cast.after_call {
            let call_count = end - (cast.floats.steps() - 1);
            let depth = state.call_stack.depth();
            state.transient.local_lists.begin_method(depth, true);
            if let Some(watch) = state.transient.take_watch() {
                // Only a method may discharge an outstanding obligation.
                state.set_pc(after_call);
                state.global_instruction_count = call_count;
                transient::selected_numeric(state, &watch);
            }
            state.transient.local_lists.selected_numeric(depth);
            state.transient.local_lists.end_method();
        }
        resume
    } else {
        plan.resume
    };
    state.global_instruction_count = end;
    state.set_pc(resume);
    #[cfg(feature = "dispatch_samples")]
    crate::interpreter::samples::region(if with_float { "integer_float" } else { "integer" });
    Some(())
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/integer_region.rs"]
mod tests;
