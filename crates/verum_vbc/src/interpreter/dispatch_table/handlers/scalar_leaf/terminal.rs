//! A terminal numeric region owns the complete interval through Ret. Private
//! UInt64 intermediates stay as raw lanes, including across direct calls.
//! A body that may expose a frame, return an address, or stop before Ret
//! runs normally. No side-table handle is created during speculation.

use super::super::super::{DispatchResult, do_return};
use super::super::direct_calls::Sites;
use super::{
    ArithSubOpcode, Flag, FunctionId, I, InterpreterState, List, Maybe, Opcode, POLL_MASK, Reg,
    TypeId, TypeRef, Value, cbgr, decode_instruction, encoding, env_flags, transient,
};
use crate::{
    instruction::BitwiseOp,
    interpreter::InterpreterResult,
    module::{ConstId, Constant, FunctionDescriptor},
    parameter_convention::ParameterConvention,
};

const SLOTS: usize = 24;
const STEPS: usize = 48;
// Cap operand-byte copies independently of the instruction count. In
// particular, ArithExtended carries a length-delimited operand buffer.
const MAX_BYTES: usize = STEPS * 32;
const INPUTS: usize = 4;
const LANES: usize = STEPS + INPUTS;
const MAX_PLANS: usize = 256;
const SEEN: u16 = u16::MAX - 1;
const REJECTED: u16 = u16::MAX;

#[derive(Default)]
pub(super) struct Cache {
    index: List<u16>,
    plans: List<Plan>,
}

#[derive(Clone, Copy)]
enum Lane {
    Float(u8),
    Word(u8),
}

impl Lane {
    fn word(self) -> Maybe<u8> {
        if let Self::Word(v) = self {
            Some(v)
        } else {
            None
        }
    }

    fn float(self) -> Maybe<u8> {
        if let Self::Float(v) = self {
            Some(v)
        } else {
            None
        }
    }

    fn ty(self) -> TypeRef {
        TypeRef::Concrete(match self {
            Self::Word(_) => TypeId::U64,
            Self::Float(_) => TypeId::FLOAT,
        })
    }
}

enum Op {
    Constant(ConstId),
    Literal(u64),
    Bitwise(BitwiseOp, u8, u8),
    ExactFloat(u8),
}

#[derive(Default)]
struct Plan {
    inputs: u8,
    steps: u8,
    output: u8,
    return_pc: u32,
    end: u32,
    ops: List<Op>,
    calls: List<(u16, FunctionId)>,
    increments: List<u16>,
    drops: List<Reg>,
}

struct Frame {
    slots: [Maybe<Lane>; SLOTS],
    width: u16,
}

impl Frame {
    fn new(f: &FunctionDescriptor) -> Maybe<Self> {
        let width = f.register_count;
        let scalar = |ty: &TypeRef| matches!(ty, TypeRef::Concrete(TypeId::U64 | TypeId::FLOAT));
        if width as usize > SLOTS
            || f.arity() > width as usize
            || f.arity() > INPUTS
            || f.bytecode_length as usize > MAX_BYTES
            || f.closure_capture_count.is_some()
            || f.invocation_type_params != 0
            || !f.type_params.is_empty()
            || f.is_generator
            // Reject structural descriptors before semantic comparisons.
            || !scalar(&f.return_type)
            || f.params.iter().any(|p| !scalar(&p.type_ref))
            || f.semantic_return
                .as_ref()
                .is_some_and(|ty| ty != &f.return_type)
            || f.semantic_params.as_ref().is_some_and(|params| {
                params.len() != f.params.len()
                    || params
                        .iter()
                        .zip(&f.params)
                        .any(|(ty, p)| ty.as_ref().is_some_and(|ty| ty != &p.type_ref))
            })
        {
            return None;
        }
        let mut slots = [None; SLOTS];
        for (i, param) in f.params.iter().enumerate() {
            slots[i] = Some(match param.type_ref {
                TypeRef::Concrete(TypeId::FLOAT) => Lane::Float(i as u8),
                TypeRef::Concrete(TypeId::U64) => Lane::Word(i as u8),
                _ => return None,
            });
        }
        Some(Self { slots, width })
    }

    fn get(&self, reg: Reg) -> Maybe<Lane> {
        *self.slots.get(usize::from(reg.0))?
    }

    fn set(&mut self, reg: Reg, lane: Maybe<Lane>) -> Maybe<()> {
        if reg.0 >= self.width {
            return None;
        }
        self.slots[usize::from(reg.0)] = lane;
        Some(())
    }
}

impl Plan {
    fn emit(&mut self, op: Op) -> u8 {
        let index = self.inputs as usize + self.ops.len();
        debug_assert!(index < LANES);
        self.ops.push(op);
        index as u8
    }

    // Only one direct level, and the whole expanded graph has one budget.
    fn lower(
        &mut self,
        state: &InterpreterState,
        f: &FunctionDescriptor,
        mut frame: Frame,
        outer: bool,
    ) -> Maybe<Lane> {
        let start = f.bytecode_offset as usize;
        let code = state
            .module
            .bytecode
            .get(start..start.checked_add(f.bytecode_length as usize)?)?;
        let mut pc = 0;
        while usize::from(self.steps) < STEPS {
            let origin = pc;
            let op = Opcode::from_byte(*code.get(pc)?)?;
            // No type trees, vector operands or open control-flow edges.
            let instruction = match op {
                Opcode::Mov | Opcode::Extended | Opcode::ArithExtended | Opcode::Ret => {
                    super::decode(code, &mut pc)?.1
                }
                Opcode::LoadK
                | Opcode::LoadI
                | Opcode::Band
                | Opcode::Bor
                | Opcode::Bxor
                | Opcode::Call => decode_instruction(code, &mut pc).ok()?,
                _ => return None,
            };
            self.steps += 1;
            let (dst, lane) = match instruction {
                I::Mov { dst, src } => (dst, frame.get(src)?),
                I::LoadK { dst, const_id } => {
                    let id = ConstId(const_id);
                    if !matches!(state.module.get_constant(id)?, Constant::Int(_)) {
                        return None;
                    }
                    (dst, Lane::Word(self.emit(Op::Constant(id))))
                }
                I::LoadI { dst, value } => (dst, Lane::Word(self.emit(Op::Literal(value as u64)))),
                I::Bitwise { dst, op, a, b } => {
                    let left = frame.get(a)?.word()?;
                    let right = frame.get(b)?.word()?;
                    (dst, Lane::Word(self.emit(Op::Bitwise(op, left, right))))
                }
                I::ArithExtended { sub_op, operands } => {
                    let mut pos = 0;
                    let dst = encoding::decode_reg(&operands, &mut pos).ok()?;
                    let src = encoding::decode_reg(&operands, &mut pos).ok()?;
                    if pos != operands.len() {
                        return None;
                    }
                    let lane = frame.get(src)?;
                    match ArithSubOpcode::from_byte(sub_op)? {
                        ArithSubOpcode::F64ToBits => (dst, Lane::Word(lane.float()?)),
                        ArithSubOpcode::F64FromBits => {
                            (dst, Lane::Float(self.emit(Op::ExactFloat(lane.word()?))))
                        }
                        _ => return None,
                    }
                }
                I::DropTyped { src, type_ref } => {
                    if frame.get(src)?.ty() != type_ref
                        || !crate::drop_plan::has_trivial_cleanup(&type_ref)
                    {
                        return None;
                    }
                    frame.set(src, None)?;
                    if outer {
                        self.drops.push(src);
                    } else {
                        self.increments[usize::from(src.0)] += 1;
                    }
                    continue;
                }
                I::Call { dst, func_id, args } if outer => {
                    let target = FunctionId(func_id);
                    let operand = u16::try_from(origin + 1).ok()?;
                    let selected = Sites::plain_body(state, f.id, operand)?;
                    let child = state.module.get_function(target)?;
                    let mut next = Frame::new(child)?;
                    if child.id != target
                        || !transient::verified_entry(state, target)
                        || selected.target != target
                        || selected.resume as usize != pc
                        || selected.dst != dst
                        || selected.args.start != args.start
                        || selected.args.count != args.count
                        || selected.registers != next.width
                        || args.count as usize != child.arity()
                        || !ParameterConvention::checked(child)
                            .ok()?
                            .accepts(ParameterConvention::checked(f).ok()?)
                    {
                        return None;
                    }
                    for (i, param) in child.params.iter().enumerate() {
                        let lane = frame.get(Reg(args.start.0.checked_add(i as u16)?))?;
                        if lane.ty() != param.type_ref {
                            return None;
                        }
                        next.slots[i] = Some(lane);
                    }
                    self.calls.push((operand, target));
                    let width = usize::from(next.width);
                    if self.increments.len() < width {
                        self.increments.resize(width, 0);
                    }
                    for delta in &mut self.increments.as_mut_slice()[..width] {
                        *delta += 2;
                    }
                    (dst, self.lower(state, child, next, false)?)
                }
                I::Ret { value } => {
                    let lane = frame.get(value)?;
                    if pc != code.len() || lane.ty() != f.return_type {
                        return None;
                    }
                    if outer {
                        self.return_pc = origin as u32;
                        self.end = pc as u32;
                    }
                    return Some(lane);
                }
                _ => return None,
            };
            frame.set(dst, Some(lane))?;
        }
        None
    }

    #[cold]
    fn build(state: &InterpreterState, f: &FunctionDescriptor) -> Maybe<Self> {
        let frame = Frame::new(f)?;
        let mut plan = Self {
            inputs: f.arity() as u8,
            ..Self::default()
        };
        if !f
            .params
            .iter()
            .all(|p| p.type_ref == TypeRef::Concrete(TypeId::FLOAT))
        {
            return None;
        }
        plan.output = plan.lower(state, f, frame, true)?.float()?;
        (!plan.ops.is_empty() && !plan.calls.is_empty()).then_some(plan)
    }

    // Validate every conversion, even when a later Mov discards it.
    fn evaluate(&self, state: &InterpreterState) -> Maybe<Value> {
        let mut lanes = [0u64; LANES];
        for i in 0..self.inputs {
            lanes[usize::from(i)] = state.get_reg(Reg(u16::from(i))).try_as_f64()?.to_bits();
        }
        for (index, op) in self.ops.iter().enumerate() {
            lanes[usize::from(self.inputs) + index] = match *op {
                Op::Constant(id) => {
                    let constant = state.module.get_constant(id)?;
                    let Constant::Int(n) = constant else {
                        return None;
                    };
                    // Only the raw word is used inside this returning frame.
                    if let Some(Some(handle)) = state.literal_cache.get(id.0 as usize)
                        && !super::super::super::matches_integer_literal(*handle, constant)
                    {
                        return None;
                    }
                    *n as u64
                }
                Op::Literal(n) => n,
                Op::Bitwise(op, a, b) => {
                    let (a, b) = (lanes[usize::from(a)], lanes[usize::from(b)]);
                    match op {
                        BitwiseOp::And => a & b,
                        BitwiseOp::Or => a | b,
                        BitwiseOp::Xor => a ^ b,
                        _ => return None,
                    }
                }
                Op::ExactFloat(a) => {
                    let raw = lanes[usize::from(a)];
                    Value::try_from_f64_bits(raw)?;
                    raw
                }
            };
        }
        Value::try_from_f64_bits(lanes[usize::from(self.output)])
    }
}

fn lookup(state: &mut InterpreterState, id: FunctionId) -> Maybe<usize> {
    let f = state.module.get_function(id)?;
    let key = usize::try_from(id.0).ok()?;
    if f.return_type != TypeRef::Concrete(TypeId::FLOAT) || f.id != id || key >= 65536 {
        return None;
    }
    let cache = &mut state.transient.leaves.terminal;
    if cache.index.len() <= key {
        cache.index.resize((key + 1).next_power_of_two(), 0);
    }
    match cache.index[key] {
        0 => {
            cache.index[key] = SEEN;
            None
        }
        REJECTED => None,
        SEEN => {
            cache.index[key] = REJECTED;
            if cache.plans.len() == MAX_PLANS {
                return None;
            }
            let plan = Plan::build(state, f)?;
            let cache = &mut state.transient.leaves.terminal;
            let index = cache.plans.len();
            cache.plans.push(plan);
            cache.index[key] = (index + 1) as u16;
            Some(index)
        }
        ordinal => Some(usize::from(ordinal - 1)),
    }
}

pub(in crate::interpreter::dispatch_table) fn terminal_return(
    state: &mut InterpreterState,
    id: FunctionId,
) -> Maybe<(usize, InterpreterResult<DispatchResult>)> {
    if !transient::verified_entry(state, id)
        || state.config.count_instructions
        || state.config.trace_enabled
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || state.config.typed_copy_limits.max_work == 0
        || env_flags::is_set(Flag::TraceExceptions)
    {
        return None;
    }
    let key = lookup(state, id)?;
    let plan = &state.transient.leaves.terminal.plans[key];
    let frame = state.call_stack.current()?;
    let base = frame.reg_base;
    let child = base.checked_add(u32::from(frame.reg_count))?;
    let depth = state.call_stack.depth();
    let count = state.global_instruction_count;
    let end = count.checked_add(u64::from(plan.steps) - 1)?;
    if !frame.parameter_convention_checked
        || frame.pc != 0
        || frame.function != id
        || frame.reg_count != state.module.get_function(id)?.register_count
        || frame.operand_end != u32::MAX
        || child as usize != state.registers.top()
        || state.call_stack.parent().is_some_and(|caller| {
            caller.reg_base.checked_add(u32::from(caller.reg_count)) != Some(base)
                || caller.reg_base != frame.caller_base
                || frame.return_reg.0 >= caller.reg_count
        })
        || state.call_stack.current_generic_witnesses().is_some()
        || !state.call_stack.can_push()
        || state.pending_call_witness.is_some()
        || state
            .exception_handlers
            .peek()
            .is_some_and(|h| h.stack_depth > depth)
        || state.transient.local_lists.departing(depth)
        || state.transient.local_lists.departing(depth + 1)
        || (state.config.max_instructions != 0 && end > state.config.max_instructions)
        || plan.calls.iter().any(|&(pc, target)| {
            Sites::plain_body(state, id, pc).is_none_or(|body| body.target != target)
        })
    {
        return None;
    }
    let value = plan.evaluate(state)?;
    // Never skip a mutable cancellation poll. A monotone deadline still
    // ahead after pure evaluation was also ahead at every earlier poll.
    // An expired deadline replays at its precise wire instruction.
    if count & !POLL_MASK != end & !POLL_MASK
        && (state.config.cancel_flag.is_some()
            || state
                .dispatch_deadline
                .is_some_and(|d| std::time::Instant::now() >= d))
    {
        return None;
    }
    if !state
        .registers
        .try_retire_scalar_frames(child, &plan.increments)
    {
        return None;
    }
    // Both frames are private until retirement. No register address can
    // have escaped and no poll, callback or recoverable exit remains.
    // Preserve all generations; only the scalar result crosses the return.
    state.context_stack.end_scope(depth + 1);
    for &reg in &plan.drops {
        cbgr::retire_register(&mut state.registers, base, reg);
    }
    let site = plan.return_pc as usize;
    state.global_instruction_count = end;
    state.set_pc(plan.end);
    Some((site, do_return(state, value)))
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/scalar_terminal.rs"]
mod tests;
