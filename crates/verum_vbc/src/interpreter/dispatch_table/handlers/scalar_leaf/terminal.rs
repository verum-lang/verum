//! A terminal numeric region owns the complete interval through Ret. Private
//! UInt64 intermediates stay as raw lanes, including across direct calls.
//! A closed owner transfer may forward the input record unchanged. Other
//! address returns and bodies that could expose a frame or stop before Ret
//! run normally. No side-table handle is created during speculation.

use super::super::super::{DispatchResult, do_return};
mod closed;
use super::{
    ArithSubOpcode, Flag, FunctionId, I, InterpreterState, List, Maybe, Opcode, Reg, TypeId,
    TypeRef, Value, cbgr, decode_instruction, encoding, env_flags, transient,
};
use crate::{
    instruction::{BitwiseOp, RegRange, UnaryFloatOp},
    interpreter::InterpreterResult,
    module::{ConstId, Constant, FunctionDescriptor},
    parameter_convention::ParameterConvention,
};

mod owner;
mod selection;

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
    constructors: owner::constructor::Recipes,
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

// The linear expression and a conditional block use the same typed
// arithmetic. Neither can populate the literal cache during speculation.
#[derive(Clone, Copy)]
enum FloatOp {
    Constant(ConstId),
    Binary(Opcode, u8, u8),
    Unary(UnaryFloatOp, u8),
}

impl FloatOp {
    #[inline]
    fn evaluate(self, state: &InterpreterState, read: impl Fn(u8) -> Maybe<Value>) -> Maybe<Value> {
        use super::super::float_arith;
        match self {
            Self::Constant(id) => {
                if matches!(state.literal_cache.get(id.0 as usize), Some(Some(_))) {
                    return None;
                }
                let Constant::Float(n) = state.module.get_constant(id)? else {
                    return None;
                };
                Value::try_from_f64_bits(n.to_bits())
            }
            Self::Binary(op, a, b) => float_arith::direct_binary(op, read(a)?, read(b)?),
            Self::Unary(op, src) => {
                let input = float_arith::direct_operand(read(src)?)?;
                Value::try_from_f64_bits(float_arith::unary(op, input).to_bits())
            }
        }
    }
}

enum Op {
    Constant(ConstId),
    Float(FloatOp),
    Literal(u64),
    Bitwise(BitwiseOp, u8, u8),
    ExactFloat(u8),
}

enum Lowered {
    Linear(Lane),
    Control,
}

#[derive(Default)]
struct Plan {
    inputs: u8,
    width: u16,
    steps: u8,
    output: u8,
    return_pc: u32,
    end: u32,
    ops: List<Op>,
    calls: List<closed::Edge>,
    // The outer lifetime followed by the sum of the (sequential)
    // children. An already entered outer frame retires only the suffix.
    increments: List<u16>,
    drops: List<Reg>,
    selection: Maybe<verum_common::Heap<selection::Graph>>,
    transfer: Maybe<owner::Transfer>,
}

struct Frame {
    slots: [Maybe<Lane>; SLOTS],
    width: u16,
    witness: Maybe<TypeId>,
}

impl Frame {
    fn new(f: &FunctionDescriptor) -> Maybe<Self> {
        Self::specialize(f, None)
    }

    fn specialize(f: &FunctionDescriptor, witness: Maybe<TypeId>) -> Maybe<Self> {
        let width = f.register_count;
        let scalar = |ty: &TypeRef| closed::scalar(ty, witness).is_some();
        if width as usize > SLOTS
            || f.arity() > width as usize
            || f.arity() > INPUTS
            || f.bytecode_length as usize > MAX_BYTES
            || f.closure_capture_count.is_some()
            || f.invocation_type_params != 0
            || !closed::signature(f,witness)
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
            slots[i] = Some(match closed::scalar(&param.type_ref, witness)? {
                TypeId::FLOAT => Lane::Float(i as u8),
                TypeId::U64 => Lane::Word(i as u8),
                _ => return None,
            });
        }
        Some(Self {
            slots,
            width,
            witness,
        })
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
    ) -> Maybe<Lowered> {
        let start = f.bytecode_offset as usize;
        let code = state
            .module
            .bytecode
            .get(start..start.checked_add(f.bytecode_length as usize)?)?;
        let mut pc = 0;
        let mut handler = None;
        let mut armed = false;
        while usize::from(self.steps) < STEPS {
            let origin = pc;
            let op = Opcode::from_byte(*code.get(pc)?)?;
            // No type trees, vector operands or open control-flow edges.
            let instruction = match op {
                Opcode::Mov | Opcode::Extended | Opcode::ArithExtended | Opcode::Ret => {
                    super::decode(code, &mut pc)?.1
                }
                Opcode::CallG if outer => {
                    closed::check_call(code, pc)?;
                    decode_instruction(code, &mut pc).ok()?
                }
                Opcode::MathExtended if code.get(pc + 2) == Some(&2) => {
                    decode_instruction(code, &mut pc).ok()?
                }
                Opcode::TryBegin | Opcode::TryEnd if !outer => super::decode(code, &mut pc)?.1,
                Opcode::LoadK
                | Opcode::LoadI
                | Opcode::AddF
                | Opcode::SubF
                | Opcode::MulF
                | Opcode::DivF
                | Opcode::NegF
                | Opcode::AbsF
                | Opcode::Band
                | Opcode::Bor
                | Opcode::Bxor
                | Opcode::Call => decode_instruction(code, &mut pc).ok()?,
                // A branch may follow any number of pure definitions.
                // Rebuild the whole body against a single set of CFG joins.
                _ if outer && self.calls.is_empty() && selection::control(op) => {
                    return Some(Lowered::Control);
                }
                _ => return None,
            };
            self.steps += 1;
            let (dst, lane) = match instruction {
                I::TryBegin { handler_offset } if origin == 0 && !outer => {
                    handler = Some(pc.checked_add_signed(handler_offset as isize)?);
                    armed = true;
                    continue;
                }
                I::TryEnd if armed => {
                    armed = false;
                    continue;
                }
                I::UnaryF { op, dst, src } => {
                    let arg = frame.get(src)?.float()?;
                    (dst, Lane::Float(self.emit(Op::Float(FloatOp::Unary(op, arg)))))
                }
                I::MathExtended { sub_op, operands } => {
                    let mut pos = 0;
                    let dst = encoding::decode_reg(&operands, &mut pos).ok()?;
                    let src = encoding::decode_reg(&operands, &mut pos).ok()?;
                    if pos != operands.len() {
                        return None;
                    }
                    let arg = frame.get(src)?.float()?;
                    let op = closed::unary(sub_op)?;
                    (dst, Lane::Float(self.emit(Op::Float(FloatOp::Unary(op, arg)))))
                }
                I::Mov { dst, src } => (dst, frame.get(src)?),
                I::LoadK { dst, const_id } => {
                    let id = ConstId(const_id);
                    let lane = match state.module.get_constant(id)? {
                        Constant::Int(_) => Lane::Word(self.emit(Op::Constant(id))),
                        Constant::Float(_) => Lane::Float(self.emit(Op::Float(FloatOp::Constant(id)))),
                        _ => return None,
                    };
                    (dst, lane)
                }
                I::LoadI { dst, value } => (dst, Lane::Word(self.emit(Op::Literal(value as u64)))),
                I::BinaryF { dst, a, b, .. } => {
                    let left = frame.get(a)?.float()?;
                    let right = frame.get(b)?.float()?;
                    (dst, Lane::Float(self.emit(Op::Float(FloatOp::Binary(op, left, right)))))
                }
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
                    let type_ref = TypeRef::Concrete(closed::scalar(&type_ref, frame.witness)?);
                    if frame.get(src)?.ty() != type_ref
                        || !crate::drop_plan::has_trivial_cleanup(&type_ref)
                    {
                        return None;
                    }
                    frame.set(src, None)?;
                    if outer {
                        self.drops.push(src);
                        self.increments[usize::from(src.0)] += 1;
                    } else {
                        self.increments[usize::from(self.width + src.0)] += 1;
                    }
                    continue;
                }
                I::Call { dst, func_id, args }
                | I::CallG {
                    dst, func_id, args, ..
                } if outer => {
                    let witness = match &instruction {
                        I::CallG { type_args, .. } => {
                            let [ty] = type_args.as_slice() else {
                                return None;
                            };
                            Some(closed::scalar(ty, None)?)
                        }
                        _ => None,
                    };
                    let target = FunctionId(func_id);
                    let operand = u16::try_from(origin + 1).ok()?;
                    let edge = closed::Edge {
                        pc: operand,
                        target,
                        witness,
                    };
                    let selected = edge.selected(state, f.id)?;
                    let child = state.module.get_function(target)?;
                    let mut next = Frame::specialize(child, witness)?;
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
                        if lane.ty() != TypeRef::Concrete(closed::scalar(&param.type_ref, witness)?)
                        {
                            return None;
                        }
                        next.slots[i] = Some(lane);
                    }
                    self.calls.push(edge);
                    let start = usize::from(self.width);
                    let end = start + usize::from(next.width);
                    if self.increments.len() < end {
                        self.increments.resize(end, 0);
                    }
                    for delta in &mut self.increments.as_mut_slice()[start..end] {
                        *delta += 2;
                    }
                    let Lowered::Linear(lane) = self.lower(state, child, next, false)? else {
                        return None;
                    };
                    (dst, lane)
                }
                I::Ret { value } => {
                    let lane = frame.get(value)?;
                    if let Some(pad) = handler {
                        if pc != pad || armed {
                            return None;
                        }
                        closed::cleanup(code, pad, frame.width, frame.witness)?;
                    } else if pc != code.len() {
                        return None;
                    }
                    if lane.ty()
                        != TypeRef::Concrete(closed::scalar(&f.return_type, frame.witness)?)
                    {
                        return None;
                    }
                    if outer {
                        self.return_pc = origin as u32;
                        self.end = pc as u32;
                    }
                    return Some(Lowered::Linear(lane));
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
            width: frame.width,
            increments: List::from_elem(2, usize::from(frame.width)),
            ..Self::default()
        };
        if !f
            .params
            .iter()
            .all(|p| p.type_ref == TypeRef::Concrete(TypeId::FLOAT))
        {
            return None;
        }
        match plan.lower(state, f, frame, true)? {
            Lowered::Linear(result) => {
                plan.output = result.float()?;
                (!plan.ops.is_empty()).then_some(plan)
            }
            Lowered::Control => {
                if f.return_type != TypeRef::Concrete(TypeId::FLOAT) {
                    return None;
                }
                // The prefix was never executed. A conditional plan accounts
                // for every operation, including drops before the first test.
                let start = f.bytecode_offset as usize;
                let code = state.module.bytecode.get(start..start.checked_add(f.bytecode_length as usize)?)?;
                plan.steps = 0;
                plan.ops.clear();
                plan.drops.clear();
                plan.increments.as_mut_slice().fill(2);
                let graph = selection::Graph::build(state, code, &mut plan)?;
                plan.selection = Some(verum_common::Heap::new(graph));
                Some(plan)
            }
        }
    }

    // Validate every conversion, even when a later Mov discards it.
    fn evaluate(&self, state: &InterpreterState, input: impl Fn(u16) -> Value) -> Maybe<Value> {
        let mut lanes = [0u64; LANES];
        for i in 0..self.inputs {
            lanes[usize::from(i)] = input(u16::from(i)).try_as_f64()?.to_bits();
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
                Op::Float(op) => op
                    .evaluate(state, |i| Value::try_from_f64_bits(lanes[usize::from(i)]))?
                    .try_as_f64()?
                    .to_bits(),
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
    let transfer = owner::candidate(f);
    if (!transfer && f.return_type != TypeRef::Concrete(TypeId::FLOAT))
        || f.id != id
        || key >= 65536
    {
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
            let plan = if transfer {
                owner::Transfer::build(state, f)?
            } else {
                Plan::build(state, f)?
            };
            let cache = &mut state.transient.leaves.terminal;
            let index = cache.plans.len();
            cache.plans.push(plan);
            cache.index[key] = (index + 1) as u16;
            Some(index)
        }
        ordinal => Some(usize::from(ordinal - 1)),
    }
}

#[inline]
fn eligible(state: &InterpreterState, id: FunctionId) -> bool {
    transient::verified_entry(state, id)
        && !state.config.count_instructions
        && !state.config.trace_enabled
        && !state.task_may_suspend
        && !state.turn_yielded
        && state.hessian_input.is_none()
        && state.config.typed_copy_limits.max_work != 0
        && !env_flags::is_set(Flag::TraceExceptions)
}

// A physical frame has already paid for its first instruction. A normal
// call handler has paid only for Call. A linked graph is still at Call.
#[derive(Clone, Copy)]
enum Entry {
    Frame,
    Handler,
    Graph,
    // Exclusive to PrivateCall::prepare. It cannot publish a partial
    // result, advance a physical PC or release any caller receipt.
    OwnerMethod(Reg),
}

// Reuse one caller-owned record across a whole owner loop. The empty
// variant covers all linear plans without copying any generation array
// through the return ABI. No plan pointer or receipt outlives a call.
#[derive(Default)]
pub(in crate::interpreter::dispatch_table::handlers) struct Retirement(Maybe<Dynamic>);

struct Dynamic {
    increments: [u16; SLOTS * 2],
    drops: u64,
    width: u8,
    depth: u8,
}

impl Retirement {
    #[inline]
    fn for_frame(&mut self, plan: &Plan) -> &mut Dynamic {
        self.0.get_or_insert_with(|| {
            let mut increments = [0; SLOTS * 2];
            increments[..usize::from(plan.width)].fill(2);
            Dynamic { increments, drops: 0, width: plan.width as u8, depth: 0 }
        })
    }

    fn delta<'a>(&'a self, plan: &'a Plan) -> &'a [u16] {
        match &self.0 {
            None => plan.increments.as_slice(),
            Some(path) => &path.increments[..usize::from(path.width)],
        }
    }
}

impl Dynamic {
    fn record(&mut self, outer: u16, child: &Plan) -> Maybe<()> {
        // Each child reuses the same window. Its increments already include
        // the closed direct children. The expanded path has <= STEPS ops.
        let start = usize::from(outer);
        let end = start + child.increments.len();
        let dst = self.increments.get_mut(start..end)?;
        for (total, amount) in dst.iter_mut().zip(&child.increments) {
            *total += *amount;
        }
        self.width = self.width.max(end as u8);
        self.depth = self.depth.max(1 + u8::from(!child.calls.is_empty()));
        Some(())
    }
}

impl Plan {
    #[inline]
    fn targets_match(&self, state: &InterpreterState, id: FunctionId) -> bool {
        self.calls.iter().all(|edge| {
            edge.selected(state, id).is_some_and(|body| body.target == edge.target)
        })
    }

    fn complete(
        &self,
        state: &InterpreterState,
        id: FunctionId,
        entry: Entry,
        retirement: &mut Retirement,
        input: impl Fn(u16) -> Value,
    ) -> Maybe<(Value, u64)> {
        retirement.0 = None;
        let count = state.global_instruction_count;
        let entered = matches!(entry, Entry::Frame);
        let selected = if let Some(graph) = &self.selection {
            let caller = state.call_stack.depth().checked_sub(usize::from(entered))?;
            if state.transient.observes_branch()
                || (caller != 0 && !state.transient.local_lists.permits_direct_return(caller, None))
                || state.pending_deref_receiver.is_some()
                || state.method_profile.is_some()
                || env_flags::dispatch_trace_mask() != 0
                || env_flags::is_set(Flag::TraceCalls)
                || env_flags::is_set(Flag::TraceCallmEq)
                || env_flags::is_set(Flag::TraceTcp)
                || env_flags::is_set(Flag::TrapSelfref)
            {
                return None;
            }
            Some(graph.select(state, id, self, retirement, &input)?)
        } else {
            None
        };
        let executed = selected.map_or(self.steps, |(_, steps)| steps);
        let extra_depth = retirement.0.as_ref().map_or(0, |path| path.depth);
        let steps =
            u64::from(executed) + u64::from(matches!(entry, Entry::Graph)) - u64::from(entered);
        let end = count.checked_add(steps)?;
        let depth = state.call_stack.depth();
        let outer = depth + usize::from(!entered);
        let nested = usize::from(!self.calls.is_empty()).max(usize::from(extra_depth));
        let locals = &state.transient.local_lists;
        if !state.call_stack.can_push_frames(usize::from(!entered) + nested)
            || (extra_depth > 0 && (state.transient.pending_projection()
                || locals.observing_buffer()
                || !locals.permits_direct_return(outer, None)))
            || (extra_depth > 1 && (locals.departing(outer + 2)
                || !locals.permits_direct_return(outer + 1, None)))
            || state.pending_call_witness.is_some()
            || state
                .exception_handlers
                .peek()
                .is_some_and(|h| h.stack_depth > depth)
            || state.transient.local_lists.departing(outer)
            || state.transient.local_lists.departing(outer + 1)
            || (state.config.max_instructions != 0 && end > state.config.max_instructions)
            || !self.targets_match(state, id)
        {
            return None;
        }
        let value = match (self.transfer, selected) {
            (Some(owner), _) => {
                let arg = input(0);
                owner.accepts(state, arg).then_some(arg)?
            }
            (_, Some((v, _))) => v,
            _ => self.evaluate(state, input)?,
        };
        // Never skip a mutable cancellation poll. An expired deadline
        // replays at its precise wire instruction.
        use crate::interpreter::dispatch_table::{PollHeap, poll_allows};
        let heap = if self.transfer.is_some() {
            PollHeap::MayGrow
        } else {
            PollHeap::NonGrowing(&state.heap)
        };
        if !poll_allows(
            &state.config,
            state.dispatch_deadline,
            state.safepoint_next_threshold,
            heap,
            count,
            end,
        ) {
            return None;
        }
        Some((value, end))
    }
}

/// The handler selected a body and consumed its operands. Read the actual
/// receiver and argument window before publishing anything, even when the
/// destination aliases an input. Only normally validated hot declarations
/// have plans. Cold, generic and observable calls still push a real frame.
#[inline]
pub(in crate::interpreter::dispatch_table::handlers) fn selected_call(
    state: &mut InterpreterState,
    id: FunctionId,
    receiver: Maybe<Value>,
    args: RegRange,
    dst: Reg,
) -> bool {
    call(state, id, receiver, args, dst, Entry::Handler)
}

/// A graph may only select a complete direct call with no implicit inputs.
/// The first observable effect charges Call together with the whole body.
#[inline]
pub(in crate::interpreter::dispatch_table::handlers) fn linked_call(
    state: &mut InterpreterState,
    id: FunctionId,
    args: RegRange,
    dst: Reg,
) -> bool {
    call(state, id, None, args, dst, Entry::Graph)
}

/// The graph has authenticated this by-value receiver and its selected
/// declaration. Use the same transactional return as a linked direct call.
#[inline]
pub(in crate::interpreter::dispatch_table::handlers) fn linked_method(
    state: &mut InterpreterState,
    id: FunctionId,
    receiver: Value,
    dst: Reg,
) -> bool {
    call(
        state,
        id,
        Some(receiver),
        RegRange::default(),
        dst,
        Entry::Graph,
    )
}

/// Both publication modes must prove the same calling convention, frame
/// layout and exclusion of any outstanding owner protocol.
#[inline]
fn admitted(
    state: &InterpreterState,
    plan: &Plan,
    id: FunctionId,
    has_receiver: bool,
    args: RegRange,
    dst: Reg,
    entry: Entry,
) -> Maybe<u32> {
    let caller = state.call_stack.current()?;
    let transfer = plan.transfer;
    let direct = !has_receiver && matches!(entry, Entry::Handler);
    if transfer.is_some()
        && (!direct
            || state.transient.observes_branch()
            || state.intercept_verdicts.get(id.0 as usize) != Some(&super::super::calls::IV_NONE))
    {
        return None;
    }
    // The direct handler confirms an observed entry against an actual
    // child frame. A fused return cannot satisfy that confirmation.
    if direct
        && !state
            .transient
            .local_lists
            .permits_direct_return(state.call_stack.depth(), transfer.map(|_| (args, dst)))
    {
        return None;
    }
    let base = caller.reg_base.checked_add(u32::from(caller.reg_count))?;
    if !eligible(state, id)
        || !transient::verified_entry(state, caller.function)
        || !caller.parameter_convention_checked
        || caller.operand_end != u32::MAX
        || base as usize != state.registers.top()
        || dst.0 >= caller.reg_count
        || u16::from(args.count) + u16::from(has_receiver) != u16::from(plan.inputs)
        || (args.count != 0
            && u32::from(args.start.0) + u32::from(args.count) > u32::from(caller.reg_count))
        || state.pending_deref_receiver.is_some()
        || state.method_profile.is_some()
        || env_flags::dispatch_trace_mask() != 0
        || env_flags::is_set(Flag::TrapSelfref)
        || env_flags::is_set(Flag::TraceCalls)
        || !state
            .conventions
            .checked_value_edge(&state.module, caller.function, id)
        || matches!(entry, Entry::OwnerMethod(receiver)
            if !has_receiver || !state.transient.local_lists.permits_owner_method_preview(state, receiver, dst))
        || (matches!(entry, Entry::Graph)
            && if has_receiver {
                !state
                    .transient
                    .local_lists
                    .permits_numeric_graph(state, Some(dst))
            } else {
                !state.transient.local_lists.permits_graph_call(
                    state,
                    args,
                    dst,
                    plan.calls.is_empty() && plan.selection.as_ref().is_none_or(|g| g.is_leaf()),
                )
            })
    {
        return None;
    }
    Some(base)
}

#[derive(Clone, Copy)]
enum PrivateInputs {
    Direct(RegRange),
    Float(Reg),
}

/// An observed scalar call valid only while the entire VM is immutably
/// borrowed. Never retain it in the executable image or across a commit.
pub(in crate::interpreter::dispatch_table::handlers) struct PrivateCall<'a> {
    state: &'a InterpreterState,
    plan: &'a Plan,
    target: FunctionId,
    inputs: PrivateInputs,
    dst: Reg,
}

impl<'a> PrivateCall<'a> {
    #[cfg(feature = "heap_census")]
    pub(in crate::interpreter::dispatch_table::handlers) fn target(&self) -> FunctionId {
        self.target
    }

    pub(in crate::interpreter::dispatch_table::handlers) fn bind(
        state: &'a InterpreterState,
        target: FunctionId,
        args: RegRange,
        dst: Reg,
    ) -> Maybe<Self> {
        Self::prepare(state, target, PrivateInputs::Direct(args), dst)
    }

    pub(in crate::interpreter::dispatch_table::handlers) fn bind_method(
        state: &'a InterpreterState,
        target: FunctionId,
        receiver: Reg,
        dst: Reg,
    ) -> Maybe<Self> {
        Self::prepare(state, target, PrivateInputs::Float(receiver), dst)
    }

    fn prepare(
        state: &'a InterpreterState,
        target: FunctionId,
        inputs: PrivateInputs,
        dst: Reg,
    ) -> Maybe<Self> {
        let cache = &state.transient.leaves.terminal;
        let index = cache.index.get(target.0 as usize)?.checked_sub(1)?;
        let plan = cache.plans.get(usize::from(index))?;
        if state.transient.observes_branch() {
            return None;
        }
        let (has_receiver, args, entry) = match inputs {
            PrivateInputs::Direct(args) => (false, args, Entry::Graph),
            PrivateInputs::Float(reg) => {
                if reg.0 >= state.call_stack.current()?.reg_count
                    || plan.transfer.is_some()
                    || plan.selection.is_some()
                    || plan.width != state.module.get_function(target)?.register_count
                {
                    return None;
                }
                (true, RegRange::default(), Entry::OwnerMethod(reg))
            }
        };
        admitted(state, plan, target, has_receiver, args, dst, entry)?;
        Some(Self { state, plan, target, inputs, dst })
    }

    pub(in crate::interpreter::dispatch_table::handlers) fn evaluate<'s>(
        &'s self,
        retirement: &'s mut Retirement,
        read: impl Fn(Reg) -> Value,
    ) -> Maybe<(Reg, Value, u64, &'s [u16])> {
        // Only the selected edge is stable across iterations. The shadow
        // register can change its carrier, even on a receiver/dst alias.
        let (start, receiver) = match self.inputs {
            PrivateInputs::Direct(args) => (args.start, None),
            PrivateInputs::Float(reg) => {
                let value = read(reg);
                if !value.is_float() {
                    return None;
                }
                (reg, Some(value))
            }
        };
        let input = |i| receiver.unwrap_or_else(|| read(Reg(start.0 + i)));
        let (value, end) = self.plan.complete(self.state, self.target, Entry::Graph, retirement, input)?;
        // The loop path already includes the Call or CallM instruction.
        let extra = end.checked_sub(self.state.global_instruction_count)?.checked_sub(1)?;
        Some((self.dst, value, extra, retirement.delta(self.plan)))
    }
}

#[inline]
fn call(
    state: &mut InterpreterState,
    id: FunctionId,
    receiver: Maybe<Value>,
    args: RegRange,
    dst: Reg,
    entry: Entry,
) -> bool {
    let cache = &state.transient.leaves.terminal;
    let Some(&slot) = cache.index.get(id.0 as usize) else {
        return false;
    };
    let Some(plan) = cache.plans.get(usize::from(slot.wrapping_sub(1))) else {
        return false;
    };
    let Some(base) = admitted(state, plan, id, receiver.is_some(), args, dst, entry) else {
        return false;
    };
    let transfer = plan.transfer;
    let has_receiver = u16::from(receiver.is_some());
    let read = |i: u16| {
        if i == 0
            && let Some(value) = receiver
        {
            return value;
        }
        state.get_reg(Reg(args.start.0 + (i - has_receiver)))
    };
    let mut retirement = Retirement::default();
    let Some((value, end)) = plan.complete(state, id, entry, &mut retirement, read) else {
        return false;
    };
    if !state.registers.try_retire_scalar_frames(base, retirement.delta(plan)) {
        return false;
    }
    if let Some(owner) = transfer {
        let width = plan.width;
        owner.retired(state, base, width, value);
        #[cfg(feature = "heap_census")]
        if let Some(frame) = state.call_stack.current() {
            state
                .heap
                .census_iteration_probe(frame.function, frame.pc, id, "owned_transfer");
        }
    }
    state.context_stack.end_scope(state.call_stack.depth() + 1);
    state.global_instruction_count = end;
    state.set_reg(dst, value);
    // Linked graph sites and owner transfers already have committed probes.
    #[cfg(feature = "heap_census")]
    if matches!(entry, Entry::Handler)
        && transfer.is_none()
        && let Some(caller) = state.call_stack.current()
    {
        let reason = if has_receiver == 0 {
            "terminal_handler_call_resume"
        } else {
            "terminal_handler_method_resume"
        };
        state.heap.census_iteration_probe(caller.function, caller.pc, id, reason);
    }
    true
}

pub(in crate::interpreter::dispatch_table) fn terminal_return(
    state: &mut InterpreterState,
    id: FunctionId,
) -> Maybe<(usize, InterpreterResult<DispatchResult>)> {
    if !eligible(state, id) {
        return None;
    }
    let key = lookup(state, id)?;
    let plan = &state.transient.leaves.terminal.plans[key];
    // The initial calls execute the original frame, including its
    // exception scopes. Only later selected calls consume the transfer.
    if plan.transfer.is_some() {
        return None;
    }
    let frame = state.call_stack.current()?;
    let base = frame.reg_base;
    let child = base.checked_add(u32::from(frame.reg_count))?;
    let depth = state.call_stack.depth();
    if !frame.parameter_convention_checked
        || frame.pc != 0
        || frame.function != id
        || frame.reg_count != plan.width
        || frame.operand_end != u32::MAX
        || child as usize != state.registers.top()
        || state.call_stack.parent().is_some_and(|caller| {
            caller.reg_base.checked_add(u32::from(caller.reg_count)) != Some(base)
                || caller.reg_base != frame.caller_base
                || frame.return_reg.0 >= caller.reg_count
        })
        || state.call_stack.current_generic_witnesses().is_some()
    {
        return None;
    }
    let mut retirement = Retirement::default();
    let (value, end) = plan.complete(state, id, Entry::Frame, &mut retirement, |i| state.get_reg(Reg(i)))?;
    let delta = &retirement.delta(plan)[usize::from(plan.width)..];
    if !state.registers.try_retire_scalar_frames(child, delta) {
        return None;
    }
    // Both frames are private until retirement. No register address can
    // have escaped and no poll, callback or recoverable exit remains.
    // Preserve all generations; only the scalar result crosses the return.
    state.context_stack.end_scope(depth + 1);
    let drops = retirement.0.as_ref().map_or(0, |path| path.drops);
    for (i, &reg) in plan.drops.iter().enumerate() {
        if plan.selection.is_none() || drops & (1u64 << i) != 0 {
            cbgr::retire_register(&mut state.registers, base, reg);
        }
    }
    let site = plan.return_pc as usize;
    state.global_instruction_count = end;
    state.set_pc(plan.end);
    let returned = do_return(state, value);
    #[cfg(feature = "heap_census")]
    match &returned {
        Ok(DispatchResult::Continue) => {
            if let Some(caller) = state.call_stack.current() {
                state.heap.census_iteration_probe(
                    caller.function, caller.pc, id, "terminal_frame_resume",
                );
            }
        }
        Ok(DispatchResult::FinalReturn(_)) => {
            state.heap.census_iteration_probe(id, 0, id, "terminal_frame_root");
        }
        _ => {}
    }
    Some((site, returned))
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/scalar_terminal.rs"]
mod tests;

// Both a suspended parent and a private caller must consume the same
// verified, by-value unary plan. A child cannot start another selection.
fn method_plan(
    state: &InterpreterState,
    caller: FunctionId,
    id: FunctionId,
) -> Maybe<&Plan> {
    let cache = &state.transient.leaves.terminal;
    let index = cache.index.get(id.0 as usize)?.checked_sub(1)?;
    let plan = cache.plans.get(usize::from(index))?;
    if plan.inputs != 1
        || plan.transfer.is_some()
        || plan.selection.is_some()
        || plan.width != state.module.get_function(id)?.register_count
        || !eligible(state, id)
        || !transient::verified_entry(state, caller)
        || !state.conventions.checked_value_edge(&state.module, caller, id)
        || env_flags::is_set(Flag::TraceCalls)
    {
        return None;
    }
    Some(plan)
}

/// The producer is still live. Conservatively reserve one extra frame when
/// checking the stack limit. No method dispatch, register mutation, owner
/// handoff or retirement can occur before the final commit.
pub(in crate::interpreter::dispatch_table::handlers) fn preview_method(
    state: &InterpreterState,
    id: FunctionId,
    receiver: Value,
) -> Maybe<(Value, u64, &[u16])> {
    let caller = state.call_stack.parent()?;
    let plan = method_plan(state, caller.function, id)?;
    if state.transient.local_lists.departing(state.call_stack.depth()) {
        return None;
    }
    let (value, end) = plan.complete(state, id, Entry::Graph, &mut Retirement::default(), |_| receiver)?;
    Some((
        value,
        end.checked_sub(state.global_instruction_count)?,
        &plan.increments,
    ))
}

pub(in crate::interpreter::dispatch_table::handlers) use owner::execute_owner;
