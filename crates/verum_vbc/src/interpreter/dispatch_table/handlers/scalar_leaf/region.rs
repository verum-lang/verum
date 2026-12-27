//! Bounded, single-entry integer regions. An instruction is lowered once,
//! with one extra level for checked direct callees. Arithmetic uses immutable
//! versions. Moves just rename a value. The two arms of each diamond define
//! one result lane, with parallel edge selections for other surviving slots.
//!
//! Evaluation touches neither the VM nor the wide integer table. All slow
//! edges (including faults and interruption) therefore recover at entry.
//! The only committed exit is the caller's original Ret, still uncharged.
use super::super::{arith_helpers::inline_int_i64, direct_calls::Sites, scalar_run};
use super::{
    FunctionId, I, InterpreterState, List, Maybe, Opcode, POLL_MASK, Reg, TypeId, TypeRef, Value,
};
use crate::{
    bytecode::decode_instruction,
    instruction::{ExtendedSubOpcode, RegRange},
    interpreter::transient,
    module::FunctionDescriptor,
    parameter_convention::ParameterConvention,
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};

const MAX_SLOTS: usize = 96;
const MAX_INPUTS: usize = 8;
const MAX_CALLS: usize = 32;
const MAX_VERSIONS: usize = 96;
const MAX_MERGES: usize = 512;
const MAX_INSTRUCTIONS: usize = 768;
const MAX_BODY: usize = 2048;
const MAX_PLANS: usize = 512;
const MAX_STORAGE: usize = 4 * 1024 * 1024;
const SEEN: u16 = u16::MAX - 1;
const REJECTED: u16 = u16::MAX;
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

#[derive(Default)]
pub(super) struct Cache {
    index: List<u16>,
    plans: List<Plan>,
    bytes: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Input {
    Lane(u8),
    Constant(i32),
}

impl Input {
    #[inline(always)]
    fn read(self, lanes: &[i64; MAX_VERSIONS]) -> i64 {
        match self {
            Self::Lane(i) => lanes[i as usize],
            Self::Constant(n) => i64::from(n),
        }
    }
}

#[derive(Clone, Copy)]
struct Binary {
    op: Opcode,
    a: Input,
    b: Input,
}

impl Binary {
    #[inline]
    fn evaluate(self, lanes: &[i64; MAX_VERSIONS]) -> Maybe<i64> {
        let a = self.a.read(lanes);
        let b = self.b.read(lanes);
        let v = if self.op == Opcode::ModI && b != 0 {
            a.wrapping_rem(b)
        } else {
            scalar_run::arithmetic(self.op, a, b)?
        };
        // Even an overwritten intermediate may allocate a box. Never
        // execute that allocation speculatively, or silently omit it.
        (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&v).then_some(v)
    }
}

enum Node {
    Compute(Binary),
    Branch {
        compare: Binary,
        arms: [Binary; 2],
        costs: [u16; 2],
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Unwritten,
    Unit,
    Integer(Input),
    Predicate(u8),
    Merge(u16),
}

impl Slot {
    fn integer(self) -> Maybe<Input> {
        match self {
            Self::Integer(input) => Some(input),
            _ => None,
        }
    }
}

struct Merge {
    predicate: u8,
    values: [Slot; 2],
}

#[derive(Default)]
struct Plan {
    inputs: u8,
    nodes: List<Node>,
    merges: List<Merge>,
    // Common count, excluding the two mutually exclusive arms of each
    // branch. Includes every inlined Call, callee Ret and typed retirement.
    fixed: u16,
    resume: u32,
    output: List<Slot>,
    drops: List<Reg>,
    // Consecutive children share physical scratch slots. Keep the final
    // contents even above top and account for *all* lifetime changes.
    scratch: List<Slot>,
    increments: List<u16>,
    calls: List<(u16, FunctionId)>,
}

impl Plan {
    fn bytes(&self) -> usize {
        fn allocation<T>(items: &List<T>) -> usize {
            items.capacity() * size_of::<T>()
        }
        allocation(&self.nodes)
            + allocation(&self.merges)
            + allocation(&self.output)
            + allocation(&self.drops)
            + allocation(&self.scratch)
            + allocation(&self.increments)
            + allocation(&self.calls)
    }

    fn next_version(&self) -> Maybe<u8> {
        let next = self.inputs as usize + self.nodes.len();
        (next < MAX_VERSIONS).then_some(next as u8)
    }
}

#[derive(Clone)]
struct Frame {
    slots: List<Slot>,
    drops: List<Reg>,
}

impl Frame {
    fn read(&self, reg: Reg) -> Maybe<Slot> {
        let value = *self.slots.get(reg.0 as usize)?;
        (value != Slot::Unwritten).then_some(value)
    }

    fn write(&mut self, reg: Reg, value: Slot) -> Maybe<()> {
        *self.slots.get_mut(reg.0 as usize)? = value;
        Some(())
    }

    fn binary(&self, op: Opcode, a: Reg, b: Reg) -> Maybe<Binary> {
        Some(Binary {
            op,
            a: self.read(a)?.integer()?,
            b: self.read(b)?.integer()?,
        })
    }

    fn transfer(&mut self, i: &I) -> Maybe<()> {
        match *i {
            I::LoadI { dst, value } => {
                self.write(dst, Slot::Integer(Input::Constant(value.try_into().ok()?)))
            }
            I::Mov { dst, src } => {
                let source = self.read(src)?;
                // A residual merge can include Unwritten, which means
                // leave *that slot* intact. It is not a movable value.
                if matches!(source, Slot::Merge(_)) {
                    return None;
                }
                self.write(dst, source)
            }
            I::DropTyped {
                src,
                type_ref: TypeRef::Concrete(TypeId::INT),
            } => {
                self.read(src)?.integer()?;
                self.drops.push(src);
                self.write(src, Slot::Unit)
            }
            _ => None,
        }
    }
}

struct Builder<'a> {
    state: &'a InterpreterState,
    caller: FunctionId,
    convention: ParameterConvention,
    plan: Plan,
    remaining: usize,
}

// Decode only the closed, flat fragment. Type trees, exception scopes,
// callbacks, other branches and operations with storage authority are cuts.
fn decode(code: &[u8], pc: &mut usize) -> Maybe<(Opcode, I)> {
    let op = Opcode::from_byte(*code.get(*pc)?)?;
    match op {
        Opcode::Extended => {
            if *code.get(*pc + 1)? != ExtendedSubOpcode::DropTyped as u8 {
                return None;
            }
            let mut at = *pc + 2;
            crate::encoding::decode_reg(code, &mut at).ok()?;
            if *code.get(at)? != crate::bytecode::CONCRETE_TYPE_TAG {
                return None;
            }
        }
        Opcode::LoadI
        | Opcode::Mov
        | Opcode::Ret
        | Opcode::Call
        | Opcode::Jmp
        | Opcode::JmpIf
        | Opcode::JmpNot
        | Opcode::LtI
        | Opcode::LeI
        | Opcode::GtI
        | Opcode::GeI
        | Opcode::AddI
        | Opcode::SubI
        | Opcode::MulI
        | Opcode::ModI => {}
        _ => return None,
    }
    Some((op, decode_instruction(code, pc).ok()?))
}

fn destination(after: usize, offset: i32, len: usize) -> Maybe<usize> {
    let target = after.checked_add(usize::try_from(offset).ok()?)?;
    (target < len).then_some(target)
}

fn scalar_signature(f: &FunctionDescriptor) -> bool {
    f.register_count as usize <= MAX_SLOTS
        && f.arity() <= MAX_INPUTS
        && f.arity() <= f.register_count as usize
        && f.closure_capture_count.is_none()
        && f.type_params.is_empty()
        && f.invocation_type_params == 0
        && f.return_type == INT
        && f.semantic_return.as_ref().is_none_or(|t| *t == INT)
        && f.params.iter().all(|p| p.type_ref == INT)
        && f.semantic_params.as_ref().is_none_or(|params| {
            params.len() == f.params.len() && params.iter().flatten().all(|t| *t == INT)
        })
}

impl Builder<'_> {
    fn next(&mut self, code: &[u8], pc: &mut usize) -> Maybe<(Opcode, I)> {
        self.remaining = self.remaining.checked_sub(1)?;
        decode(code, pc)
    }

    // The two outgoing edges are a bounded worklist. Each must end at
    // exactly the next checked boundary; no jumping over undecoded bytes.
    fn diamond(
        &mut self,
        code: &[u8],
        pc: &mut usize,
        frame: &mut Frame,
        compare: Binary,
        dst: Reg,
    ) -> Maybe<()> {
        let version = self.plan.next_version()?;
        frame.write(dst, Slot::Predicate(version))?;
        let (jump_if, second) = loop {
            self.plan.fixed += 1;
            let (_, i) = self.next(code, pc)?;
            match i {
                I::JmpIf { cond, offset } | I::JmpNot { cond, offset }
                    if frame.read(cond)? == Slot::Predicate(version) =>
                {
                    break (
                        matches!(i, I::JmpIf { .. }),
                        destination(*pc, offset, code.len())?,
                    );
                }
                _ => frame.transfer(&i)?,
            }
        };
        let mut join = second;
        let mut costs = [0u16; 2];
        let mut arms = [None; 2];
        let mut other = frame.clone();
        for (index, edge) in [(&mut *frame), &mut other].into_iter().enumerate() {
            let end = join;
            let branch = index ^ usize::from(!jump_if);
            while *pc < end {
                let (op, instr) = self.next(code, pc)?;
                costs[branch] += 1;
                match instr {
                    I::Jmp { offset } if index == 0 && *pc == second => {
                        join = destination(*pc, offset, code.len())?;
                    }
                    I::BinaryI { dst, a, b, .. } if arms[branch].is_none() => {
                        arms[branch] = Some(edge.binary(op, a, b)?);
                        edge.write(dst, Slot::Integer(Input::Lane(version)))?;
                    }
                    _ => edge.transfer(&instr)?,
                }
            }
            if *pc != end {
                return None;
            }
        }
        if frame.drops != other.drops {
            return None;
        }
        self.plan.nodes.push(Node::Branch {
            compare,
            arms: [arms[0]?, arms[1]?],
            costs,
        });
        for (a, b) in frame.slots.iter_mut().zip(other.slots) {
            if *a != b {
                if self.plan.merges.len() >= MAX_MERGES {
                    return None;
                }
                let values = if jump_if { [*a, b] } else { [b, *a] };
                *a = Slot::Merge(self.plan.merges.len() as u16);
                self.plan.merges.push(Merge {
                    predicate: version,
                    values,
                });
            }
        }
        Some(())
    }

    fn call(
        &mut self,
        frame: &mut Frame,
        operand: u16,
        after: usize,
        dst: Reg,
        target: FunctionId,
        args: RegRange,
    ) -> Maybe<()> {
        if self.plan.calls.len() >= MAX_CALLS
            || target == self.caller
            || !transient::verified_entry(self.state, target)
        {
            return None;
        }
        let selected = Sites::plain_body(self.state, self.caller, operand)?;
        let f = self.state.module.get_function(target)?;
        if selected.target != target
            || selected.dst != dst
            || selected.resume as usize != after
            || selected.args.start != args.start
            || selected.args.count != args.count
            || selected.registers != f.register_count
            || args.count as usize != f.arity()
            || !scalar_signature(f)
            || !ParameterConvention::checked(f)
                .ok()?
                .accepts(self.convention)
        {
            return None;
        }
        let width = f.register_count as usize;
        let mut child = Frame {
            slots: List::from_elem(Slot::Unit, width),
            drops: List::new(),
        };
        for i in 0..args.count {
            let argument = frame
                .read(Reg(args.start.0.checked_add(i.into())?))?
                .integer()?;
            child.slots[usize::from(i)] = Slot::Integer(argument);
        }
        let (_, value) = self.lower(target, &mut child, false)?;
        self.plan.calls.push((operand, target));
        self.plan.fixed += 1; // the inlined Ret
        if self.plan.scratch.len() < width {
            self.plan.scratch.resize(width, Slot::Unit);
            self.plan.increments.resize(width, 0);
        }
        self.plan.scratch.as_mut_slice()[..width].copy_from_slice(&child.slots);
        for delta in &mut self.plan.increments.as_mut_slice()[..width] {
            *delta += 2; // ordinary push and pop
        }
        for reg in child.drops {
            self.plan.increments[reg.0 as usize] += 1;
        }
        frame.write(dst, Slot::Integer(value))
    }

    fn lower(
        &mut self,
        id: FunctionId,
        frame: &mut Frame,
        allow_calls: bool,
    ) -> Maybe<(u32, Input)> {
        let state = self.state;
        let f = state.module.get_function(id)?;
        if f.id != id || f.bytecode_length as usize > MAX_BODY {
            return None;
        }
        let start = f.bytecode_offset as usize;
        let code = state
            .module
            .bytecode
            .get(start..start.checked_add(f.bytecode_length as usize)?)?;
        let mut pc = 0;
        loop {
            let origin = pc;
            let (op, instr) = self.next(code, &mut pc)?;
            if let I::Ret { value } = instr {
                return (pc == code.len())
                    .then_some((origin as u32, frame.read(value)?.integer()?));
            }
            self.plan.fixed += 1;
            match instr {
                I::Call { dst, func_id, args } if allow_calls => {
                    self.call(
                        frame,
                        (origin + 1) as u16,
                        pc,
                        dst,
                        FunctionId(func_id),
                        args,
                    )?;
                }
                I::BinaryI { dst, a, b, .. } => {
                    let version = self.plan.next_version()?;
                    self.plan.nodes.push(Node::Compute(frame.binary(op, a, b)?));
                    frame.write(dst, Slot::Integer(Input::Lane(version)))?;
                }
                I::CmpI { dst, a, b, .. } => {
                    let compare = frame.binary(op, a, b)?;
                    self.diamond(code, &mut pc, frame, compare, dst)?;
                }
                _ => frame.transfer(&instr)?,
            }
        }
    }
}

#[cold]
fn build(state: &InterpreterState, id: FunctionId) -> Maybe<Plan> {
    let f = state.module.get_function(id)?;
    if !scalar_signature(f) || !crate::drop_plan::has_trivial_cleanup(&INT) {
        return None;
    }
    let mut builder = Builder {
        state,
        caller: id,
        convention: ParameterConvention::checked(f).ok()?,
        plan: Plan {
            inputs: f.arity() as u8,
            ..Plan::default()
        },
        remaining: MAX_INSTRUCTIONS,
    };
    let mut frame = Frame {
        slots: List::from_elem(Slot::Unwritten, f.register_count as usize),
        drops: List::new(),
    };
    for i in 0..builder.plan.inputs {
        frame.slots[i as usize] = Slot::Integer(Input::Lane(i));
    }
    let (resume, _) = builder.lower(id, &mut frame, true)?;
    let mut plan = builder.plan;
    if plan.nodes.is_empty() {
        return None;
    }
    plan.resume = resume;
    plan.output = frame.slots;
    plan.drops = frame.drops;
    Some(plan)
}

// First entry warms the actual Call decisions. Never guess the disposition
// of a cold intercept, even when the instruction names a local descriptor.
fn lookup(state: &mut InterpreterState, id: FunctionId) -> Maybe<usize> {
    let key = usize::try_from(id.0).ok()?;
    if key >= 65536 {
        return None;
    }
    let cache = &mut state.transient.leaves.regions;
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
            if cache.plans.len() >= MAX_PLANS || cache.bytes >= MAX_STORAGE {
                return None;
            }
            let plan = build(state, id)?;
            let cache = &mut state.transient.leaves.regions;
            let bytes = cache.bytes + plan.bytes();
            if bytes > MAX_STORAGE {
                return None;
            }
            cache.bytes = bytes;
            let index = cache.plans.len();
            cache.plans.push(plan);
            cache.index[key] = (index + 1) as u16;
            Some(index)
        }
        ordinal => Some(usize::from(ordinal - 1)),
    }
}

struct Values {
    integers: [i64; MAX_VERSIONS],
    predicates: [bool; MAX_VERSIONS],
}

impl Values {
    fn evaluate(&mut self, plan: &Plan) -> Maybe<u64> {
        let mut cost = u64::from(plan.fixed);
        for (offset, node) in plan.nodes.iter().enumerate() {
            let index = usize::from(plan.inputs) + offset;
            let expr = match node {
                Node::Compute(expr) => expr,
                Node::Branch {
                    compare,
                    arms,
                    costs,
                } => {
                    let a = compare.a.read(&self.integers);
                    let b = compare.b.read(&self.integers);
                    let test = match compare.op {
                        Opcode::LtI => a < b,
                        Opcode::GtI => a > b,
                        Opcode::LeI => a <= b,
                        Opcode::GeI => a >= b,
                        _ => return None,
                    };
                    self.predicates[index] = test;
                    let edge = usize::from(test);
                    cost += u64::from(costs[edge]);
                    &arms[edge]
                }
            };
            self.integers[index] = expr.evaluate(&self.integers)?;
        }
        Some(cost)
    }

    fn materialize(&self, mut slot: Slot, merges: &[Merge]) -> Maybe<Value> {
        // Both inputs of a merge were defined strictly earlier.
        loop {
            match slot {
                Slot::Unwritten => return None,
                Slot::Unit => return Some(Value::unit()),
                Slot::Integer(input) => return Some(Value::from_i64(input.read(&self.integers))),
                Slot::Predicate(i) => return Some(Value::from_bool(self.predicates[i as usize])),
                Slot::Merge(i) => {
                    let merge = &merges[i as usize];
                    slot = merge.values[usize::from(self.predicates[merge.predicate as usize])];
                }
            }
        }
    }
}

pub(super) fn run(state: &mut InterpreterState, id: FunctionId) -> bool {
    let Some(key) = lookup(state, id) else {
        return false;
    };
    let plan = &state.transient.leaves.regions.plans[key];
    let Some(frame) = state.call_stack.current() else {
        return false;
    };
    if frame.reg_count as usize != plan.output.len()
        || state.call_stack.current_generic_witnesses().is_some()
        || (!plan.calls.is_empty()
            && (!state.call_stack.can_push()
                || state.pending_call_witness.is_some()
                || state
                    .exception_handlers
                    .peek()
                    .is_some_and(|h| h.stack_depth > state.call_stack.depth())
                || plan.calls.iter().any(|&(pc, target)| {
                    Sites::plain_body(state, id, pc).is_none_or(|body| body.target != target)
                })))
    {
        return false;
    }
    let base = frame.reg_base;
    let Some(child_base) = base.checked_add(u32::from(frame.reg_count)) else {
        return false;
    };
    if child_base as usize != state.registers.top() {
        return false;
    }
    let mut values = Values {
        integers: [0; MAX_VERSIONS],
        predicates: [false; MAX_VERSIONS],
    };
    for i in 0..plan.inputs {
        let value = state.registers.get(base, Reg(u16::from(i)));
        if !value.is_inline_int() {
            return false;
        }
        values.integers[usize::from(i)] = inline_int_i64(value);
    }
    let Some(steps) = values.evaluate(plan) else {
        return false;
    };
    let count = state.global_instruction_count;
    let Some(end) = count.checked_add(steps - 1) else {
        return false;
    };
    if state.config.max_instructions != 0 && end > state.config.max_instructions {
        return false;
    }
    if count & !POLL_MASK != end & !POLL_MASK {
        // An asynchronous flag can be cleared. Always take its original
        // polls. A monotone deadline still in the future after all pure
        // evaluation was also in the future at every intermediate poll.
        // Otherwise replay from entry, exposing the precise poll and PC.
        if state.config.cancel_flag.is_some()
            || state
                .dispatch_deadline
                .is_some_and(|limit| std::time::Instant::now() >= limit)
        {
            return false;
        }
    }
    // First mutation. All checks, including physical capacity and generation
    // rollover, finish before any lifetime changes. Never replay past here.
    if !plan.calls.is_empty() {
        if !state
            .registers
            .try_retire_scalar_frames(child_base, &plan.increments)
        {
            return false;
        }
        // The children all depart at this depth and cannot inspect or
        // introduce contexts. The idempotent lexical cut still applies to
        // bindings installed by a host at that depth.
        state.context_stack.end_scope(state.call_stack.depth() + 1);
    }
    for &reg in &plan.drops {
        super::cbgr::retire_register(&mut state.registers, base, reg);
    }
    for (start, slots) in [(base, &plan.output), (child_base, &plan.scratch)] {
        for (i, &slot) in slots.iter().enumerate() {
            if let Some(value) = values.materialize(slot, &plan.merges) {
                state.registers.set(start, Reg(i as u16), value);
            }
        }
    }
    state.global_instruction_count = end;
    state.call_stack.set_pc(plan.resume);
    true
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/scalar_regions.rs"]
mod tests;
