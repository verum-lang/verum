//! Compile a single-entry numeric cycle when its backward branch is taken.
//! The wire PC remains at the header. Only complete rounds count, including
//! the closing jump. On exit the table executes the first unfinished round
//! from its original PC, with exactly the previous round's register file.
//! Indexed headers instead link a guarded read to a bounded fallthrough
//! graph. Each committed side exit resumes at its own original wire PC.
pub(super) mod indexed;
mod storage;
mod words;
use super::{
    InterpreterState, Opcode, POLL_MASK, Reg, TypeId, TypeRef, Value, cbgr, encoding, float_arith,
    inline_int_i64,
};
use crate::{
    copy_plan::{self, CopyNode},
    instruction::ExtendedSubOpcode,
    interpreter::transient,
    module::{ConstId, Constant, FunctionId, VbcModule},
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};
use storage::Storage;
use verum_common::{Heap, List, Maybe};

const LIMIT: usize = 32;
const LANES: usize = LIMIT * 3;
const EMPTY: u8 = u8::MAX;
const SITES: usize = 64;
const _: () = assert!(LANES < EMPTY as usize && LIMIT <= POLL_MASK as usize);

struct Step {
    op: Opcode,
    lhs: u8,
    rhs: u8,
    out: u8,
}

#[derive(Default)]
struct Plan {
    // Each operand names an immutable version. Moves are aliases. Constants
    // and loop invariants are seeded once in each of two alternating banks.
    inputs: List<(Reg, u8)>,
    literals: List<(u8, Value)>,
    constants: List<usize>,
    steps: List<Step>,
    carried: List<(u8, u8)>,
    outputs: List<(Reg, u8)>,
    drops: List<Reg>,
    // One non-growing store may be deferred to the round's commit point.
    // Capture the source version at the push, before any later overwrite.
    append: Maybe<(Reg, u8)>,
    // Invariant roots only. A plan owns register numbers, never addresses.
    reads: List<Reg>,
    typed_copy: bool,
    #[cfg(feature = "portable_loops")]
    skips_arm: bool,
    count: u8,
    // Solved once for the whole cyclic dataflow, never for a sampled input.
    words: Maybe<words::Layout>,
}

#[inline]
fn small(n: i64) -> Maybe<Value> {
    (MIN_SMALL_INT..=MAX_SMALL_INT)
        .contains(&n)
        .then(|| Value::from_i64(n))
}

struct Builder {
    plan: Plan,
    current: [u8; 128],
    writes: u128,
    next: u8,
}

impl Builder {
    fn fresh(&mut self) -> Maybe<u8> {
        if usize::from(self.next) == LANES {
            return None;
        }
        self.next += 1;
        Some(self.next - 1)
    }

    fn read(&mut self, reg: u8) -> Maybe<u8> {
        if self.current[reg as usize] == EMPTY {
            let id = self.fresh()?;
            self.current[reg as usize] = id;
            self.plan.inputs.push((Reg(reg.into()), id));
        }
        Some(self.current[reg as usize])
    }

    fn write(&mut self, dst: u8, value: u8) {
        self.current[dst as usize] = value;
        self.writes |= 1_u128 << dst;
    }

    fn literal(&mut self, dst: u8, value: Value) -> Maybe<()> {
        let id = self.fresh()?;
        self.plan.literals.push((id, value));
        self.write(dst, id);
        Some(())
    }

    fn finish(mut self) -> Maybe<Plan> {
        if let Some((list, _)) = self.plan.append
            && self.current[usize::from(list.0)] != EMPTY
        {
            // The list is invariant. No scalar step can observe or replace
            // its header, even via an implicit input or a typed retirement.
            return None;
        }
        if !self.plan.reads.is_empty()
            && (self.plan.append.is_some()
                || self
                    .plan
                    .reads
                    .iter()
                    .any(|reg| self.current[usize::from(reg.0)] != EMPTY))
        {
            // Refuse loop-carried owners, redefinitions (including drops)
            // and all read/write combinations, even via different aliases.
            return None;
        }
        for &(reg, input) in &self.plan.inputs {
            let source = self.current[usize::from(reg.0)];
            if source != input {
                self.plan.carried.push((input, source));
            }
        }
        if self.plan.carried.is_empty() && self.plan.append.is_none() {
            return None;
        }
        while self.writes != 0 {
            let dst = self.writes.trailing_zeros();
            self.plan
                .outputs
                .push((Reg(dst as u16), self.current[dst as usize]));
            self.writes &= self.writes - 1;
        }
        self.plan.words = words::Layout::infer(&self.plan);
        Some(self.plan)
    }
}

// Reject receiver bindings and other non-scalar extensions before looking
// up the frame or reserving a site. The cold decoder uses the same set.
#[inline(always)]
fn scalar_extension(byte: u8) -> Maybe<ExtendedSubOpcode> {
    match byte {
        x if x == ExtendedSubOpcode::DropTyped as u8 => Some(ExtendedSubOpcode::DropTyped),
        x if x == ExtendedSubOpcode::CloneTyped as u8 => Some(ExtendedSubOpcode::CloneTyped),
        _ => None,
    }
}

#[cold]
fn prepare(module: &VbcModule, code: &[u8], head: usize, end: usize, slots: u16) -> Maybe<Plan> {
    // Decode only fixed-shape scalar operands. Never enter an arbitrary
    // recursive type decoder, even on a rejected candidate.
    let bytes = code.get(..end)?;
    let mut b = Builder {
        plan: Plan::default(),
        current: [EMPTY; 128],
        writes: 0,
        next: 0,
    };
    let mut pc = head;
    let mut guarded = false;
    let reg = |pc: &mut usize| {
        let r = *bytes.get(*pc)?;
        *pc += 1;
        (r < 128 && u16::from(r) < slots).then_some(r)
    };
    for _ in 0..LIMIT {
        let op = Opcode::from_byte(*bytes.get(pc)?)?;
        pc += 1;
        b.plan.count += 1;
        match op {
            Opcode::LoadI => {
                let dst = reg(&mut pc)?;
                b.literal(
                    dst,
                    small(encoding::decode_signed_varint(bytes, &mut pc).ok()?)?,
                )?;
            }
            Opcode::LoadK => {
                let dst = reg(&mut pc)?;
                let index = u32::try_from(encoding::decode_varint(bytes, &mut pc).ok()?).ok()?;
                let value = match module.get_constant(ConstId(index))? {
                    Constant::Int(n) => small(*n)?,
                    Constant::Float(n) if n.is_finite() => Value::from_f64(*n),
                    _ => return None,
                };
                b.plan.constants.push(index as usize);
                b.literal(dst, value)?;
            }
            Opcode::LoadUnit => {
                let dst = reg(&mut pc)?;
                b.literal(dst, Value::unit())?;
            }
            Opcode::GetE => {
                let dst = reg(&mut pc)?;
                let owner = Reg(reg(&mut pc)?.into());
                let lhs = b.read(reg(&mut pc)?)?;
                let rhs = match b.plan.reads.iter().position(|&r| r == owner) {
                    Some(index) => index,
                    None if b.plan.reads.len() < storage::ROOTS => {
                        b.plan.reads.push(owner);
                        b.plan.reads.len() - 1
                    }
                    None => return None,
                } as u8;
                let out = b.fresh()?;
                b.plan.steps.push(Step { op, lhs, rhs, out });
                b.write(dst, out);
            }
            Opcode::Mov => {
                let dst = reg(&mut pc)?;
                let id = b.read(reg(&mut pc)?)?;
                b.write(dst, id);
            }
            Opcode::ListPush if b.plan.append.is_none() => {
                let list = Reg(reg(&mut pc)?.into());
                let value = b.read(reg(&mut pc)?)?;
                b.plan.append = Some((list, value));
            }
            Opcode::Extended => {
                let sub = scalar_extension(*bytes.get(pc)?)?;
                pc += 1;
                let dst = if sub == ExtendedSubOpcode::CloneTyped {
                    Some(reg(&mut pc)?)
                } else {
                    None
                };
                let src = reg(&mut pc)?;
                let &[tag, id] = bytes.get(pc..pc + 2)? else {
                    return None;
                };
                pc += 2;
                if tag != crate::bytecode::CONCRETE_TYPE_TAG || id >= 128 {
                    return None;
                }
                let ty = TypeId(id.into());
                let declared = TypeRef::Concrete(ty);
                if let Some(dst) = dst {
                    if !ty.is_numeric()
                        || !matches!(copy_plan::direct_node(&declared), Some(CopyNode::Identity))
                    {
                        return None;
                    }
                    let id = b.read(src)?;
                    b.write(dst, id);
                    b.plan.typed_copy = true;
                } else {
                    if !crate::drop_plan::has_trivial_cleanup(&declared) {
                        return None;
                    }
                    b.plan.drops.push(Reg(src.into()));
                    b.literal(src, Value::unit())?;
                }
            }
            Opcode::Inc | Opcode::Dec | Opcode::CvtIF => {
                let dst = reg(&mut pc)?;
                let lhs = b.read(reg(&mut pc)?)?;
                let out = b.fresh()?;
                b.plan.steps.push(Step {
                    op,
                    lhs,
                    rhs: 0,
                    out,
                });
                b.write(dst, out);
            }
            Opcode::AddI
            | Opcode::SubI
            | Opcode::MulI
            | Opcode::ModI
            | Opcode::EqI
            | Opcode::NeI
            | Opcode::LtI
            | Opcode::LeI
            | Opcode::GtI
            | Opcode::GeI
            | Opcode::AddF
            | Opcode::SubF
            | Opcode::MulF
            | Opcode::DivF => {
                let dst = reg(&mut pc)?;
                if op == Opcode::EqI
                    && crate::interpreter::env_flags::is_set(
                        crate::interpreter::env_flags::Flag::TraceEqRuntime,
                    )
                {
                    return None;
                }
                let lhs = b.read(reg(&mut pc)?)?;
                let rhs = b.read(reg(&mut pc)?)?;
                let out = b.fresh()?;
                b.plan.steps.push(Step { op, lhs, rhs, out });
                b.write(dst, out);
            }
            Opcode::JmpNot | Opcode::JmpIf => {
                let lhs = b.read(reg(&mut pc)?)?;
                let delta = crate::bytecode::decode_branch_offset(bytes, &mut pc).ok()?;
                let target = pc.checked_add_signed(delta as isize)?;
                // Trace forward edges inside the cycle and fall through
                // exits. The other edge always replays from the header of
                // the uncommitted round, including skipped calls or stores.
                // A guard encodes the condition which *leaves* this path.
                if target <= pc || target >= code.len() {
                    return None;
                }
                let exit = if target < end {
                    #[cfg(feature = "portable_loops")]
                    {
                        b.plan.skips_arm = true;
                    }
                    pc = target;
                    if op == Opcode::JmpIf {
                        Opcode::JmpNot
                    } else {
                        Opcode::JmpIf
                    }
                } else {
                    op
                };
                guarded = true;
                b.plan.steps.push(Step {
                    op: exit,
                    lhs,
                    rhs: 0,
                    out: 0,
                });
            }
            Opcode::Jmp if guarded => {
                let delta = crate::bytecode::decode_branch_offset(bytes, &mut pc).ok()?;
                if pc == end && pc.checked_add_signed(delta as isize)? == head {
                    return b.finish();
                }
                return None;
            }
            _ => return None,
        }
    }
    None
}

// The version graph, storage leases, cancellation boundaries and commit
// protocol are identical for both register representations.
trait Lane: Copy {
    const EMPTY: Self;
    fn input(raw: Value) -> Maybe<Self>;
    fn bind(raw: Value, _id: u8, _plan: &Plan) -> Maybe<Self> {
        Self::input(raw)
    }
    fn literal(raw: Value) -> Self;
    fn publish(self, id: u8, plan: &Plan) -> Value;
    fn evaluate(plan: &Plan, v: &mut [Self; LANES], storage: &Storage<'_>) -> Maybe<()>;
}

impl Lane for Value {
    const EMPTY: Self = Value::unit();

    #[inline]
    fn input(raw: Value) -> Maybe<Self> {
        (raw.is_inline_int() || raw.is_float() || raw.is_bool()).then_some(raw)
    }
    #[inline]
    fn literal(raw: Value) -> Self {
        raw
    }
    #[inline]
    fn publish(self, _: u8, _: &Plan) -> Value {
        self
    }
    #[inline]
    fn evaluate(plan: &Plan, v: &mut [Value; LANES], storage: &Storage<'_>) -> Maybe<()> {
        for step in &plan.steps {
            let lhs = v[step.lhs as usize];
            // The index of a read-only owner uses the rhs lane field.
            let rhs = v[step.rhs as usize];
            v[step.out as usize] = match step.op {
                Opcode::JmpNot | Opcode::JmpIf => {
                    if lhs.is_truthy() == (step.op == Opcode::JmpIf) {
                        return None;
                    }
                    continue;
                }
                Opcode::AddF | Opcode::SubF | Opcode::MulF | Opcode::DivF => {
                    float_arith::direct_binary(step.op, lhs, rhs)?
                }
                Opcode::LtI | Opcode::LeI | Opcode::GtI | Opcode::GeI => {
                    super::binary(step.op, lhs, rhs)?
                }
                Opcode::GetE if lhs.is_inline_int() => {
                    storage.read(step.rhs, inline_int_i64(lhs))?
                }
                Opcode::CvtIF if lhs.is_inline_int() => {
                    super::integer_region::integer_to_float(inline_int_i64(lhs))
                }
                Opcode::EqI | Opcode::NeI if lhs.is_inline_int() && rhs.is_inline_int() => {
                    Value::from_bool((lhs.to_bits() == rhs.to_bits()) == (step.op == Opcode::EqI))
                }
                Opcode::Inc | Opcode::Dec if lhs.is_inline_int() => {
                    let delta = if step.op == Opcode::Inc { 1 } else { -1 };
                    small(inline_int_i64(lhs) + delta)?
                }
                _ if lhs.is_inline_int() && rhs.is_inline_int() => {
                    let (a, b) = (inline_int_i64(lhs), inline_int_i64(rhs));
                    let n = if step.op == Opcode::ModI {
                        a.checked_rem(b)?
                    } else {
                        super::arithmetic(step.op, a, b)?
                    };
                    // Do not allocate a boxed integer during speculation.
                    small(n)?
                }
                _ => return None,
            };
        }
        Some(())
    }
}
impl Plan {
    fn execute(&self, state: &mut InterpreterState, base: u32, rounds: u64) -> u64 {
        if self.words.is_some() {
            // A miss before the loan is harmless. A side exit after entry
            // always resumes the table at the first uncommitted round.
            if let Some(charged) = self.run::<i64>(state, base, rounds) {
                return charged;
            }
        }
        self.run::<Value>(state, base, rounds).unwrap_or(0)
    }

    #[inline(never)]
    fn run<T: Lane>(&self, state: &mut InterpreterState, base: u32, rounds: u64) -> Maybe<u64> {
        let mut first = [T::EMPTY; LANES];
        for &(reg, id) in &self.inputs {
            first[id as usize] = T::bind(state.registers.get(base, reg), id, self)?;
        }
        for &(id, literal) in &self.literals {
            first[id as usize] = T::literal(literal);
        }
        let Some(mut storage) = Storage::borrow(state, base, self) else {
            return Some(0);
        };
        let mut second = first;
        let (mut committed, mut trial) = (&mut first, &mut second);
        let mut completed = 0;
        for i in 0..rounds {
            if i != 0 {
                // Parallel phi copies, including swaps. A failed probe can
                // only damage the other bank, never the last complete one.
                for &(dst, src) in &self.carried {
                    trial[dst as usize] = committed[src as usize];
                }
            }
            if T::evaluate(self, trial, &storage).is_none() {
                break;
            }
            // All guards (including those after the store) have passed.
            // Growth and its ownership ticket stay at the ordinary opcode.
            if let Storage::Append(window, lane) = &mut storage
                && !window.push(trial[*lane as usize].publish(*lane, self))
            {
                break;
            }
            std::mem::swap(&mut committed, &mut trial);
            completed += 1;
        }
        if completed > 0 {
            let registers = &mut state.registers;
            // No references, observers, calls or allocations in the region.
            // Keep every retirement in order, including repeated drops of
            // one physical slot. Its final definition can be a later write.
            for _ in 0..completed {
                for &reg in &self.drops {
                    cbgr::retire_register(registers, base, reg);
                }
            }
            for &(reg, id) in &self.outputs {
                registers.set(base, reg, committed[id as usize].publish(id, self));
            }
        }
        Some(completed * u64::from(self.count))
    }
}

struct Site {
    key: (FunctionId, usize, usize),
    plan: Maybe<Heap<Plan>>,
}

pub(in crate::interpreter) struct Cache {
    sites: List<Maybe<Site>>,
    indexed: super::SiteCache<verum_common::Shared<indexed::Plan>>,
}

impl Default for Cache {
    fn default() -> Self {
        Self {
            sites: List::new(),
            indexed: super::SiteCache { sites: List::new() },
        }
    }
}

/// The dispatcher has already charged the closing jump and set PC to head.
pub(super) fn repeat(
    state: &mut InterpreterState,
    code: &[u8],
    head: usize,
    end: usize,
) -> Maybe<()> {
    if *code.get(head)? == Opcode::Len as u8 {
        // The dispatcher's indexed entry can propagate fallible copy nodes.
        return None;
    }
    if *code.get(head)? == Opcode::Extended as u8 {
        scalar_extension(*code.get(head + 1)?)?;
    }
    let frame = state.call_stack.current()?;
    let id = frame.function;
    if !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || state.config.count_instructions
        || state.transient.observes_branch()
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || !transient::verified_entry(state, id)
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
    let sites = &mut state.transient.numeric_loops.sites;
    if sites.is_empty() {
        sites.resize_with(SITES, || None);
    }
    let key = (id, head, end);
    let index = ((id.0 as usize).wrapping_mul(31) ^ head ^ (end >> 4)) % SITES;
    let index = (0..4)
        .map(|n| (index + n) % SITES)
        .find(|&i| sites[i].as_ref().is_none_or(|site| site.key == key))?;
    #[cfg(feature = "portable_loops")]
    let fresh = sites[index].is_none();
    let site = sites[index].get_or_insert_with(|| Site {
        key,
        plan: prepare(&state.module, code, head, end, frame.reg_count).map(Heap::new),
    });
    #[cfg(feature = "portable_loops")]
    let site = if fresh && site.plan.as_ref().is_none_or(|plan| plan.skips_arm) {
        // A forward branch inside this cycle compiled only its taken arm.
        // Discover a full graph on the first actual backedge, retaining the
        // path-local plan for this round and later guard failures.
        super::super::portable::discover(state, id);
        state.transient.numeric_loops.sites[index].as_mut()?
    } else {
        site
    };
    let plan = site.plan.as_ref()?;
    let count = state.global_instruction_count;
    let mut budget = POLL_MASK - (count & POLL_MASK);
    if state.config.max_instructions != 0 {
        budget = budget.min(state.config.max_instructions.saturating_sub(count));
    }
    let rounds = budget / u64::from(plan.count);
    if rounds == 0
        || ((plan.typed_copy || !plan.drops.is_empty())
            && state.config.typed_copy_limits.max_work == 0)
        || plan
            .constants
            .iter()
            .any(|&id| matches!(state.literal_cache.get(id), Some(Some(_))))
    {
        return None;
    }
    // Lend the whole state exclusively to the checked storage window.
    // The executor cannot reenter dispatch, change images or evict a site.
    let plan = site.plan.take()?;
    let charged = plan.execute(state, base, rounds);
    state.global_instruction_count += charged;
    #[cfg(feature = "dispatch_samples")]
    if charged != 0 {
        crate::interpreter::samples::region("numeric_loop");
    }
    state.transient.numeric_loops.sites[index]
        .as_mut()
        .expect("non-reentrant loop retains its site")
        .plan = Some(plan);
    Some(())
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/loop_region.rs"]
mod tests;
