//! A verified numeric frame between dispatcher polls. The plan contains
//! physical register numbers, never references to a running activation.
//! End read loans before stores. Publish the prefix only on exit. The caller owns PC and fuel.
use super::super::{arith_helpers::inline_int_i64, cbgr, comparison, float_arith, scalar_run};
use super::{
    Progress, arrays,
    blocks::{self, ActionKind, Block},
    plan::{Op, Plan, Scalar, Slot, fits},
};
use crate::{
    instruction::{CompareOp, Opcode, Reg, UnaryFloatOp},
    interpreter::{InterpreterState, RegisterFile, registers::GEN_MAX},
    jit::verify::{MAX_JIT_REGISTERS, ScalarSlotKind as Kind},
    value::{MAX_SMALL_INT, MIN_SMALL_INT, Value},
};
use verum_common::Maybe;

const WIDTH: usize = MAX_JIT_REGISTERS as usize;
const MASKS: usize = WIDTH.div_ceil(64);

#[inline(always)]
fn integer(word: Value) -> Maybe<i64> {
    word.is_inline_int().then(|| inline_int_i64(word))
}

#[inline(always)]
fn small(n: i64) -> Maybe<Value> {
    // Even a dead result must not allocate a box during speculation.
    (MIN_SMALL_INT..=MAX_SMALL_INT)
        .contains(&n)
        .then(|| Value::from_i64(n))
}

#[inline(always)]
fn compare(op: Opcode, a: Value, b: Value) -> Maybe<bool> {
    let (a, b) = (integer(a)?, integer(b)?);
    Some(match op {
        Opcode::EqI => a == b,
        Opcode::NeI => a != b,
        Opcode::LtI => a < b,
        Opcode::LeI => a <= b,
        Opcode::GtI => a > b,
        Opcode::GeI => a >= b,
        _ => return None,
    })
}

#[inline(always)]
fn binary_int(op: Opcode, left: Value, right: Value) -> Maybe<Value> {
    small(scalar_run::arithmetic(op, integer(left)?, integer(right)?)?)
}

#[inline(always)]
fn unary_int(op: Opcode, input: Value) -> Maybe<Value> {
    let n = integer(input)?;
    small(match op {
        Opcode::Inc => n + 1,
        Opcode::Dec => n - 1,
        _ => return None,
    })
}

#[inline(always)]
fn binary_float(op: Opcode, left: Value, right: Value) -> Maybe<Value> {
    let a = float_arith::direct_operand(left)?;
    let b = float_arith::direct_operand(right)?;
    let (result, _) = float_arith::binary(op, a, b)?;
    (!result.is_nan()).then(|| Value::from_f64(result))
}

#[inline(always)]
fn ordered_float(word: Value) -> Maybe<f64> {
    // A signalling NaN can be an untagged word. Leave all NaN handling
    // to the wire handler, including payload and quiet-bit changes.
    float_arith::direct_operand(word).filter(|x| !x.is_nan())
}

#[inline(always)]
fn abs_float(word: Value) -> Maybe<Value> {
    Some(Value::from_f64(float_arith::unary(
        UnaryFloatOp::Abs,
        ordered_float(word)?,
    )))
}

#[inline(always)]
fn compare_float(op: CompareOp, a: Value, b: Value) -> Maybe<Value> {
    Some(Value::from_bool(comparison::compare_float(
        op,
        ordered_float(a)?,
        ordered_float(b)?,
    )))
}

#[inline(always)]
fn accepts_drop(word: Value, ty: Scalar) -> bool {
    word.is_unit() || fits(word, ty.id())
}

#[inline]
fn checked_literal(state: &InterpreterState, plan: &Plan, literal: u16) -> Maybe<Value> {
    let literal = plan.literals.get(usize::from(literal))?;
    if let Some(id) = literal.const_id
        && let Some(Some(cached)) = state.literal_cache.get(id as usize)
        && cached.to_bits() != literal.value.to_bits()
    {
        return None;
    }
    Some(literal.value)
}

struct Window {
    words: [Value; blocks::WORDS],
    // One bit per actual destination in this segment, including retirements.
    dirty: [u64; MASKS],
    drops: [u16; WIDTH],
    defer: bool,
    base: u32,
    index: usize,
    steps: usize,
    #[cfg(test)]
    block_lookups: usize,
    #[cfg(feature = "heap_census")]
    mix: super::mix::Mix,
}

impl Window {
    #[inline(always)]
    fn new(base: u32) -> Self {
        Self {
            words: [Value::unit(); blocks::WORDS],
            dirty: [0; MASKS],
            drops: [0; WIDTH],
            defer: false,
            base,
            index: 0,
            steps: 0,
            #[cfg(test)]
            block_lookups: 0,
            #[cfg(feature = "heap_census")]
            mix: super::mix::Mix::default(),
        }
    }

    #[inline(always)]
    fn read(&self, reg: Slot) -> Value {
        // The linker checks all operands, including the cold branch arms.
        self.words[usize::from(reg.0)]
    }

    #[inline(always)]
    fn write(&mut self, reg: Slot, word: Value) {
        let i = usize::from(reg.0);
        self.words[i] = word;
        self.dirty[i / 64] |= 1 << (i % 64);
    }

    #[inline(always)]
    fn before_drop(&self, state: &InterpreterState, src: Slot) -> Value {
        // Native live-ins omit slots used only for retirement.
        let i = usize::from(src.0);
        if self.dirty[i / 64] & (1 << (i % 64)) == 0 {
            state.registers.get(self.base, src.reg())
        } else {
            self.read(src)
        }
    }

    #[inline]
    fn retired(&self, state: &InterpreterState, src: Slot, count: u8) -> Maybe<u16> {
        let delta = self.drops[usize::from(src.0)].checked_add(u16::from(count))?;
        let generation = state.registers.get_generation(self.base + u32::from(src.0));
        // Leave the epoch-changing instruction itself to ordinary dispatch.
        (generation <= GEN_MAX - u32::from(delta)).then_some(delta)
    }

    #[inline]
    fn retire(&mut self, state: &InterpreterState, src: Slot) -> Maybe<()> {
        self.drops[usize::from(src.0)] = self.retired(state, src, 1)?;
        self.write(src, Value::unit());
        Some(())
    }

    // Until the first partial piece, every dirty word with a recipe was
    // defined by a complete piece. Once scalar fallback can produce any
    // intermediate version, never use this shortcut again on this visit.
    #[inline]
    fn restore(&mut self, plan: &Plan) {
        if !self.defer {
            return;
        }
        self.defer = false;
        for &(slot, source) in &plan.blocks.recovery {
            let i = usize::from(slot.0);
            if self.dirty[i / 64] & (1 << (i % 64)) != 0 {
                self.words[i] = self.words[source.index()];
                #[cfg(feature = "heap_census")]
                {
                    self.mix.outputs += 1;
                }
            }
        }
    }

    // The checked graph owns the block boundaries. All actions are pure or
    // read through the current segment. A failure dirties only scratch, so
    // ordinary execution can locate the exact failing PC without undoing a
    // store, charging extra fuel, or losing an intermediate register version.
    #[inline]
    fn try_block(
        &mut self,
        state: &InterpreterState,
        views: &mut arrays::Segment<'_>,
        plan: &Plan,
        index: usize,
        block: Block<'_>,
    ) -> Maybe<usize> {
        if block.work && state.config.typed_copy_limits.max_work == 0 {
            return None;
        }
        debug_assert!(index + block.len <= plan.steps.len());
        for action in block.actions {
            let ip = usize::from(action.ip);
            let a = || self.words[action.a.index()];
            let b = || self.words[action.b.index()];
            let word = match action.kind {
                ActionKind::BinaryI(op) => binary_int(op, a(), b())?,
                ActionKind::BinaryF(op) => binary_float(op, a(), b())?,
                ActionKind::AbsF => abs_float(a())?,
                ActionKind::CmpF(op) => compare_float(op, a(), b())?,
                ActionKind::UnaryI(op) => unary_int(op, a())?,
                ActionKind::CmpI(op) => Value::from_bool(compare(op, a(), b())?),
                ActionKind::GetE { view, owner } => views.get(view, Reg(u16::from(owner)), a())?,
                ActionKind::Project { view, owner } => views.field(view, Reg(u16::from(owner)))?,
                ActionKind::ReadProjected(view) => views.get_field(view, a(), b())?,
                ActionKind::CheckLiteral(id) => {
                    checked_literal(state, plan, u16::from(id))?;
                    continue;
                }
                ActionKind::CheckClone(ty) => {
                    fits(a(), ty.id()).then_some(())?;
                    continue;
                }
                ActionKind::CheckDropEntry { src, ty } => {
                    accepts_drop(self.before_drop(state, src), ty).then_some(())?;
                    continue;
                }
                ActionKind::CheckDropValue(ty) => {
                    accepts_drop(a(), ty).then_some(())?;
                    continue;
                }
            };
            self.words[blocks::RESULTS + ip] = word;
        }

        // Complete every guard before changing any live slot or retirement.
        let (direct, cycles) = block.outputs.split_at(block.direct);
        for &(slot, count) in block.retirements {
            self.retired(state, slot, count)?;
        }
        for &(slot, count) in block.retirements {
            self.drops[usize::from(slot.0)] += u16::from(count);
        }
        for (bank, mask) in self.dirty.iter_mut().zip(block.dirty) {
            *bank |= mask;
        }
        let deferred = if self.defer { block.deferred } else { 0 };
        for out in &direct[deferred..] {
            self.words[usize::from(out.dst.0)] = self.words[out.source.index()];
        }
        // No Result remains live. The linker proved that each remaining
        // source is an entry word whose destination is still untouched.
        for (i, out) in cycles.iter().enumerate() {
            self.words[blocks::RESULTS + i] = self.words[out.source.index()];
        }
        for (i, out) in cycles.iter().enumerate() {
            self.words[usize::from(out.dst.0)] = self.words[blocks::RESULTS + i];
        }
        #[cfg(feature = "heap_census")]
        self.mix.commit_block(
            &plan.steps[index..index + block.len],
            block.actions.len(),
            block.outputs.len() - deferred,
        );
        Some(block.len)
    }

    fn publish(&mut self, registers: &mut RegisterFile) {
        // No alias, observer, callback or rollover can distinguish intermediate
        // slot versions. Preserve the exact count even when a later write wins.
        for (bank, bits) in self.dirty.iter_mut().enumerate() {
            if *bits == 0 {
                continue;
            }
            let mut pending = std::mem::take(bits);
            while pending != 0 {
                let i = bank * 64 + pending.trailing_zeros() as usize;
                pending &= pending - 1;
                let reg = Reg(i as u16);
                let drops = self.drops[i];
                if drops != 0 {
                    let physical = self.base + u32::from(reg.0);
                    if !registers.try_retire_repeated_scalar(physical, drops) {
                        for _ in 0..drops {
                            cbgr::retire_register(registers, self.base, reg);
                        }
                    }
                    self.drops[i] = 0;
                    // Both retirement paths already installed this exact word.
                    if self.words[i].to_bits() == Value::unit().to_bits() {
                        continue;
                    }
                }
                registers.set(self.base, reg, self.words[i]);
            }
        }
    }

    /// A returned store is still unexecuted. End the read segment before
    /// touching the backing. The scalar register window remains private.
    fn segment(
        &mut self,
        arrays: &arrays::Arrays<'_>,
        plan: &Plan,
        limit: usize,
    ) -> Maybe<(u8, Reg, Slot, Slot)> {
        let (state, mut views) = arrays.segment();
        let work = state.config.typed_copy_limits.max_work != 0;
        // Keep the instruction and fuel cursors local even across borrowed
        // reads. A guard refusal saves the cursor of the failed instruction.
        let mut index = self.index;
        let mut steps = self.steps;
        // A failed or partial piece has no nested entry. Skip directory
        // probes for its remaining scalar steps only. Count consumed steps
        // so a later backward branch can still enter an earlier piece.
        let mut probe_from = steps;
        let stop = (|| {
            while steps < limit {
                let op = *plan.steps.get(index)?;
                if !op.ends_piece() && steps >= probe_from && limit - steps >= blocks::MIN_STEPS {
                    #[cfg(test)]
                    {
                        self.block_lookups += 1;
                    }
                    if let Some(block) = plan.blocks.at(index) {
                        if block.len <= limit - steps
                            && let Some(n) = self.try_block(state, &mut views, plan, index, block)
                        {
                            index += n;
                            steps += n;
                            continue;
                        }
                        self.restore(plan);
                        probe_from = steps + block.len.min(limit - steps);
                    }
                } else if limit - steps < blocks::MIN_STEPS {
                    // The directory probe was skipped for the final step,
                    // which might produce an intermediate version.
                    self.restore(plan);
                }
                let mut next = index + 1;
                match op {
                    Op::Exit => return None,
                    Op::Nop => {}
                    Op::Jump { target } => next = usize::from(target),
                    Op::Branch { cond, when, target } => {
                        let word = self.read(cond);
                        if !word.is_bool() && !word.is_inline_int() {
                            return None;
                        }
                        if word.is_truthy() == when {
                            next = usize::from(target);
                        }
                    }
                    Op::JmpCmp { op, a, b, target } => {
                        if compare(op, self.read(a), self.read(b))? {
                            next = usize::from(target);
                        }
                    }
                    Op::SetE {
                        arr,
                        idx,
                        value,
                        view,
                    } => {
                        return Some((view, arr, idx, value));
                    }
                    Op::DropTyped { src, ty } => {
                        let word = self.before_drop(state, src);
                        if !work || !accepts_drop(word, ty) {
                            return None;
                        }
                        self.retire(state, src)?;
                    }
                    // The only inputs to the window are checked live-ins,
                    // scalar literals, typed operations and checked array reads.
                    // Physical frame values used solely for retirement never
                    // enter the window. A move cannot introduce a new tag.
                    Op::Mov { dst, src } => self.write(dst, self.read(src)),
                    Op::Load { dst, literal } => {
                        self.write(dst, checked_literal(state, plan, literal)?);
                    }
                    Op::BinaryI { op, dst, a, b } => {
                        self.write(dst, binary_int(op, self.read(a), self.read(b))?);
                    }
                    Op::UnaryI { op, dst, src } => {
                        self.write(dst, unary_int(op, self.read(src))?);
                    }
                    Op::AbsF { dst, src } => self.write(dst, abs_float(self.read(src))?),
                    Op::CmpF { op, dst, a, b } => {
                        self.write(dst, compare_float(op, self.read(a), self.read(b))?);
                    }
                    Op::SqrtF64 { dst, src } => {
                        // Leave NaN payloads and invalid roots to the wire handler.
                        // Both signs of zero pass. No fallible step follows the
                        // MathExtended coercion, even for an in-place destination.
                        let word = self.read(src);
                        let x = ordered_float(word)?;
                        if x < 0.0 {
                            return None;
                        }
                        let input = crate::interpreter::lenient::f64_or_zero(word);
                        let result = float_arith::unary(UnaryFloatOp::Sqrt, input);
                        self.write(dst, Value::from_f64(result));
                    }
                    Op::BinaryF { op, dst, a, b } => {
                        self.write(dst, binary_float(op, self.read(a), self.read(b))?);
                    }
                    Op::CmpI { op, dst, a, b } => {
                        self.write(
                            dst,
                            Value::from_bool(compare(op, self.read(a), self.read(b))?),
                        );
                    }
                    Op::Project { dst, obj, view } => {
                        self.write(dst, views.field(view, obj)?);
                    }
                    Op::ReadProjected {
                        dst,
                        arr,
                        idx,
                        view,
                    } => {
                        self.write(dst, views.get_field(view, self.read(arr), self.read(idx))?);
                    }
                    Op::GetE {
                        dst,
                        arr,
                        idx,
                        view,
                    } => {
                        self.write(dst, views.get(view, arr, self.read(idx))?);
                    }
                    Op::CloneTyped { dst, src, ty } => {
                        // Only statically proven identity operations reach
                        // the IR. Preserve the ordinary one-node work charge.
                        let word = self.read(src);
                        if !work || !fits(word, ty.id()) {
                            return None;
                        }
                        self.write(dst, word);
                    }
                }
                #[cfg(feature = "heap_census")]
                self.mix.complete(op);
                index = next;
                steps += 1;
            }
            None
        })();
        self.index = index;
        self.steps = steps;
        stop
    }
}

/// The caller has validated this physical frame, observation policy and
/// verified image. The already charged entry instruction counts toward limit.
pub(super) fn run(state: &mut InterpreterState, plan: &Plan, limit: usize) -> Maybe<Progress> {
    if limit == 0 || plan.registers > MAX_JIT_REGISTERS || !state.registers.direct_access() {
        return None;
    }
    let base = state.reg_base();
    let mut window = Window::new(base);
    window.defer = !plan.blocks.recovery.is_empty();
    // Only the compact portion of the literal pool is addressable by blocks.
    // LoadK still checks the current cache at its own position before commit.
    for (slot, literal) in window.words[blocks::LITERALS..blocks::WORDS - 1]
        .iter_mut()
        .zip(&plan.literals)
    {
        *slot = literal.value;
    }
    // Seed only scalar reads not dominated by a definition. Views borrow
    // their owners separately and untouched destinations are never flushed.
    for &(reg, kind) in &plan.live {
        let word = state.registers.get(base, Reg(reg));
        if !match kind {
            Kind::Int => word.is_inline_int(),
            Kind::Float => word.is_float(),
            Kind::Bool => word.is_bool(),
            Kind::Unit => word.is_unit(),
            _ => false,
        } {
            return None;
        }
        window.words[usize::from(reg)] = word;
    }
    let mut arrays = arrays::Arrays::borrow(state, plan.views.as_slice())?;
    while window.steps < limit {
        let store = window.segment(&arrays, plan, limit);
        let Some((view, arr, idx, value)) = store else {
            break;
        };
        if !arrays.store_word(view, arr, window.read(idx), window.read(value)) {
            break;
        }
        #[cfg(feature = "heap_census")]
        window.mix.complete(plan.steps[window.index]);
        window.index += 1;
        window.steps += 1;
    }
    #[cfg(feature = "heap_census")]
    let published = window.dirty.iter().map(|bits| bits.count_ones()).sum();
    window.restore(plan);
    window.publish(arrays.registers_mut());
    (window.steps != 0).then_some(Progress {
        next_pc: plan.resume[window.index],
        steps: window.steps,
        #[cfg(feature = "heap_census")]
        mix: window.mix,
        #[cfg(feature = "heap_census")]
        published,
    })
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/portable_execute.rs"]
mod tests;
