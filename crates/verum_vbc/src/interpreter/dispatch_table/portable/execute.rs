//! A verified numeric frame between dispatcher polls. The plan contains
//! physical register numbers, never references to a running activation.
//! End read loans before stores. Publish the prefix only on exit. The caller owns PC and fuel.
use super::super::{arith_helpers::inline_int_i64, cbgr, float_arith, scalar_run};
use super::{
    Progress, arrays,
    plan::{Op, Plan, Slot},
};
use crate::{
    instruction::{Opcode, Reg},
    interpreter::{InterpreterState, RegisterFile, registers::GEN_MAX},
    jit::verify::{MAX_JIT_REGISTERS, ScalarSlotKind as Kind},
    types::TypeId,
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

#[inline]
fn fits(word: Value, ty: TypeId) -> bool {
    match ty {
        TypeId::INT => word.is_inline_int(),
        TypeId::FLOAT => word.is_float(),
        TypeId::BOOL => word.is_bool(),
        TypeId::UNIT => word.is_unit(),
        _ => false,
    }
}

struct Window {
    words: [Value; WIDTH],
    // One bit per actual destination in this segment, including retirements.
    dirty: [u64; MASKS],
    drops: [u16; WIDTH],
    base: u32,
    index: usize,
    steps: usize,
    #[cfg(feature = "heap_census")]
    mix: super::mix::Mix,
}

impl Window {
    #[inline(always)]
    fn new(base: u32) -> Self {
        Self {
            words: [Value::unit(); WIDTH],
            dirty: [0; MASKS],
            drops: [0; WIDTH],
            base,
            index: 0,
            steps: 0,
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

    #[inline]
    fn retire(&mut self, state: &InterpreterState, src: Slot) -> Maybe<()> {
        let i = usize::from(src.0);
        let delta = self.drops[i].checked_add(1)?;
        let generation = state.registers.get_generation(self.base + u32::from(src.0));
        // Leave the epoch-changing instruction itself to ordinary dispatch.
        if generation > GEN_MAX - u32::from(delta) {
            return None;
        }
        self.drops[i] = delta;
        self.write(src, Value::unit());
        Some(())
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
        let stop = (|| {
            while steps < limit {
                let op = *plan.steps.get(index)?;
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
                        // The native live-in set excludes retirements. A clean
                        // slot still has its exact word in the physical frame.
                        // A store ends read loans but retains pending drops.
                        let i = usize::from(src.0);
                        let word = if self.dirty[i / 64] & (1 << (i % 64)) != 0 {
                            self.read(src)
                        } else {
                            state.registers.get(self.base, src.reg())
                        };
                        if !work || !(word.is_unit() || fits(word, ty.id())) {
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
                        let literal = plan.literals.get(usize::from(literal))?;
                        if let Some(id) = literal.const_id
                            && let Some(Some(cached)) = state.literal_cache.get(id as usize)
                            && cached.to_bits() != literal.value.to_bits()
                        {
                            return None;
                        }
                        self.write(dst, literal.value);
                    }
                    Op::BinaryI { op, dst, a, b } => {
                        let n = scalar_run::arithmetic(
                            op,
                            integer(self.read(a))?,
                            integer(self.read(b))?,
                        )?;
                        self.write(dst, small(n)?);
                    }
                    Op::UnaryI { op, dst, src } => {
                        let n = integer(self.read(src))?;
                        self.write(
                            dst,
                            small(match op {
                                Opcode::Inc => n + 1,
                                Opcode::Dec => n - 1,
                                _ => return None,
                            })?,
                        );
                    }
                    Op::BinaryF { op, dst, a, b } => {
                        let a = float_arith::direct_operand(self.read(a))?;
                        let b = float_arith::direct_operand(self.read(b))?;
                        let (result, _) = float_arith::binary(op, a, b)?;
                        if result.is_nan() {
                            return None;
                        }
                        self.write(dst, Value::from_f64(result));
                    }
                    Op::CmpI { op, dst, a, b } => {
                        self.write(
                            dst,
                            Value::from_bool(compare(op, self.read(a), self.read(b))?),
                        );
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
