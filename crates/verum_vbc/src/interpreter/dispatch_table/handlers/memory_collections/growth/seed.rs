//! Exact register writes for the already decoded prefix up to the first
//! push. No second instruction matcher, witness lookup, arithmetic or allocation.
use super::{Growth, InterpreterState, Locals, Maybe, Opcode, Reg, Value, WIDTH};
use crate::{
    interpreter::{dispatch_table::live_jit_poll_window, error::InterpreterResult, heap::Heap},
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};

pub(super) struct Seed {
    // One scalar definition per prefix instruction, comparison and optional copy.
    writes: [(Reg, Value); WIDTH + 2],
    count: usize,
    value: Maybe<Value>,
}

impl Seed {
    fn new(state: &InterpreterState, list: Reg, initial: usize, overlap: bool) -> Maybe<Self> {
        // Even an interrupt between NewList and the first push can expose
        // the original 16-slot (or hinted) backing. Keep those on the wire.
        // Installing the descriptor may clear the frame's last mapped
        // scalar. Defer ordinary growth preparation until after that write.
        if initial >= Heap::MAX_COUNTED_LENGTH
            || !state.registers.direct_access()
            || state.pending_call_witness.is_some()
            || state.config.count_instructions
            || state.config.typed_copy_limits.max_work == 0
            || live_jit_poll_window(state).is_some()
        {
            return None;
        }
        if overlap
            && !state
                .transient
                .local_lists
                .replaces_loan(state.call_stack.depth(), list)
        {
            return None;
        }
        // The first write has no local source. A copy from an ambient
        // register or a non-literal must run through ordinary dispatch.
        // Inspect only the tag, leaving all operand validation to schedule.
        let frame = state.call_stack.current()?;
        let tag = *state.current_bytecode()?.get(frame.pc as usize)?;
        if tag != Opcode::LoadI as u8 && tag != Opcode::LoadF as u8 && tag != Opcode::LoadK as u8 {
            return None;
        }
        let function = state.module.get_function(frame.function)?;
        if function.bytecode_length == 0 || frame.reg_count != function.register_count {
            return None;
        }
        Some(Self {
            writes: [(Reg(0), Value::unit()); WIDTH + 2],
            count: 0,
            value: None,
        })
    }

    fn record(&mut self, dst: Reg, value: Value) {
        self.writes[self.count] = (dst, value);
        self.count += 1;
    }

    pub(super) fn integer(&mut self, dst: Reg, word: i64) {
        if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&word) {
            self.record(dst, Value::from_i64(word));
        }
    }

    pub(super) fn float(&mut self, dst: Reg, word: f64) {
        if let Some(value) = Value::try_from_f64_bits(word.to_bits())
            && value.is_float()
        {
            self.record(dst, value);
        }
    }

    fn read(&self, src: Reg) -> Maybe<Value> {
        self.writes[..self.count]
            .iter()
            .rev()
            .find_map(|&(reg, word)| (reg == src).then_some(word))
    }

    pub(super) fn copy(&mut self, dst: Reg, src: Reg) {
        // Only a scalar defined by this prefix can be copied here. The
        // decoder has required a concrete identity for every CloneTyped.
        if let Some(word) = self.read(src) {
            self.record(dst, word);
        }
    }

    pub(super) fn finish(
        &mut self,
        steps: usize,
        flag: Reg,
        copied: Maybe<(Reg, Reg)>,
        pushed: Reg,
    ) {
        if self.count != steps {
            return;
        }
        // Comparison of literal zero with the positive invariant bound.
        self.record(flag, Value::from_bool(true));
        if let Some((dst, src)) = copied {
            self.copy(dst, src);
            if self.count != steps + 2 {
                return;
            }
        }
        self.value = self.read(pushed);
    }
}

impl Growth {
    pub(in super::super) fn construct(
        state: &mut InterpreterState,
        list: Reg,
        initial: usize,
    ) -> InterpreterResult<()> {
        let overlap = !state
            .transient
            .local_lists
            .independent_constructor(state.call_stack.depth());
        let mut seed = Seed::new(state, list, initial, overlap);
        let mut start = seed
            .as_mut()
            .and_then(|prefix| Self::prepare(state, list, initial, Some(prefix)));
        let mut complete = None;
        let (owner, backing) =
            super::super::Storage::List.allocate_with(state, initial, |state| {
                let visit = &start.as_ref()?.visit;
                let value = seed.as_ref()?.value?;
                let fill = visit.window(state, initial, value, false)?;
                if !super::may_publish(state, state.global_instruction_count, fill.end) {
                    return None;
                }
                let len = fill.len;
                if overlap {
                    // The old pair normally retires after the initial reservation.
                    // Keep it live through allocation of the final backing only
                    // when the entire overlap fits a previously observed peak.
                    // The last two geometric capacities are below len and 2*len.
                    let extra = len
                        .checked_mul(3 * size_of::<Value>())?
                        .checked_add(2 * super::OBJECT_HEADER_SIZE)?;
                    if state.heap.allocated().checked_add(extra)? > state.heap.stats().peak_bytes {
                        return None;
                    }
                }
                let (backing, capacity) = state.heap.counted_growth(initial, len, value, None)?;
                complete = Some((capacity, fill));
                Some((backing, capacity, len))
            })?;

        // Both allocations have now committed. On a failed construction the
        // old register and any live loan on it remain untouched.
        let retired = Locals::overwriting(state, list);
        state.set_reg(list, Value::from_ptr(owner.as_ptr().cast::<u8>()));
        state.transient.growth = None;
        if complete.is_none() && (seed.is_none() || overlap) {
            // Overwriting a previous owner may change live slot generations.
            start = Self::prepare(state, list, initial, None);
        }
        if let Some(super::Start {
            visit,
            function,
            base,
            slot,
        }) = start
        {
            let producer = Self {
                owner: super::Allocation::issued(&owner),
                backing: super::Allocation::issued(&backing),
                function,
                base,
                list,
                slot,
                capacity: initial,
                visit,
            };
            if let Some((capacity, fill)) = complete {
                // All fallible work preceded publication. These are the
                // exact final registers at the last push, including the
                // comparison flag even when the copy overwrites that flag.
                let seed = seed
                    .as_ref()
                    .expect("a committed fill requires an exact seed");
                for &(dst, word) in &seed.writes[..seed.count] {
                    state.set_reg(dst, word);
                }
                producer.commit(state, &backing, capacity, fill);
            } else {
                state.transient.growth = Some(producer);
            }
        } else {
            Locals::builder(state, list, initial, &owner, &backing, retired);
            if state.call_stack.depth() > 1 {
                Locals::return_candidate(state, list, initial, &owner, &backing);
            }
        }
        Ok(())
    }
}
