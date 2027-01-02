//! Exact register writes for the already decoded prefix up to the first
//! push. No second instruction matcher, witness lookup, arithmetic or allocation.
use super::{Growth, InterpreterState, Locals, Maybe, Opcode, Reg, Value, WIDTH};
use crate::{
    interpreter::{
        dispatch_table::{live_jit_poll_window, osr_construction::PostOsrPoll},
        error::InterpreterResult,
        heap::Heap,
    },
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};

use super::{CountedExit, Fill, Repeat, Visit};
use verum_common::List;

// The verified image owns these straight-line writes. No backing address,
// slot generation, dynamic loop bound or publication right survives a call.
// Sorted on the cold insertion path. The key is the entire site, including
// destination and reservation. The index lives only until this NewList commits.
type Site = (u32, u32, u16, usize);
pub(super) type Plans = List<(Site, Plan)>;
const MAX_PLANS: usize = 128;

pub(super) struct Plan {
    head: u32,
    limit: Reg,
    after_push: u32,
    period: u32,
    first_growth: u64,
    exit: CountedExit,
    literals: List<u32>,
    writes: List<(Reg, Value)>,
    value: Value,
}

// A rejected prefix or a full plan cache must not allocate per LoadK.
// Keep this scratch space on the miss path. A schedule examines at most
// WIDTH prefix instructions and can add at most one literal per step.
#[derive(Default)]
pub(super) struct Literals {
    ids: [u32; WIDTH],
    len: usize,
}

impl Literals {
    pub(super) fn push(&mut self, id: u32) {
        self.ids[self.len] = id;
        self.len += 1;
    }
}

// A hit borrows the decoded writes at publication. Only a miss materializes
// scratch, including when the bounded cache can no longer retain new plans.
pub(super) struct Seed {
    cached: Maybe<usize>,
    decoded: Maybe<Prefix>,
    value: Maybe<Value>,
}

pub(super) struct Prefix {
    // One scalar definition per prefix instruction, comparison and optional copy.
    writes: [(Reg, Value); WIDTH + 2],
    count: usize,
    value: Maybe<Value>,
    header: Maybe<(u32, Reg)>,
}

impl Seed {
    fn new(
        state: &InterpreterState,
        list: Reg,
        initial: usize,
        overlap: bool,
        poll: Maybe<&PostOsrPoll>,
    ) -> Maybe<Self> {
        // Even an interrupt between NewList and the first push can expose
        // the original 16-slot (or hinted) backing. Keep those on the wire.
        // Installing the descriptor may clear the frame's last mapped
        // scalar. Defer ordinary growth preparation until after that write.
        if initial >= Heap::MAX_COUNTED_LENGTH
            || !state.registers.direct_access()
            || state.pending_call_witness.is_some()
            || state.config.count_instructions
            || state.config.typed_copy_limits.max_work == 0
            || (poll.is_none() && live_jit_poll_window(state).is_some())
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
            cached: None,
            decoded: None,
            value: None,
        })
    }

    pub(super) fn plan(
        &mut self,
        state: &mut InterpreterState,
        list: Reg,
        capacity: usize,
    ) -> Maybe<Visit> {
        let frame = state.call_stack.current()?;
        let site = (frame.function.0, frame.pc, list.0, capacity);
        // Seed::new excluded linked or mismatched frames. Growth::prepare
        // rechecks the active module, register window and CBGR slot per visit.
        let plans = &state.transient.local_lists.fills;
        let at = match plans.as_slice().binary_search_by_key(&site, |p| p.0) {
            Ok(index) => {
                let plan = &plans[index].1;
                let bound = state.get_reg(plan.limit);
                if !bound.is_inline_int()
                    || plan
                        .literals
                        .iter()
                        .any(|&id| matches!(state.literal_cache.get(id as usize), Some(Some(_))))
                {
                    return None;
                }
                let final_len = usize::try_from(bound.try_as_i64()?).ok()?;
                if final_len == 0 {
                    return None;
                }
                let due = state
                    .global_instruction_count
                    .checked_add(plan.first_growth)?;
                // Even a warm fill must yield to a newly eligible OSR header.
                if !state.baseline_jit_may_osr(frame.function, plan.head) {
                    self.cached = Some(index);
                    self.value = Some(plan.value);
                }
                return Some(Visit {
                    after_push: plan.after_push,
                    due,
                    repeat: Some(Repeat {
                        period: plan.period,
                        final_len,
                        exit: Some(plan.exit),
                    }),
                });
            }
            Err(at) => at,
        };

        let mut literals = Literals::default();
        let decoded = self.decoded.insert(Prefix {
            writes: [(Reg(0), Value::unit()); WIDTH + 2],
            count: 0,
            value: None,
            header: None,
        });
        let visit = super::schedule(state, list, 0, capacity, Some((decoded, &mut literals)))?;
        self.value = decoded.value;
        let plans = &mut state.transient.local_lists.fills;
        // finish requires every prefix write to be a literal or a copy of
        // an earlier prefix write. The sole ambient input is the live limit.
        if plans.len() < MAX_PLANS
            && let Some((head, limit)) = decoded.header
            && let Some(value) = self.value
            && let Some(repeat) = &visit.repeat
            && let Some(exit) = repeat.exit
        {
            decoded.keep_final_writes(exit.counter);
            plans.insert(
                at,
                (
                    site,
                    Plan {
                        head,
                        limit,
                        after_push: visit.after_push,
                        period: repeat.period,
                        first_growth: visit.due - state.global_instruction_count,
                        exit,
                        literals: List::from(&literals.ids[..literals.len]),
                        writes: List::from(&decoded.writes[..decoded.count]),
                        value,
                    },
                ),
            );
        }
        Some(visit)
    }

    // An observer normally precludes a seed at NewList. Only a clean
    // OSR continuation can prove that the whole loop, including its
    // last jump, is paid before the next deadline poll.
    #[inline]
    fn may_publish(state: &InterpreterState, poll: Maybe<&PostOsrPoll>, fill: &Fill) -> bool {
        match poll {
            Some(poll) => fill.exit.is_some() && poll.covers(fill.end),
            None => super::may_publish(state, state.global_instruction_count, fill.end),
        }
    }

    fn publish(&self, state: &mut InterpreterState) {
        // No nested guest dispatch, cache insertion or module rebinding is
        // possible from preparation through allocate_with and overwriting.
        // Borrow only after these fallible operations. Direct scalar stores
        // neither retire slots nor advance their CBGR generations.
        debug_assert!(state.registers.direct_access());
        let writes = if let Some(index) = self.cached {
            state.transient.local_lists.fills[index].1.writes.as_slice()
        } else {
            let decoded = self.decoded.as_ref().expect("committed fill has a prefix");
            &decoded.writes[..decoded.count]
        };
        let base = state.reg_base();
        for &(dst, word) in writes {
            state.registers.set(base, dst, word);
        }
    }
}

impl Prefix {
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

    // Only on insertion, after finish has resolved every copy and source
    // version. Keep the last store per slot in wire order. Fill::publish
    // writes the live final counter immediately after the scalar stores.
    // The unexamined suffix of the bounded prefix stays untouched.
    fn keep_final_writes(&mut self, counter: Reg) {
        let mut kept = 0;
        for i in 0..self.count {
            let (dst, word) = self.writes[i];
            let later = &self.writes[i + 1..self.count];
            if dst != counter && !later.iter().any(|&(r, _)| r == dst) {
                self.writes[kept] = (dst, word);
                kept += 1;
            }
        }
        self.count = kept;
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
        head: u32,
        limit: Reg,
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
        self.header = Some((head, limit));
    }
}

impl Growth {
    pub(in super::super) fn construct(
        state: &mut InterpreterState,
        list: Reg,
        initial: usize,
        poll: Maybe<&PostOsrPoll>,
    ) -> InterpreterResult<()> {
        let overlap = !state
            .transient
            .local_lists
            .independent_constructor(state.call_stack.depth());
        let mut seed = Seed::new(state, list, initial, overlap, poll);
        let mut start = seed
            .as_mut()
            .and_then(|prefix| Self::prepare(state, list, initial, Some(prefix)));
        // The limit is a live input. Even the same cached plan may alternate
        // between a fill in place and a replacement on successive calls.
        // Never issue a growth ticket for a push that will not happen.
        let reserved = start.take_if(|s| {
            s.visit
                .repeat
                .as_ref()
                .is_some_and(|r| r.final_len <= initial)
        });
        let mut complete = None;
        let in_place = reserved.as_ref().and_then(|start| {
            if state.transient.observes_branch() {
                return None;
            }
            let seed = seed.as_ref()?;
            let value = seed.value?;
            let fill = start.visit.window(state, initial, value, false)?;
            Some((seed, value, fill))
        });
        let prefix = in_place
            .as_ref()
            .map(|(_, value, fill)| (fill.len, *value));
        let (owner, backing) =
            super::super::Storage::List.allocate_with(state, initial, prefix, |state| {
                let visit = &start.as_ref()?.visit;
                let value = seed.as_ref()?.value?;
                let fill = visit.window(state, initial, value, false)?;
                let len = fill.len;
                if !Seed::may_publish(state, poll, &fill) {
                    return None;
                }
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
                // exact registers at the last push. A fully paid exit
                // replaces the comparison flag and advances the counter.
                let seed = seed
                    .as_ref()
                    .expect("a committed fill requires an exact seed");
                seed.publish(state);
                producer.commit(state, &backing, capacity, fill);
            } else {
                state.transient.growth = Some(producer);
            }
        } else {
            // Both ownership proofs must see the original after-NewList PC
            // and the ordinary LIST backing. A builder observes each append.
            let builder = Locals::builder(state, list, initial, &owner, &backing, retired);
            let returned = if state.call_stack.depth() > 1 {
                Locals::return_candidate(state, list, initial, &owner, &backing)
            } else {
                None
            };
            if let Some(start) = reserved
                && let Some((seed, value, fill)) = in_place
            {
                if builder.is_none()
                    && super::slot_generation(state, start.base, list) == Some(start.slot)
                    && !state.transient.observes_branch()
                    && Seed::may_publish(state, poll, &fill)
                {
                    // SAFETY: this fresh three-slot descriptor has no guest
                    // readers until the callback-free constructor returns.
                    unsafe {
                        owner
                            .data_ptr()
                            .cast::<Value>()
                            .write(Value::from_i64(fill.len as i64));
                    }
                    seed.publish(state);
                    if returned.is_none() {
                        let producer = Self {
                            owner: super::Allocation::issued(&owner),
                            backing: super::Allocation::issued(&backing),
                            function: start.function,
                            base: start.base,
                            list,
                            slot: start.slot,
                            capacity: initial,
                            visit: start.visit,
                        };
                        producer.commit(state, &backing, initial, fill);
                    } else {
                        fill.publish(state, start.visit.after_push);
                    }
                } else if value.to_bits() != 0 {
                    // SAFETY: no guest instruction ran. Builder and return
                    // checks retain identity only. Restore the exact ordinary
                    // empty backing, including every unobservable spare slot.
                    unsafe { backing.data_ptr().cast::<Value>().write_bytes(0, fill.len) };
                }
            }
        }
        Ok(())
    }
}
