//! The last complete turn is a recovery image until the next one commits.
use super::{Id, InterpreterState, Maybe, Plan, Reg, VALUES, Value, ValueDef};
use crate::interpreter::RegisterFile;
use verum_common::{Heap, List};

pub(super) struct Backedge {
    pub(super) incoming: [Reg; 4],
    delayed: List<(Reg, Id)>,
    immediate: List<(Reg, Id)>,
    // Physical register and its incoming/outgoing lane numbers. A banked
    // turn needs both lanes. A closed lifetime needs just the carry slots.
    copies: List<(Reg, Id, Id)>,
    pub(super) invariant: u64,
    bound: u64,
    destinations: u128,
    continuation: bool,
}

impl Backedge {
    #[cold]
    pub(super) fn link(plan: &Plan, incoming: [Reg; 4]) -> Maybe<Self> {
        let mut edge = Self {
            incoming,
            delayed: List::new(),
            immediate: List::new(),
            copies: List::new(),
            invariant: plan.invariant_lanes(incoming),
            bound: 0,
            destinations: 0,
            continuation: plan.continuation.is_some(),
        };
        let mut output = |&(dst, id): &(Reg, Id)| {
            // A partial projection may already have overwritten these slots.
            if incoming.contains(&dst) || dst.0 >= 128 {
                edge.immediate.push((dst, id));
            } else {
                edge.destinations |= 1_u128 << dst.0;
                edge.delayed.push((dst, id));
            }
        };
        if let Some(tail) = plan.continuation.as_deref() {
            tail.for_each_output(&plan.outputs, &mut output);
        } else {
            plan.outputs.iter().for_each(&mut output);
        }
        if edge.delayed.is_empty() || plan.owners.iter().any(|o| edge.defines(o.root())) {
            return None;
        }
        for (id, node) in plan.values.iter().enumerate() {
            match *node {
                ValueDef::IntegerInput(r) if edge.defines(r) => return None,
                ValueDef::Input(r) => edge.bind(r, id),
                _ => {}
            }
        }
        if let Some(tail) = plan.continuation.as_deref() {
            for (id, reg) in tail.external_inputs() {
                edge.bind(reg, id);
            }
        }
        Some(edge)
    }

    // A dynamic operand miss can unlink the suffix after this edge
    // was built. Its exit lane numbers belong to the old plan.
    #[inline]
    pub(super) fn covers(&self, plan: &Plan) -> bool {
        self.continuation == plan.continuation.is_some()
    }

    fn bind(&mut self, reg: Reg, id: usize) {
        if let Some(&(_, previous)) = self.delayed.iter().find(|&&(r, _)| r == reg) {
            self.copies.push((reg, id as Id, previous));
            self.bound |= 1_u64 << id;
        }
    }

    #[inline]
    pub(super) fn feedback(&self) -> impl Iterator<Item = (Reg, Id)> + '_ {
        self.copies.iter().map(|&(reg, _, id)| (reg, id))
    }

    fn defines(&self, reg: Reg) -> bool {
        reg.0 < 128 && self.destinations & (1_u128 << reg.0) != 0
    }

    pub(super) fn restore(
        &self,
        registers: &mut RegisterFile,
        base: u32,
        values: &[Value; VALUES],
    ) {
        for &(dst, id) in &self.delayed {
            registers.set(base, dst, values[id as usize]);
        }
    }
}

#[derive(Default)]
pub(in crate::interpreter) struct TurnValues {
    banks: Maybe<Heap<[[Value; VALUES]; 2]>>,
    valid: [Maybe<u8>; 2],
    last: usize,
    pending: Maybe<u8>,
    root: Maybe<Reg>,
    #[cfg(feature = "heap_census")]
    carried_turns: u16,
    #[cfg(feature = "heap_census")]
    forwarded_lanes: u32,
    #[cfg(feature = "heap_census")]
    saved_writes: u32,
}

// Keep the temporary used to initialize a bank off every loop turn's stack.
#[cold]
#[inline(never)]
fn fresh_banks() -> Heap<[[Value; VALUES]; 2]> {
    Heap::new([[Value::unit(); VALUES]; 2])
}

impl TurnValues {
    #[cfg(feature = "heap_census")]
    pub(in crate::interpreter) fn carry_counts(&self) -> (u16, u32, u32) {
        (self.carried_turns, self.forwarded_lanes, self.saved_writes)
    }

    pub(in crate::interpreter) fn at(base: u32, slot: u32) -> Self {
        Self {
            root: slot
                .checked_sub(base)
                .and_then(|r| u16::try_from(r).ok())
                .map(Reg),
            ..Self::default()
        }
    }

    /// Keep storage for the next batch. Its two validity keys and
    /// pending exit map belong exclusively to the completed loan.
    #[inline]
    pub(in crate::interpreter) fn finish(mut self, state: &mut InterpreterState) {
        self.flush(state);
        if let Some(storage) = self.banks {
            state.transient.indexed_reads.spare = Some(storage);
        }
    }

    pub(in crate::interpreter) fn flush(&mut self, state: &mut InterpreterState) {
        if let Some(slot) = self.pending.take() {
            let base = state.reg_base();
            let plan = state.transient.indexed_reads.sites[slot as usize]
                .as_ref()
                .and_then(|p| p.2.as_ref())
                .and_then(|p| p.backedge.as_deref())
                .expect("a private turn keeps its immutable exit map");
            plan.restore(
                &mut state.registers,
                base,
                &self.banks.as_ref().expect("live exit image")[self.last],
            );
        }
    }

    pub(super) fn run(
        &mut self,
        state: &mut InterpreterState,
        base: u32,
        slot: u8,
        reads: &mut super::RepeatedReads,
        invariant: u64,
        linked: bool,
    ) {
        if self.pending.is_some_and(|id| id != slot) {
            self.flush(state);
        }
        // Only indexed consumers need scratch. The first visit of each
        // bank evaluates every definition regardless of the old contents.
        let banks = self.banks.get_or_insert_with(|| {
            state
                .transient
                .indexed_reads
                .spare
                .take()
                .unwrap_or_else(fresh_banks)
        });
        let plan = state.transient.indexed_reads.sites[slot as usize]
            .as_ref()
            .and_then(|p| p.2.as_ref())
            .expect("linked private read plan");
        let link = plan.backedge.as_deref().filter(|edge| {
            linked
                && edge.covers(plan)
                && self.root.is_none_or(|r| !edge.defines(r))
        });
        let next = self.last ^ usize::from(self.pending.is_some());
        let [a, b] = banks.as_mut();
        let (current, old) = if next == 0 { (a, b) } else { (b, a) };
        let mut ready = if self.valid[next].take() == Some(slot) {
            invariant
        } else {
            0
        };
        let previous = self.pending.is_some().then_some(&*old);
        // Keep only the sizes across execution, which can unlink the tail.
        // A batch has at most u16::MAX turns, each with at most 64 input
        // lanes and 128 distinct delayed register destinations.
        #[cfg(feature = "heap_census")]
        let replacement = previous
            .and(link)
            .map(|edge| (edge.copies.len() as u32, edge.delayed.len() as u32));
        if let Some(last) = previous {
            // Only a complete continuation can reach this point twice.
            let edge = link.expect("stable private backedge");
            for &(_, id, src) in &edge.copies {
                current[id as usize] = last[src as usize];
            }
            ready |= edge.bound;
        }
        let turn = Turn {
            ready,
            hold: link.is_some(),
            previous,
        };
        match super::execute_slot(state, base, slot as usize, 1, Some(reads), current, turn) {
            None => self.flush(state),
            Some(held) => {
                // A suffix miss restores the old image before publishing the
                // prefix. Only a second held image avoids those old stores.
                #[cfg(feature = "heap_census")]
                if held && let Some((lanes, writes)) = replacement {
                    self.carried_turns += 1;
                    self.forwarded_lanes += lanes;
                    self.saved_writes += writes;
                }
                self.valid[next] = Some(slot);
                self.last = next;
                self.pending = held.then_some(slot);
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Turn<'a> {
    pub(super) ready: u64,
    pub(super) hold: bool,
    pub(super) previous: Maybe<&'a [Value; VALUES]>,
}

impl Plan {
    pub(super) fn hold(
        &self,
        registers: &mut RegisterFile,
        base: u32,
        values: &[Value; VALUES],
    ) -> u32 {
        for &(dst, id) in &self.backedge.as_ref().expect("linked exit map").immediate {
            registers.set(base, dst, values[id as usize]);
        }
        if let Some(tail) = self.continuation.as_deref() {
            tail.retire(registers, base)
        } else {
            self.resume
        }
    }
}
