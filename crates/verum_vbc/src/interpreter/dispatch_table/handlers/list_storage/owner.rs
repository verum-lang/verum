//! The producer's private lifetime and its list writes have one commit point.
//! All addresses here are invocation-local. In particular the caller cannot
//! keep a write receipt across a poll, a heap mutation or an interpreter call.
use super::{DirectStores, InterpreterState, Value};
use crate::instruction::Reg;
use verum_common::Maybe;

const MAX_STORES: usize = 64;

#[cfg(feature = "heap_census")]
type Phase = core::cell::Cell<&'static str>;

fn retire(
    state: &mut InterpreterState,
    receiver: Reg,
    fields: usize,
    turns: u16,
    #[cfg(feature = "heap_census")] reason: &Phase,
) -> Maybe<Value> {
    #[cfg(feature = "heap_census")]
    reason.set("closed_refuse_receiver_history");
    let grant = state.call_stack.stage_owner_receiver(receiver)?;
    // This only retires receipts for three *vacant* slots. It never moves,
    // allocates or frees a live backing. A failed check grants no loan.
    #[cfg(feature = "heap_census")]
    reason.set("closed_refuse_heap");
    let (_, terminal) = state.heap.closed_owner(fields, turns, |addr| {
        !state.cbgr_mutable_ptrs.contains(&addr)
            && !state
                .cbgr_allocations
                .contains(&addr.wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize))
    })?;
    grant();
    Some(terminal)
}

impl DirectStores<'_> {
    pub(in crate::interpreter::dispatch_table::handlers) fn run_owner<R>(
        state: &mut InterpreterState,
        receiver: Reg,
        fields: usize,
        turns: u16,
        stores: usize,
        #[cfg(feature = "heap_census")] reason: &Phase,
        prepare: impl FnOnce(&InterpreterState, Maybe<&mut DirectStores<'_>>) -> Maybe<R>,
    ) -> Maybe<(R, Value)> {
        if stores == 0 {
            let ready = prepare(state, None)?;
            let terminal = retire(
                state,
                receiver,
                fields,
                turns,
                #[cfg(feature = "heap_census")]
                reason,
            )?;
            return Some((ready, terminal));
        }
        if stores > MAX_STORES {
            #[cfg(feature = "heap_census")]
            reason.set("closed_refuse_store_limit");
            return None;
        }
        if state
            .transient
            .local_lists
            .departing(state.call_stack.depth())
        {
            #[cfg(feature = "heap_census")]
            reason.set("closed_refuse_local_lifetime");
            return None;
        }
        Self::run_writing_owner(
            state,
            receiver,
            fields,
            turns,
            stores,
            #[cfg(feature = "heap_census")]
            reason,
            prepare,
        )
    }

    // Keep this bounded scratch array out of the common read-only frame.
    #[inline(never)]
    fn run_writing_owner<R>(
        state: &mut InterpreterState,
        receiver: Reg,
        fields: usize,
        turns: u16,
        stores: usize,
        #[cfg(feature = "heap_census")] reason: &Phase,
        prepare: impl FnOnce(&InterpreterState, Maybe<&mut DirectStores<'_>>) -> Maybe<R>,
    ) -> Maybe<(R, Value)> {
        #[cfg(feature = "heap_census")]
        reason.set("closed_refuse_store_capacity");
        let mut pending = [(std::ptr::null_mut(), Value::unit()); MAX_STORES];
        let mut batch = DirectStores {
            state,
            cursor: None,
            cursor_field: None,
            pending: &mut pending,
            count: 0,
        };
        let ready = batch.stage_segment(
            stores,
            #[cfg(feature = "heap_census")]
            reason,
            |journal| prepare(state, Some(journal)),
        )?;
        // prepare returned owned values only. There are no outstanding read
        // loans or exposed pointers. Only the vacancy check can still fail.
        let terminal = retire(
            state,
            receiver,
            fields,
            turns,
            #[cfg(feature = "heap_census")]
            reason,
        )?;
        Self::publish(&pending[..stores]);
        Some((ready, terminal))
    }

    // A nested preview reads through the entire earlier journal and may
    // append only its own exact share. No addresses leave this reborrow.
    // A failed segment leaves the enclosing count at its original prefix.
    #[inline]
    pub(in crate::interpreter::dispatch_table::handlers) fn stage_segment<R>(
        &mut self,
        stores: usize,
        #[cfg(feature = "heap_census")] reason: &Phase,
        prepare: impl FnOnce(&mut DirectStores<'_>) -> Maybe<R>,
    ) -> Maybe<R> {
        let end = self.count.checked_add(stores)?;
        let mut segment = DirectStores {
            state: self.state,
            cursor: self.cursor,
            cursor_field: self.cursor_field,
            pending: self.pending.get_mut(..end)?,
            count: self.count,
        };
        let ready = prepare(&mut segment)?;
        if segment.count != end {
            #[cfg(feature = "heap_census")]
            reason.set("closed_refuse_store_count");
            return None;
        }
        self.count = end;
        Some(ready)
    }
}
