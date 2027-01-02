//! Retire private temporaries on frame departure, constructor overwrite,
//! or a proven scope exit. A successful DropTyped alone leaves the producer
//! slot intact and cannot invalidate it.

use super::super::{check_direct_header, direct_record_traced};
use super::{
    Allocation, FunctionId, Growth, InterpreterState, Maybe, OBJECT_HEADER_SIZE, Object, Reg,
    Value, eligible, slot_generation,
};
use crate::interpreter::dispatch_table::handlers::cbgr_helpers::checked_operand_generation;
use crate::interpreter::transient::{Deferred, ListPlan};
use verum_common::{List, Map};

mod append;
mod byte_views;
mod detach;
mod receiver_history;
mod records;
mod returns;
mod temporary_text;
mod terminal;
mod transfer;
mod trim;
mod value_handoff;

// A checked carrier can identify an unrelated live operand. Owners
// still need their full physical generation, epoch and allocation identity.
#[inline]
fn current_operand(state: &InterpreterState, value: Value) -> bool {
    let slot = value.cbgr_regref_abs();
    if !value.is_cbgr_regref()
        || slot as usize >= state.registers.top()
        || !state.registers.is_live_slot(slot)
    {
        return false;
    }
    let current = state.registers.get_generation(slot);
    let encoded = value.cbgr_regref_generation();
    checked_operand_generation(encoded, current)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Site(FunctionId, Reg, u32);

#[derive(Default)]
struct PlanCache {
    fast: crate::interpreter::AddrTable<u64, Maybe<ListPlan>>,
    overflow: Map<Site, Maybe<ListPlan>>,
}

impl PlanCache {
    #[inline]
    fn pack(site: Site) -> Option<u64> {
        let f = u16::try_from(site.0.0).ok()?;
        Some((u64::from(f) << 48) | (u64::from(site.1.0) << 32) | u64::from(site.2))
    }

    #[inline]
    fn len(&self) -> usize {
        self.fast.len() + self.overflow.len()
    }

    #[inline]
    fn get(&self, site: &Site) -> Option<&Maybe<ListPlan>> {
        if let Some(key) = Self::pack(*site) {
            self.fast.get(&key)
        } else {
            self.overflow.get(site)
        }
    }

    fn insert(&mut self, site: Site, plan: Maybe<ListPlan>) {
        if let Some(key) = Self::pack(site) {
            self.fast.insert(key, plan);
        } else {
            self.overflow.insert(site, plan);
        }
    }
}

// A root and its immediate forwarder have one active site per role.
// Keep only the last wire answer, including rejection. No slot index
// escapes this lookup, so eviction can only cause another proof. Replacing
// or readmitting the image resets Locals. Callers must check eligibility
// before lookup and acquire every dynamic permission on each visit.
struct LastWire<K, P>(Maybe<(K, Maybe<P>)>);

impl<K, P> Default for LastWire<K, P> {
    fn default() -> Self {
        Self(None)
    }
}

impl<K: Copy + Eq, P: Copy> LastWire<K, P> {
    #[inline]
    fn resolve(
        &mut self,
        module: &crate::VbcModule,
        key: K,
        prove: fn(&crate::VbcModule, K) -> Maybe<P>,
    ) -> Maybe<P> {
        if let Some((saved, result)) = self.0
            && saved == key
        {
            return result;
        }
        let result = prove(module, key);
        self.0 = Some((key, result));
        result
    }
}

// Single-use evidence for the immediate NewList store. The previous
// receiver loan was fully checked, destroyed and its slot invalidated.
pub(in crate::interpreter) struct RetiredLoan {
    slot: Reg,
    generation: (u32, u16),
}

struct Local {
    producer: Growth,
    binding: Reg,
    len: usize,
    dropped: bool,
}

struct Borrowed {
    local: Local,
    argument: Reg,
    reference: Value,
    after_cleanup: Maybe<u32>,
}

// One immutable inspection of a frame. It cannot span a dispatch, a
// register write or a heap mutation. Constructor tracking needs only the
// shape, while transfer and release also require execution eligibility.
struct LocalFrame<'a> {
    state: &'a InterpreterState,
    frame: &'a crate::interpreter::CallFrame,
}

impl<'a> LocalFrame<'a> {
    #[inline]
    fn inspect(state: &'a InterpreterState) -> Maybe<Self> {
        let frame = state.call_stack.current()?;
        (frame.parameter_convention_checked
            && frame.operand_end == u32::MAX
            && frame.reg_count == state.module.get_function(frame.function)?.register_count
            && frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize
                == state.registers.top())
        .then_some(Self { state, frame })
    }

    #[inline]
    fn covers(&self, p: &Growth, binding: Reg) -> bool {
        self.frame.function == p.function
            && self.frame.reg_base == p.base
            && p.list.0 < self.frame.reg_count
            && binding.0 < self.frame.reg_count
    }
}

#[derive(Default)]
pub(in crate::interpreter) struct Locals {
    closed: Maybe<FunctionId>,
    pub(in crate::interpreter) deferred: Deferred,
    append: append::Builders,
    detach: detach::Detach,
    views: byte_views::Views,
    text: temporary_text::Owners,
    trims: trim::Cache,
    pub(super) fills: super::seed::Plans,
    receivers: receiver_history::History,
    handoff: value_handoff::Handoffs,
    records: records::Records,
    transfers: transfer::Cache,
    returned: returns::Returns,
    cache: PlanCache,
    depth: usize,
    active: List<Local>,
    // One outer borrow can survive a call into a frame with its own
    // private arrays. A deeper borrow never displaces the existing one.
    borrowed: Maybe<Borrowed>,
    borrow_depth: usize,
    awaiting_numeric: bool,
}

impl Locals {
    #[inline]
    pub(in crate::interpreter) fn has_private_arrays(&self) -> bool {
        !self.active.is_empty()
    }

    pub(in crate::interpreter) fn interrupt(&mut self) {
        self.closed = None;
        self.handoff.cancel();
        self.detach.cancel();
        self.append.clear();
        self.append.entry = None;
        self.views.interrupt();
        self.text.cancel();
        self.receivers.resume(0);
        self.records.interrupt();
        self.returned.interrupt();
        self.deferred = Deferred::default();
        self.active.clear();
        self.depth = 0;
        self.take_borrow();
    }

    fn take_borrow(&mut self) -> Maybe<Borrowed> {
        self.borrow_depth = 0;
        self.awaiting_numeric = false;
        self.borrowed.take()
    }

    #[inline]
    pub(in crate::interpreter) fn begin_cached_frame(&mut self, depth: usize) {
        self.detach.begin_direct(depth, true);
    }

    #[inline]
    pub(in crate::interpreter) fn check_direct_frame(&self, depth: usize) -> bool {
        self.check_append_frame(depth) || depth == 1 && self.detach.departing(depth)
            || self.views.check_reader(depth)
    }

    pub(in crate::interpreter) fn finish_direct_frame(&mut self, depth: usize, selected: bool) {
        self.detach.confirm_direct(depth, selected, &self.views);
        self.direct_append_frame(depth, selected);
    }

    pub(in crate::interpreter) fn unresolved_call(&mut self, depth: usize) {
        self.detach.begin_direct(depth, false);
        if self.append.depth == depth {
            self.append.clear();
        }
        self.views.unresolved_call(depth);
        self.returned.unresolved_call(depth);
        self.deferred.unresolved_call(depth);
    }

    // A zero-argument unbound CallM can still consume implicit operands.
    // Only the selected numeric branch can discharge this invocation.
    pub(in crate::interpreter) fn begin_method(&mut self, depth: usize, plain: bool) {
        self.detach.begin(depth, plain);
        self.append.begin_method(depth, plain);
        self.views.begin_method(depth, plain);
        self.text.begin(depth);
        if depth == 1 {
            self.receivers.next_call();
        }
        self.records.begin(depth, plain);
        self.returned.begin(depth, plain);
        self.deferred.begin_method(depth, plain);
        if self.borrow_depth == depth {
            if plain && !self.awaiting_numeric {
                self.awaiting_numeric = true;
            } else {
                self.take_borrow();
            }
        }
    }

    // This entry transfers just the receiver and declared argument range.
    // It cannot certify a numeric selection for other ownership proofs.
    pub(in crate::interpreter) fn selected_view_receiver(&mut self, depth: usize, shared: bool) {
        self.append.selected_frame(depth);
        if !shared || self.views.departing(depth) {
            self.views.selected(depth);
        }
    }

    pub(in crate::interpreter) fn selected_numeric(&mut self, depth: usize) {
        self.detach.selected_numeric(depth);
        self.views.selected(depth);
        self.records.selected(depth);
        self.returned.selected(depth);
        self.deferred.selected_numeric(depth);
        if self.borrow_depth == depth {
            self.awaiting_numeric = false;
        }
    }

    pub(in crate::interpreter) fn end_method(&mut self) {
        self.detach.end();
        self.append.end_method();
        self.views.end_method();
        self.text.end();
        self.end_numeric_method();
        self.deferred.end_method();
    }

    pub(in crate::interpreter) fn end_numeric_method(&mut self) {
        self.detach.end_numeric();
        self.records.end();
        self.returned.end();
        self.deferred.end_numeric();
        if self.awaiting_numeric {
            self.take_borrow();
        }
    }

    pub(super) fn track(
        state: &mut InterpreterState,
        mut producer: Growth,
        backing: &Object,
        capacity: usize,
        len: usize,
    ) {
        // Bound the number of distinct analyses, including rejections.
        // A partially tracked constructor cannot transfer its fields, so
        // every site must be independently reachable up to this limit.
        const SITES: usize = 256;
        let depth = state.call_stack.depth();
        let locals = &state.transient.local_lists;
        // The final scalar-carrier check must stay bounded even for a large
        // guest array. Larger values retain normal lifetime.
        if len > 1024 || (locals.depth != 0 && locals.depth != depth) || locals.active.len() >= 8 {
            return;
        }
        let key = Site(producer.function, producer.list, producer.visit.after_push);
        let plan = match locals.cache.get(&key) {
            Some(Some(plan)) => plan,
            Some(None) => return,
            None if locals.cache.len() < SITES => {
                let plan = ListPlan::prove(&state.module, key.0, key.1, key.2);
                state.transient.local_lists.cache.insert(key, plan);
                let Some(Some(plan)) = state.transient.local_lists.cache.get(&key) else {
                    return;
                };
                plan
            }
            None => return,
        };
        if !LocalFrame::inspect(state).is_some_and(|f| f.covers(&producer, plan.binding))
            || !plan.permitted(state, producer.function, len)
        {
            return;
        }
        producer.backing = Allocation::issued(backing);
        producer.capacity = capacity;
        let local = Local {
            producer,
            binding: plan.binding,
            len,
            dropped: false,
        };
        if let Some((argument, after_cleanup)) = plan.loan() {
            let slot = state
                .registers
                .physical_slot(local.producer.base + u32::from(local.binding.0));
            let reference = Value::cbgr_regref(slot, state.registers.get_generation(slot), false);
            let locals = &mut state.transient.local_lists;
            if locals.borrowed.is_none() {
                locals.borrow_depth = depth;
                locals.borrowed = Some(Borrowed {
                    local,
                    argument,
                    reference,
                    after_cleanup,
                });
            }
        } else {
            let locals = &mut state.transient.local_lists;
            locals.depth = depth;
            locals.active.push(local);
        }
    }

    pub(in crate::interpreter) fn dropped(
        &mut self,
        depth: usize,
        src: Reg,
        value: Value,
        length: u64,
    ) {
        self.returned.dropped(depth, src, value, length);
        let mark = |local: &mut Local| local.mark_drop(src, value, length);
        if self.borrow_depth == depth
            && let Some(borrow) = &mut self.borrowed
        {
            mark(&mut borrow.local);
        }
        if self.depth == depth {
            self.active.iter_mut().for_each(mark);
        }
    }

    #[inline]
    pub(in crate::interpreter) fn departing(&self, depth: usize) -> bool {
        depth != 0 && (self.owns_frame_locals(depth) || self.returned.departing(depth))
    }

    #[inline]
    fn owns_frame_locals(&self, depth: usize) -> bool {
        self.deferred.depth == depth || self.owns_storage(depth)
    }

    #[inline]
    fn owns_storage(&self, depth: usize) -> bool {
        self.depth == depth
            || self.detach.departing(depth)
            || self.append.depth == depth
            || self.views.departing(depth)
            || self.text.departing(depth)
            || self.borrow_depth == depth
            || self.records.departing(depth)
    }

    /// Recheck the actual frame and every live receipt immediately before
    /// committing New. Local arrays retain their original write exclusion.
    pub(in crate::interpreter) fn permits_owner_prefix(
        &self,
        state: &InterpreterState,
        prefix: crate::interpreter::registers::SlotSet<'_>,
        writes: crate::interpreter::registers::SlotSet<'_>,
        accesses: crate::interpreter::registers::SlotSet<'_>,
    ) -> bool {
        let depth = state.call_stack.depth();
        // Prefix and graph use independent layouts. Compare physical
        // register identities, including high registers of active locals.
        let disjoint = |r: Reg| !prefix.contains(r) && !writes.contains(r);
        depth > 0
            && !self.check_direct_frame(depth)
            && !self.check_text_call(depth)
            && !self.departing(depth + 1)
            && !self.departing(depth + 2)
            && self.deferred.permits_closed_owner(
                state,
                prefix.deferred_mask() | writes.deferred_mask() | accesses.deferred_mask(),
            )
            && !self.returned.departing(depth)
            && !self.detach.departing(depth)
            && self.append.depth != depth
            && !self.views.departing(depth)
            && !self.text.departing(depth)
            && self.borrow_depth != depth
            && !self.records.departing(depth)
            && (self.depth != depth || self.active.iter().all(|local| {
                disjoint(local.binding) && disjoint(local.producer.list)
            }))
    }

    // This admission is narrower than a general call. An observer graph
    // can execute only a checked, by-value numeric leaf. Any ownership
    // protocol except an ordinary suspended projection keeps its hooks.
    #[inline]
    pub(in crate::interpreter) fn permits_numeric_graph(
        &self,
        state: &InterpreterState,
        dst: Maybe<Reg>,
    ) -> bool {
        let depth = state.call_stack.depth();
        depth != 0
            && !self.owns_storage(depth)
            && !self.returned.departing(depth)
            && self.deferred.permits_numeric_graph(state, dst)
    }

    // Only a read-only private scalar preview can park a deferred receipt
    // without an inner physical watch. The full graph excludes every
    // enclosing slot before binding and again immediately before commit.
    pub(in crate::interpreter) fn permits_owner_method_preview(
        &self,
        state: &InterpreterState,
        receiver: Reg,
        dst: Reg,
    ) -> bool {
        let depth = state.call_stack.depth();
        if self.deferred.depth != depth {
            return self.permits_numeric_graph(state, Some(dst));
        }
        depth > 1
            && !state.transient.pending_projection()
            && !state.transient.observes_branch()
            && !self.owns_storage(depth)
            && receiver.0 < 64
            && dst.0 < 64
            && self.permits_owner_prefix(
                state,
                (1u64 << dst.0).into(),
                0u64.into(),
                (1u64 << receiver.0).into(),
            )
    }

    // Direct calls observed by a parent require a physical frame, even for
    // a numeric result. An identity may suspend caller ownership only when
    // the argument and result occupy the same slot.
    #[inline]
    pub(in crate::interpreter) fn permits_direct_return(
        &self,
        depth: usize,
        transfer: Maybe<(crate::instruction::RegRange, Reg)>,
    ) -> bool {
        depth != 0
            && !self.check_direct_frame(depth)
            && !self.check_text_call(depth)
            && transfer.is_none_or(|(args, dst)| {
                args.count == 1 && (dst == args.start || !self.departing(depth))
            })
    }

    // Only the checked scalar executor may ask to cross a live constructor.
    // The caller remains on the stack. No ownership hook runs on this edge.
    #[inline]
    pub(in crate::interpreter) fn permits_graph_call(
        &self,
        state: &InterpreterState,
        args: crate::instruction::RegRange,
        dst: Reg,
        leaf: bool,
    ) -> bool {
        let depth = state.call_stack.depth();
        depth != 0
            && !self.owns_frame_locals(depth)
            && (!self.returned.departing(depth)
                || leaf && self.returned.suspends_constructor(state, depth, args, dst))
    }

    // A constructor that may retire a prior loan requires a separate peak
    // bound. Text handoff always stays on the ordinary allocation path.
    pub(super) fn independent_constructor(&self, depth: usize) -> bool {
        depth != self.borrow_depth && !(depth == 1 && self.text.departing(1))
    }

    // Keep the original retirement at overwriting(), after construction.
    // This only identifies a loan whose root the new list will replace.
    pub(super) fn replaces_loan(&self, depth: usize, dst: Reg) -> bool {
        depth == self.borrow_depth
            && !self.awaiting_numeric
            && !(depth == 1 && self.text.departing(1))
            && self.borrowed.as_ref().is_some_and(|b| {
                b.local.dropped && b.local.producer.list == dst
            })
    }

    pub(in crate::interpreter) fn overwriting(
        state: &mut InterpreterState,
        dst: Reg,
    ) -> Maybe<RetiredLoan> {
        let retired = if state.call_stack.depth() == 1
            && state.transient.local_lists.text.departing(1)
            && Self::replacing_text(state, dst).is_some()
        {
            slot_generation(state, 0, dst).map(|generation| RetiredLoan {
                slot: dst,
                generation,
            })
        } else {
            None
        };
        let locals = &state.transient.local_lists;
        if locals.borrow_depth == state.call_stack.depth()
            && locals
                .borrowed
                .as_ref()
                .is_some_and(|b| b.local.producer.list == dst)
        {
            Self::finish_borrow(state, Value::unit());
        }
        retired
    }

    pub(in crate::interpreter) fn after_cleanup(state: &mut InterpreterState) {
        Self::cleanup(state, None);
    }

    #[inline]
    pub(in crate::interpreter) fn has_active_cleanup_for(&self, depth: usize) -> bool {
        depth != 0 && (self.borrow_depth == depth || self.returned.departing(depth))
    }

    fn cleanup(state: &mut InterpreterState, exit: Maybe<&terminal::Exit>) {
        let depth = state.call_stack.depth();
        let locals = &state.transient.local_lists;
        if depth == 0 || (locals.borrow_depth != depth && !locals.returned.departing(depth)) {
            return;
        }
        let limit = state.config.max_instructions;
        if (limit != 0 && state.global_instruction_count >= limit)
            || state
                .config
                .cancel_flag
                .as_ref()
                .is_some_and(|flag| flag.load(std::sync::atomic::Ordering::Relaxed))
            || state
                .dispatch_deadline
                .is_some_and(|d| std::time::Instant::now() >= d)
            || !state
                .call_stack
                .current()
                .is_some_and(|f| eligible(state, f.function))
        {
            return;
        }
        Self::after_borrow_cleanup(state, exit);
        returns::Returns::after_cleanup(state, depth, exit);
    }

    // The binding's own drop can precede formatting, a call, or another
    // iteration. Only discharge the temporary at a proven terminal cleanup.
    fn after_borrow_cleanup(state: &mut InterpreterState, exit: Maybe<&terminal::Exit>) {
        let locals = &state.transient.local_lists;
        if locals.borrow_depth != 0
            && locals.borrow_depth == state.call_stack.depth()
            && let Some(borrow) = &locals.borrowed
            && borrow.local.dropped
            && match exit {
                None => borrow.after_cleanup == Some(state.pc()),
                Some(exit) => {
                    let p = &borrow.local.producer;
                    exit.permits(state, p.list, &p.owner, &p.backing, p.capacity)
                }
            }
            && state
                .registers
                .no_slot_refs(state.reg_base(), [borrow.local.producer.list])
        {
            Self::finish_borrow(state, Value::unit());
        }
    }

    fn finish_borrow(state: &mut InterpreterState, result: Value) {
        let locals = &mut state.transient.local_lists;
        let pending = locals.awaiting_numeric;
        if let Some(borrow) = locals.take_borrow()
            && !pending
            && state.get_reg(borrow.argument).to_bits() == borrow.reference.to_bits()
        {
            borrow.local.release(state, result);
        }
    }

    pub(in crate::interpreter) fn finish(state: &mut InterpreterState, result: Value) {
        let depth = state.call_stack.depth();
        // A byte reader may depend on the authenticated append history.
        // Consume its loan before discarding this frame's builder receipt.
        let released = state.transient.local_lists.views.departing(depth)
            && byte_views::Views::finish(state, result);
        if state.transient.local_lists.text.departing(depth) {
            Self::finish_text(state, result, released);
        }
        if state.transient.local_lists.detach.departing(depth) {
            state.transient.local_lists.detach.cancel_frame(depth);
        }
        if state.transient.local_lists.append.depth == depth {
            Self::return_builder(state, result);
            state.transient.local_lists.append.clear();
        }
        state.transient.local_lists.records.depart(depth);
        if state.transient.local_lists.returned.departing(depth) {
            returns::Returns::finish(state, depth, result);
        }
        if state.transient.local_lists.deferred.depth == depth {
            Deferred::finish(state, result);
        }
        if state.transient.local_lists.borrow_depth == depth {
            Self::finish_borrow(state, result);
        }
        if state.transient.local_lists.depth == depth {
            state.transient.local_lists.depth = 0;
            while let Some(local) = state.transient.local_lists.active.pop() {
                local.release(state, result);
            }
        }
    }
}

impl Local {
    #[inline]
    fn mark_drop(&mut self, src: Reg, value: Value, length: u64) {
        if self.binding == src
            && self.len as u64 == length
            && value.as_ptr::<u8>().addr() == self.producer.owner.address
        {
            self.dropped = true;
        }
    }

    fn release(&self, state: &mut InterpreterState, result: Value) {
        if self.dropped
            && eligible(state, self.producer.function)
            && let Some(frame) = LocalFrame::inspect(state)
            && let Some((owner, backing)) = self.storage(&frame, result, ArrayAccess::LocalDrop)
        {
            state.set_reg(self.producer.list, Value::unit());
            // SAFETY: both live identities still belong to the private
            // construction. The binding has completed its trivial drop,
            // no allowed operation published either address, and the last
            // temporary was just cleared at its proven end of life.
            unsafe {
                state.heap.free(backing);
                state.heap.free(owner);
            }
        }
    }

    #[inline]
    fn storage(
        &self,
        frame: &LocalFrame<'_>,
        result: Value,
        access: ArrayAccess,
    ) -> Maybe<(Object, Object)> {
        let p = &self.producer;
        let state = frame.state;
        if !frame.covers(p, self.binding)
            || matches!(access, ArrayAccess::LocalDrop) && !state.get_reg(self.binding).is_unit()
        {
            return None;
        }
        let value = state.get_reg(p.list);
        if slot_generation(state, p.base, p.list)? != p.slot {
            return None;
        }
        live_array(
            state,
            (&p.owner, &p.backing),
            p.capacity,
            self.len,
            value,
            result,
            access,
        )
    }
}

// Checking the pair itself is constant time. Only a transfer or release
// needs to authenticate every erased element.
fn live_array_storage(
    state: &InterpreterState,
    allocation: &Allocation,
    buffer: &Allocation,
    capacity: usize,
    len: usize,
    value: Value,
    result: Value,
) -> Maybe<(Object, Object)> {
    if len > capacity
        || !value.is_regular_ptr()
        || result.to_bits() == value.to_bits()
        || state.heap.has_projections(allocation.address)
        || state.heap.has_projections(buffer.address)
    {
        return None;
    }
    let owner = allocation.live(
        state,
        value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
        3,
    )?;
    let bytes = owner.data_slice();
    let field =
        |i: usize| Value::from_bits(u64::from_ne_bytes(bytes[i..i + 8].try_into().unwrap()));
    let address = field(16);
    if field(0).try_as_i64()? != len as i64
        || field(8).try_as_i64()? != capacity as i64
        || !address.is_regular_ptr()
        || result.to_bits() == address.to_bits()
    {
        return None;
    }
    let backing = buffer.live(
        state,
        address.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
        capacity,
    )?;
    Some((owner, backing))
}

enum ArrayAccess {
    // No copy or receiver access at the end of a private local's lifetime.
    LocalDrop,
    // Returns and record transfers also need both direct receiver guards.
    Direct,
}

#[inline]
fn checked_array_storage(
    state: &InterpreterState,
    (allocation, buffer): (&Allocation, &Allocation),
    capacity: usize,
    len: usize,
    value: Value,
    result: Value,
    access: ArrayAccess,
) -> Maybe<(Object, Object)> {
    let (owner, backing) =
        live_array_storage(state, allocation, buffer, capacity, len, value, result)?;
    // Both words were regular pointers. Allocation::live checked exact
    // membership, tag, generation and epoch in this heap. Apply the same
    // CBGR guards as GetF while those identities are still borrowed.
    if matches!(access, ArrayAccess::Direct) {
        if direct_record_traced() {
            return None;
        }
        check_direct_header(state, owner.header())?;
        check_direct_header(state, backing.header())?;
    }
    Some((owner, backing))
}

#[inline]
fn scalar_prefix(backing: &Object, len: usize) -> Maybe<()> {
    use crate::value::nanbox::NAN_BITS;

    // Erased SetE writes can change these words without changing either
    // allocation. Check each live word, including a partial final group.
    let (slots, _) = backing.data_slice().as_chunks::<{ size_of::<Value>() }>();
    let mut prefix = slots.get(..len)?;
    while let Some((group, tail)) = prefix.split_first_chunk::<8>() {
        // The first disjunct of Value::is_float admits all untagged
        // words, including infinities. Reduce independent integer masks
        // without interpreting a possible NaN payload as a float.
        let mut tagged = false;
        for &slot in group {
            tagged |= u64::from_ne_bytes(slot) & NAN_BITS == NAN_BITS;
        }
        if tagged {
            // Recheck this whole group and the remaining suffix once.
            // Homogeneous Int inputs need only one unsuccessful probe.
            break;
        }
        prefix = tail;
    }
    for &slot in prefix {
        let value = Value::from_bits(u64::from_ne_bytes(slot));
        if !(value.is_float() || value.is_int() || value.is_bool()) {
            return None;
        }
    }
    Some(())
}

#[inline]
fn live_array(
    state: &InterpreterState,
    pair: (&Allocation, &Allocation),
    capacity: usize,
    len: usize,
    value: Value,
    result: Value,
    access: ArrayAccess,
) -> Maybe<(Object, Object)> {
    let storage = checked_array_storage(state, pair, capacity, len, value, result, access)?;
    scalar_prefix(&storage.1, len)?;
    Some(storage)
}

impl Locals {
    pub(in crate::interpreter) fn permits_preview(
        &self,
        state: &InterpreterState,
        touched: u32,
    ) -> bool {
        let depth = state.call_stack.depth();
        depth >= 2
            && !self.departing(depth)
            && !self.owns_storage(depth - 1)
            && !self.returned.departing(depth - 1)
            && self.deferred.permits_preview(state, touched)
    }
}
